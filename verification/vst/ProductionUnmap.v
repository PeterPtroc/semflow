From Coq Require Import Bool List ZArith Lia Strings.String.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require MainClight ProductionKill.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition munmap_fn : Clight.fundef := External
  (EF_external "munmap"%string (mksignature [AST.Xptr; AST.Xlong] AST.Xint cc_default))
  [tptr tvoid; tulong] tint cc_default.
Definition munmap_request view size k m :=
  Callstate munmap_fn [Vptr (shared_block view) Ptrofs.zero; Vlong size] k m.
Definition mapped_length view := Z.of_nat (List.length (shared_bytes view)).

Theorem generated_munmap_declaration :
  PTree.get MainClight._munmap (prog_defmap MainClight.prog) = Some (Gfun munmap_fn).
Proof. vm_compute. reflexivity. Qed.

Theorem running_child_characterizes_mapping_retention call w :
  has_running_child call w = true <->
    exists pid p st, pid <> root_pid call /\ PTree.get pid (processes w) = Some p /\ life p = Running st.
Proof.
  unfold has_running_child. rewrite existsb_exists. split.
  - intros [[pid p] [Entry IsChild]]. cbn in IsChild. apply andb_true_iff in IsChild as [Other Live].
    destruct (life p) as [st | status] eqn:Life; [|discriminate].
    exists pid, p, st. rewrite negb_true_iff, Pos.eqb_neq in Other.
    split; [exact Other | split; [now apply PTree.elements_complete | exact Life]].
  - intros [pid [p [st [Other [Found Live]]]]]. exists (pid, p). split.
    + now apply PTree.elements_correct.
    + cbn. now rewrite Live, (proj2 (Pos.eqb_neq _ _) Other).
Qed.

Definition after_munmap s pid p returned (detached : bool) :=
  let w := update_life (host_of s) pid p (Running returned) in
  let view := if detached then retain_child_mapping (launch s) w (mapping w) else mapping w in
  production_state
    (timed_host (host_mapping w view) (monotonic_now (runtime s)) (pending_sleeps (runtime s)))
    (launch s) (active_output s) (disk_input s) (disk_output s) (acquired_resources s)
    (output_handle s) (libc s) (timeline s) (sigchld_configured s) (pending_sigkills s) detached.

(* The application only unmaps the entire mapping in the parent's address
   space. Its snapshot need not be imported before those pages are removed. *)
Inductive scheduled_munmap : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| UnmapSucceeded s pid p view size k m m' :
    pid = root_pid (launch s) -> root_mapping_detached s = false ->
    mapping (host_of s) = Some view -> Int64.unsigned size = mapped_length view -> 0 < mapped_length view ->
    current_process s pid = Some p -> life p = Running (munmap_request view size k m) ->
    Mem.free m (shared_block view) 0 (mapped_length view) = Some m' ->
    scheduled_munmap pid ExternalOK s (after_munmap s pid p (Returnstate (int_arg 0) k m') true)
| UnmapFailed s pid p view size k m m' err :
    pid = root_pid (launch s) -> root_mapping_detached s = false ->
    mapping (host_of s) = Some view -> Int64.unsigned size = mapped_length view -> 0 < mapped_length view ->
    current_process s pid = Some p -> life p = Running (munmap_request view size k m) ->
    (err = 22 \/ err = 12) -> set_errno p m err = Some m' ->
    scheduled_munmap pid CleanupFailed s (after_munmap s pid p (Returnstate (int_arg (-1)) k m') false).

Definition integrate_munmap ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => scheduled_munmap pid reply s s' \/ external_call ext program pid reply s s').

Definition integrate_cleanup ext := integrate_munmap (ProductionKill.integrate_kill_signal_libc_files ext).

Theorem scheduled_munmap_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> scheduled_munmap pid reply s s' ->
  production_step program (integrate_munmap ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Step. inversion Step; subst.
  all: eapply ProductionExternal; [eassumption | eassumption | exact Idle | reflexivity | now left].
Qed.

Theorem scheduled_munmap_enabled s p view size k m :
  let pid := root_pid (launch s) in
  root_mapping_detached s = false -> mapping (host_of s) = Some view ->
  Int64.unsigned size = mapped_length view -> 0 < mapped_length view ->
  current_process s pid = Some p -> life p = Running (munmap_request view size k m) ->
  Mem.range_perm m (shared_block view) 0 (mapped_length view) Cur Freeable ->
  exists after, scheduled_munmap pid ExternalOK s after.
Proof.
  intros pid Attached View Size Positive Found Life Owned.
  destruct (Mem.range_perm_free _ _ _ _ Owned) as [m' Freed].
  exists (after_munmap s pid p (Returnstate (int_arg 0) k m') true).
  eapply UnmapSucceeded; [reflexivity | exact Attached | exact View | exact Size | exact Positive |
    exact Found | exact Life | exact Freed].
Qed.

Theorem successful_munmap_frees_only_parent_range pid s s' :
  scheduled_munmap pid ExternalOK s s' ->
  root_mapping_detached s' = true /\ visible_mapping s' (Some pid) = None /\
  (forall other, other <> pid -> current_process s' other = current_process s other) /\
  exists view size p k m m' p',
    mapping (host_of s) = Some view /\
    current_process s pid = Some p /\ life p = Running (munmap_request view size k m) /\
    current_process s' pid = Some p' /\ life p' = Running (Returnstate (int_arg 0) k m') /\
    Mem.unchanged_on (fun b _ => b <> shared_block view) m m' /\
    (forall ofs kind perm, 0 <= ofs < mapped_length view -> ~ Mem.perm m' (shared_block view) ofs kind perm).
Proof.
  inversion 1 as [s0 who p view size k m m' Owner Attached Mapped Len Positive Found Life Freed |]; subst.
  split; [reflexivity |]. split.
  - unfold visible_mapping, uses_shared_view. cbn [after_munmap root_mapping_detached launch]. now rewrite Pos.eqb_refl.
  - split.
    + intros other Other. apply PTree.gso. exact Other.
    + exists view, size, p, k, m, m', (process (parent_pid p) (errno_cell p) (Running (Returnstate (int_arg 0) k m'))).
      split; [exact Mapped |]. split; [exact Found |]. split; [exact Life |].
      split; [apply PTree.gss |]. split; [reflexivity |]. split.
      * eapply Mem.free_unchanged_on; [exact Freed |]. intros i Range Other. contradiction Other. reflexivity.
      * intros ofs kind perm Range. eapply Mem.perm_free_2; eassumption.
Qed.

Theorem successful_munmap_retains_live_child_view pid s s' :
  scheduled_munmap pid ExternalOK s s' ->
  mapping (host_of s') = retain_child_mapping (launch s) (host_of s') (mapping (host_of s)) /\
  (forall child p st, child <> pid -> current_process s child = Some p -> life p = Running st ->
    visible_mapping s' (Some child) = mapping (host_of s)).
Proof.
  inversion 1 as [s0 who p view size k m m' Owner Attached Mapped Len Positive Found Life Freed |]; subst.
  split; [reflexivity |]. intros child proc st Other Child Live.
  unfold visible_mapping, uses_shared_view. cbn [after_munmap root_mapping_detached launch].
  rewrite (proj2 (Pos.eqb_neq _ _) Other). cbn [andb negb].
  change (retain_child_mapping (launch s) (host_of (after_munmap s (root_pid (launch s)) p
    (Returnstate (int_arg 0) k m') true)) (mapping (host_of s)) = mapping (host_of s)).
  unfold retain_child_mapping.
  assert (ChildAfter : current_process (after_munmap s (root_pid (launch s)) p
    (Returnstate (int_arg 0) k m') true) child = Some proc).
  { unfold current_process. cbn [after_munmap host_of runtime timed_process_host host_mapping processes update_life replace_processes].
    now rewrite PTree.gso. }
  assert (Retained : has_running_child (launch s) (host_of
    (after_munmap s (root_pid (launch s)) p (Returnstate (int_arg 0) k m') true)) = true).
  { apply running_child_characterizes_mapping_retention. exists child, proc, st. split; [exact Other | now split]. }
  now rewrite Retained.
Qed.

Theorem detached_view_dropped_without_live_children s actor host' :
  root_mapping_detached s = true -> has_running_child (launch s) (timed_process_host host') = false ->
  mapping (timed_process_host (merge_runtime s actor host')) = None.
Proof. intros Detached NoChildren. unfold merge_runtime, retain_child_mapping. now rewrite Detached, NoChildren. Qed.
