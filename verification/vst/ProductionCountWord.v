From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionCFrame ProductionExecution
  ProductionPrivateSchedule ProductionTimedFrame.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The monitor reads the single exported mapping. In particular it never
   uses the memory archived by the scheduler for an inactive process. *)
Definition field_bytes bytes z n := firstn (Z.to_nat n) (skipn (Z.to_nat z) (bytes : list memval)).
Definition count_word bytes := decode_val Mint32 (field_bytes bytes 788 4).
Definition view_count (v : option SharedView) :=
  match v with Some view => match count_word (shared_bytes view) with
    | Vint i => Z.to_nat (Int.unsigned i) | _ => O end | None => O end.
Definition log_meter run t := view_count (mapping (host_of (at_state run t))).

Lemma field_bytes_loaded m b bytes len z n : Mem.loadbytes m b 0 len = Some bytes ->
  0 <= z -> 0 <= n -> z + n <= len -> Mem.loadbytes m b z n = Some (field_bytes bytes z n).
Proof.
  intros Loaded Lo Size Fit. replace len with (z + (len-z)) in Loaded at 1 by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ Loaded ltac:(lia) ltac:(lia)) as (prefix & tail & Prefix & Rest & ->).
  rewrite Z.add_0_l in Rest. replace (len-z) with (n + (len-z-n)) in Rest by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ Rest ltac:(lia) ltac:(lia)) as (data & suffix & Data & _ & ->).
  unfold field_bytes. rewrite <- (Mem.loadbytes_length _ _ _ _ _ Prefix), skipn_app, skipn_all,
    Nat.sub_diag. cbn. rewrite <- (Mem.loadbytes_length _ _ _ _ _ Data), firstn_app,
    firstn_all, Nat.sub_diag, app_nil_r. exact Data.
Qed.

Lemma loaded_count_word m b bytes len : Mem.loadbytes m b 0 len = Some bytes -> 792 <= len ->
  Mem.load Mint32 m b 788 = Some (count_word bytes).
Proof.
  intros Image Fit. apply Mem.loadbytes_load; [exact (field_bytes_loaded _ _ _ _ 788 4 Image ltac:(lia) ltac:(lia) ltac:(lia))|].
  exists 197. reflexivity.
Qed.

Lemma count_imported b bytes raw m i : import_shared (Some (shared_view b bytes)) raw = Some m ->
  792 <= Z.of_nat (length bytes) -> Mem.load Mint32 m b 788 = Some (Vint (Int.repr i)) ->
  0 <= i <= Int.max_unsigned -> view_count (Some (shared_view b bytes)) = Z.to_nat i.
Proof.
  intros Import Fit Load Range. rewrite (loaded_count_word m b bytes _ (imported_view_is_current _ _ _ Import) Fit) in Load.
  injection Load as Eq. unfold view_count. cbn [shared_bytes] in Eq |- *. rewrite Eq, Int.unsigned_repr by exact Range. reflexivity.
Qed.

Lemma count_export b bytes m next region : 792 <= Z.of_nat (length bytes) ->
  Mem.loadbytes m b 0 (Z.of_nat (length bytes)) = Some bytes -> ticket_effect False b m next ->
  export_shared (Some (shared_view b bytes)) next = Some region ->
  (view_count (Some (shared_view b bytes)) <= view_count region)%nat.
Proof.
  intros Fit Before Effect Export. cbn [export_shared shared_bytes shared_block] in Export.
  destruct (Mem.loadbytes next b 0 (Z.of_nat (length bytes))) as [out|] eqn:After; [|discriminate Export].
  injection Export as <-. pose proof (loaded_count_word _ _ _ _ Before Fit) as Old.
  pose proof (loaded_count_word _ _ _ _ After Fit) as New. unfold view_count. cbn [shared_bytes].
  destruct Effect as [Frame|(_ & i & Bound & Prev & Post)].
  - assert (Keep : Mem.load Mint32 next b 788 = Some (count_word bytes)).
    { eapply Mem.load_unchanged_on; [exact Frame| |exact Old]. intros z Bound. split; [reflexivity|].
      right. change (788 <= z < 788+4) in Bound. lia. }
    rewrite Keep in New. injection New as <-. apply Nat.le_refl.
  - rewrite Old in Prev. rewrite New in Post. injection Prev as X. injection Post as Y.
    rewrite X, Y, !Int.unsigned_repr by lia. lia.
Qed.

Definition count_guard program b s op := match op with
  | ProcessAction who CStep => c_ticket s who /\
      (forall p st, current_process s who = Some p -> life p = Running st ->
       Mem.valid_block (state_mem st) b /\ ClightStackPrivate.apart_stack below_main b st)
  | _ => private_timer program b (runtime s) op end.

Lemma count_schedule program b bytes s who after :
  ProgramLink.linked = Some program -> root_mapping_detached s = false ->
  mapping (host_of s) = Some (shared_view b bytes) -> 792 <= Z.of_nat (length bytes) ->
  count_guard program b s (ProcessAction who CStep) ->
  schedule MmapGuard.linux_step (globalenv program) (host_of s) who CStep after ->
  (view_count (mapping (host_of s)) <= view_count (mapping after))%nat.
Proof.
  intros Linked Attached Map Fit [Ticket Safe] Schedule.
  assert (Visible : visible_mapping s (Some who) = mapping (host_of s)) by
    (unfold visible_mapping, uses_shared_view; now rewrite Attached).
  destruct Ticket as [Ticket _]. specialize (Ticket program b Linked Visible Safe False ltac:(contradiction)).
  inversion Schedule as [w reduced self proc st synced op result region Here Live Import Reduce Export]; subst.
  assert (Same : mapping reduced = Some (shared_view b bytes)) by (destruct Reduce; congruence || exact Map).
  change (view_count (mapping (host_of s)) <= view_count region)%nat. rewrite Map.
  destruct result as [next|code]; cbn [reconcile] in Export; rewrite Same in Export.
  - pose proof (Ticket proc st synced Here Live Import next reduced Reduce ltac:(congruence)) as Frame.
    rewrite Map in Import. exact (count_export _ _ _ _ _ Fit (imported_view_is_current _ _ _ Import) Frame Export).
  - injection Export as <-. apply Nat.le_refl.
Qed.

Theorem count_kernel points program b n s op after :
  ProgramLink.linked = Some program -> production_step program (linux points) s (KernelEvent op) after ->
  attached_backing s b n -> 792 <= n -> count_guard program b s op ->
  (view_count (mapping (host_of s)) <= view_count (mapping (host_of after)))%nat.
Proof.
  intros Linked Move (Attached & (bytes & Map & <-) & _) Fit Guard.
  inversion Move as [before event next Step| | |]; subst.
  assert (Visible : uses_shared_view s (timed_actor op) = true)
    by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
  unfold runtime_for in Step. rewrite Visible in Step.
  cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping mapping root_mapping_detached launch]. rewrite Attached.

  change (view_count (mapping (host_of s)) <= view_count (mapping (timed_process_host next)))%nat.
  destruct op as [|who op| |]; try solve [rewrite (private_timed_step _ _ _ _ _ _ Linked Step Map Guard); apply Nat.le_refl].
  destruct op; try solve [rewrite (private_timed_step _ _ _ _ _ _ Linked Step Map Guard); apply Nat.le_refl].
  inversion Step as [|w now requests prod pid after Idle (prog & Link & Schedule)| |]; subst.
  assert (prog = program) as -> by congruence.
  eapply count_schedule; [exact Linked|exact Attached|exact Map|exact Fit|exact Guard|].
  unfold host_of. rewrite <- H. exact Schedule.
Qed.
