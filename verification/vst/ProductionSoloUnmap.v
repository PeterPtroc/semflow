From Coq Require Import Lia List PArith ZArith.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionClockFrame ProductionExecution
  ProductionRootKernel ProductionSingleRoot ProductionSoloExternal ProductionSoloIO ProductionUnmap ProductionWriteSite.
From SemFlow Require ProductionComposition ProductionDiagnostics.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Lemma unmap_selected points program call w ep s v size k m event after :
  attached_root call w s -> root_alone call ep (munmap_request v size k m) w ->
  event_process event = Some (root_pid call) -> production_step program (linux points) s event after ->
  exists reply, event = ExternalEvent (root_pid call) reply /\ scheduled_munmap (root_pid call) reply s after.
Proof.
  intros Phase Only Selected Step.
  assert (Untimed : ~ timed_control (munmap_request v size k m)) by
    (unfold timed_control,kernel_control; simpl; intuition discriminate).
  destruct (solo_external_selected _ _ _ _ _ _ _ _ _ Phase Only Untimed Selected Step) as (reply & -> & Ext).
  exists reply. split; [reflexivity|].
  assert (Actual : forall p st, current_process s (root_pid call) = Some p -> life p = Running st ->
    st = munmap_request v size k m).
  { unfold current_process. rewrite (attached_host _ _ _ Phase). intros p st Found Live.
    rewrite (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found)) in Live. now injection Live. }
  destruct (external_output_or_unmap _ _ _ _ _ _ (attached_closed _ _ _ Phase)
    ltac:(intros p st Found Live;rewrite (Actual _ _ Found Live);right;right;reflexivity) Ext)
    as [Done|(p & st & synced & next & view & Found & Live & _ & Format & _)]; [exact Done|].
  rewrite (Actual _ _ Found Live) in Format. inversion Format.
Qed.

Definition detached_root call ep st s := launch s = call /\ root_alone call ep st (host_of s) /\
  mapping (host_of s) = None /\ pending_sleeps (runtime s) = PTree.empty _ /\
  root_mapping_detached s = true /\ input_stream (libc s) = None.

Lemma solo_after_unmap call ep s v size k m after :
  attached_root call (host_of s) s -> root_alone call ep (munmap_request v size k m) (host_of s) ->
  mapping (host_of s) = Some v -> scheduled_munmap (root_pid call) ExternalOK s after ->
  exists freed, Mem.free m (shared_block v) 0 (mapped_length v) = Some freed /\
    detached_root call ep (Returnstate (int_arg 0) k freed) after /\ active_output after = active_output s /\
    single_root_resources s after /\ timeline after = timeline s.
Proof.
  intros [_ Launch Idle Attached Closed] Only Map Done.
  inversion Done as [before pid p view len cont old freed Owner Active Image Length Pos Found Live Free|]; subst before pid after.
  rewrite Map in Image. injection Image as <-. unfold current_process in Found.
  rewrite (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found)) in Live |- *.
  cbn [life munmap_request] in Live. injection Live as Esize Ek Em. subst len cont old.
  exists freed. split; [exact Free|]. split; [|repeat split].
  split; [exact Launch|]. split.
  - unfold root_alone in *. cbn [after_munmap host_of host_mapping runtime timed_process_host processes update_life
      replace_processes parent_pid errno_cell]. now rewrite Only,PTree.set2.
  - split; [|exact (conj Idle (conj eq_refl Closed))].
    cbn [after_munmap host_of runtime timed_process_host host_mapping mapping]. unfold retain_child_mapping.
    destruct (has_running_child _ _) eqn:Child; [|reflexivity].
    apply running_child_characterizes_mapping_retention in Child.
    destruct Child as (who & q & st & Other & At & _). rewrite Launch in Other.
    cbn [update_life replace_processes processes] in At. rewrite PTree.gso in At by exact Other.
    contradiction (Other (proj1 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only At))).
Qed.

Theorem fair_solo_unmap points program call run origin ep fd out v size k m i :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  ProductionComposition.fault_free run -> Int64.unsigned size = mapped_length v -> 0 < mapped_length v ->
  Mem.range_perm m (shared_block v) 0 (mapped_length v) Cur Freeable ->
  write_site call origin v ep fd out (munmap_request v size k m) (at_state run i) ->
  exists j freed, let s := at_state run (S j) in (i <= j)%nat /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    Mem.free m (shared_block v) 0 (mapped_length v) = Some freed /\
    detached_root call ep (Returnstate (int_arg 0) k freed) s /\
    active_output s = Some (output_file (root_pid call) fd out) /\
    single_root_resources (at_state run i) s /\ timeline s = timeline (at_state run i).
Proof.
  intros Exec Fair Healthy Size Positive Rights [Root Only Map [File _]].
  assert (Enabled : forall now, pid_enabled program (linux points) (root_pid call) (at_clock (at_state run i) now)).
  { intro now. set (s := at_clock (at_state run i) now). set (pid := root_pid call).
    set (pr := process None ep (Running (munmap_request v size k m))).
    assert (Found : current_process s pid = Some pr).
    { unfold current_process. change (PTree.get pid (processes (host_of (at_state run i))) = Some pr).
      unfold root_alone in Only. unfold pid. rewrite Only,PTree.gss. reflexivity. }
    assert (Owner : launch s = call) by exact (attached_launch _ _ _ Root).
    assert (Idle : PTree.get pid (pending_sleeps (runtime s)) = None).
    { change (PTree.get pid (pending_sleeps (runtime (at_state run i))) = None).
      rewrite (attached_idle _ _ _ Root). apply PTree.gempty. }
    destruct (scheduled_munmap_enabled s pr v size k m (attached_view _ _ _ Root) Map Size Positive
      ltac:(rewrite Owner;exact Found) eq_refl Rights) as (after & Step).
    rewrite Owner in Step. exists (ExternalEvent pid ExternalOK),after. split; [reflexivity|].
    eapply ProductionExternal; [exact Found|reflexivity|exact Idle|inversion Step;reflexivity|right;left;exact Step]. }
  destruct (fair_solo_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Root Only Enabled)
    as (j & event & Later & Here & [Active Frame] & Time & Action & Selected & Move).
  destruct (unmap_selected _ _ _ _ _ _ v size k m _ _ Here Only Selected Move) as (reply & -> & Done).
  assert (Ok : reply = ExternalOK).
  { inversion Done; [reflexivity|]. exfalso. apply Healthy. exists j, (ExternalEvent (root_pid call) CleanupFailed).
    split; [congruence|exact I]. }
  subst reply. rewrite <- (attached_host _ _ _ Here) in Only,Map.
  assert (At : attached_root call (host_of (at_state run j)) (at_state run j)).
  { rewrite (attached_host _ _ _ Here). exact Here. }
  destruct (solo_after_unmap _ _ _ _ _ _ _ _ At Only Map Done) as (freed & Free & End & Writer & Next & Clock).
  exists j,freed. exact (conj Later (conj Action (conj Free (conj End (conj (eq_trans Writer (eq_trans Active File))
    (conj (single_root_resources_trans _ _ _ Frame Next) (eq_trans Clock Time))))))).
Qed.
