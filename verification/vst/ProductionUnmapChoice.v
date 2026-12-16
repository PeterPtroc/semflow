From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionClockFrame ProductionExecution
  ProductionRootKernel ProductionSingleRoot ProductionSoloExternal ProductionSoloIO ProductionUnmap ProductionWriteSite.
From SemFlow Require ProductionComposition ProductionDiagnostics.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

From SemFlow Require Import ProductionSoloUnmap ProductionStartupFrame.
From SemFlow Require ProcessPrivateStore ProductionWaitFrame.
Local Transparent mpred Nveric Sveric.

Lemma retained_unmap call ep s v size k m after :
  attached_root call (host_of s) s -> root_alone call ep (munmap_request v size k m) (host_of s) ->
  mapping (host_of s) = Some v -> scheduled_munmap (root_pid call) CleanupFailed s after ->
  exists err out, Mem.storev Mint32 m ep (int_arg err) = Some out /\
    attached_root call (host_of after) after /\
    root_alone call ep (Returnstate (Vint Int.mone) k out) (host_of after) /\
    mapping (host_of after) = Some v /\ attached_resources s after.
Proof.
  intros [_ Launch Idle Attached Closed] Only Map Done.
  inversion Done as [|before pid p view len cont old out err Owner Active Image Length Pos Found Live Error Store]; subst before pid after.
  rewrite Map in Image. injection Image as <-. unfold current_process in Found.
  rewrite (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found)) in Live,Store |- *.
  cbn [life munmap_request] in Live. injection Live as Esize Ek Em. subst len cont old.
  exists err,out. split; [exact Store|]. split; [constructor;assumption || reflexivity|]. split.
  - unfold root_alone in *. cbn [after_munmap host_of host_mapping runtime timed_process_host processes update_life
      replace_processes parent_pid errno_cell]. now rewrite Only,PTree.set2.
  - split; [exact Map|repeat split].
Qed.

Theorem fair_unmap_choice points program call run ep v size k m i freed :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  Int64.unsigned size = mapped_length v -> 0 < mapped_length v ->
  Mem.free m (shared_block v) 0 (mapped_length v) = Some freed ->
  attached_root call (host_of (at_state run i)) (at_state run i) ->
  root_alone call ep (munmap_request v size k m) (host_of (at_state run i)) -> mapping (host_of (at_state run i)) = Some v ->
  exists j, let s := at_state run (S j) in (i <= j)%nat /\ attached_resources (at_state run i) s /\
    (detached_root call ep (Returnstate (int_arg 0) k freed) s \/
     (~ cleanup_available run /\ attached_root call (host_of s) s /\ mapping (host_of s) = Some v /\
      exists err out, Mem.storev Mint32 m ep (int_arg err) = Some out /\
      root_alone call ep (Returnstate (Vint Int.mone) k out) (host_of s))).
Proof.
  intros Exec Fair Size Positive Release Root Only Map.
  pose proof (Mem.free_range_perm _ _ _ _ _ Release) as Rights.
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
  rewrite <- (attached_host _ _ _ Here) in Only,Map.
  assert (At : attached_root call (host_of (at_state run j)) (at_state run j)).
  { rewrite (attached_host _ _ _ Here). exact Here. }
  assert (Cases : reply = ExternalOK \/ reply = CleanupFailed) by (inversion Done; [left|right]; reflexivity).
  exists j. split; [exact Later|]. destruct Cases as [->| ->].
  - destruct (solo_after_unmap _ _ _ _ _ _ _ _ At Only Map Done) as (out & Free & End & Writer & Next & Clock).
    rewrite Release in Free. injection Free as <-. split; [|left;exact End].
    exact (conj (eq_trans Writer Active) (single_root_resources_trans _ _ _ Frame Next)).
  - destruct (retained_unmap _ _ _ _ _ _ _ _ At Only Map Done) as (err & out & Store & R & O & View & Next).
    split; [exact (ProductionRootKernel.attached_trans _ _ _ (conj Active Frame) Next)|]. right.
    split; [intro Good; exact (Good j _ Action I)|]. split; [exact R|]. split; [exact View|].
    exists err,out. exact (conj Store O).
Qed.
