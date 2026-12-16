From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  MainForkEntry ProductionStartupFrame.
From SemFlow Require ProcessProjectionLifecycle MmapGuard ProcessPrivateStore ProductionDiagnostics ProductionWaitFrame ProductionMainInitialize.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The PID table and the other processes are untouched, including when
   the parent has already spawned a nonempty prefix of the family. *)
Lemma failed_fork_effect ge w pid eb eo k ve te archived m view err after :
  let p := process None (Vptr eb eo) (Running (fork_callstate k ve te archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some view ->
  import_shared (Some view) archived = Some m -> eb <> shared_block view ->
  schedule MmapGuard.linux_step ge w pid (ForkFailed err) after ->
  exists out, (err = 11 \/ err = 12) /\ Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some out /\
    import_shared (Some view) out = Some out /\
    after = update_life (host (processes w) (Some view) (semaphore_set w) (adjustments w)) pid p
      (Running (Returnstate (Vint Int.mone) (fork_cont k ve te) out)).
Proof.
  intros p Present Map Sync Private Move.
  assert (Stock : schedule clight_internal_step ge w pid (ForkFailed err) after).
  { eapply linux_external_schedule_is_stock; [exact Present|reflexivity|exact Move]. }
  inversion Stock as [before changed who pr st imported op next region Found Live Imported Reduced Export]; subst.
  assert (pr = p) as -> by congruence.
  change (Running (fork_callstate k ve te archived) = Running st) in Live. injection Live as <-.
  change (import_shared (mapping w) archived = Some imported) in Imported. rewrite Map, Sync in Imported. injection Imported as <-.
  unfold fork_callstate, fork_external in Reduced. cbn [with_mem] in Reduced.
  inversion Reduced; subst; cbn [local_c_state] in *; try contradiction.
  match goal with Store : set_errno _ m err = Some ?out |- _ =>
    change (Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some out) in Store;
    pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _
      (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Sync) Private Store) as Fresh;
    cbn [reconcile state_mem] in Export;
    rewrite Map, (shared_snapshot_round_trip _ _ _ Fresh) in Export; injection Export as <-;
    exists out; split; [assumption|exact (conj Store (conj Fresh eq_refl))]
  end.
Qed.

Theorem first_denied_reply points program call run j w after eb eo k ve te jm view err R :
  attached_root call w (at_state run j) ->
  root_alone call (Vptr eb eo) (fork_callstate k ve te (m_dry jm)) w ->
  schedule MmapGuard.linux_step (globalenv program) w (root_pid call) (ForkFailed err) after ->
  attached_root call after (at_state run (S j)) ->
  at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) (ForkFailed err))
      (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> eb <> shared_block view ->
  (errno_bytes eb eo * R)%logic (m_phi jm) ->
  exists ready, root_alone call (Vptr eb eo) (Returnstate (Vint Int.mone) (fork_cont k ve te) (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (int_arg err) /\
    (errno_bytes eb eo * R)%logic (m_phi ready) /\ attached_resources (at_state run j) (at_state run (S j)).
Proof.
  intros At Alone Move Post Project Map Sync Private Owned.
  pose proof (f_equal (PTree.get (root_pid call)) Alone) as Present. rewrite PTree.gss in Present.
  destruct (failed_fork_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Present Map Sync Private Move) as (out & _ & Store & Fresh & ->).
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Owned Store) as (ready & Dry & Frame). subst out.
  exists ready. split; [eapply ProductionMainInitialize.root_running_update; [exact Alone|reflexivity]|].
  refine (conj eq_refl (conj eq_refl (conj eq_refl (conj Fresh (conj _ (conj Frame _)))))).
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - unfold attached_resources, ProductionSingleRoot.single_root_resources.
    rewrite (attached_host _ _ _ Post), (attached_host _ _ _ At), Project. repeat split; try reflexivity; try assumption.
    cbn [project_kernel acquired_resources]. now rewrite app_nil_r.
Qed.
