From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionMainInitialize ProductionStartupFrame.
From SemFlow Require MmapGuard ProcessPrivateStore ProductionDiagnostics ProductionWaitFrame.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Either failed semaphore syscall writes only the private errno cell. *)
Lemma semaphore_error_effect ge w call eb eo ef types ret cc args k m view after :
  let st := Callstate (Ctypes.External ef types ret cc) args k m in
  root_alone call (Vptr eb eo) st w -> mapping w = Some view -> import_shared (Some view) m = Some m ->
  eb <> shared_block view -> schedule MmapGuard.linux_step ge w (root_pid call) SemaphoreCallFailed after ->
  exists err out, Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some out /\
    root_alone call (Vptr eb eo) (Returnstate (Vint Int.mone) k out) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) out = Some out.
Proof.
  intros source Alone Map Sync Private Move.
  set (root := process None (Vptr eb eo) (Running source)).
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Stock : schedule clight_internal_step ge w (root_pid call) SemaphoreCallFailed after).
  { eapply linux_external_schedule_is_stock; [exact Present| |exact Move]. reflexivity. }
  inversion Stock as [before changed pid p st imported op next region Found Live Imported Reduced Export]; subst.
  assert (p = root) as -> by congruence.
  change (Running source = Running st) in Live. injection Live as <-.
  change (import_shared (mapping w) m = Some imported) in Imported. rewrite Map, Sync in Imported. injection Imported as <-.
  unfold source in Reduced. cbn [with_mem] in Reduced.
  inversion Reduced; subst; cbn [local_c_state] in *; try contradiction;
    lazymatch goal with Store : set_errno _ m ?err = Some ?out |- _ =>
      change (Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some out) in Store;
      pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Store) as Fresh;
      cbn [reconcile state_mem] in Export;
      rewrite Map, (shared_snapshot_round_trip _ _ _ Fresh) in Export; injection Export as <-;
      exists err, out; split; [exact Store|]; split;
      [eapply ProductionMainInitialize.root_running_update; [exact Alone|reflexivity]|exact (conj eq_refl (conj eq_refl (conj eq_refl Fresh)))]
    end.
Qed.

Theorem denied_call_reply points program call run eb eo j w ef types ret cc args k jm view R :
  denied_request points program call run (Vptr eb eo) j w (Callstate (Ctypes.External ef types ret cc) args k (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> eb <> shared_block view ->
  (errno_bytes eb eo * R)%logic (m_phi jm) ->
  exists after ready err,
    attached_root call after (at_state run (S j)) /\
    root_alone call (Vptr eb eo) (Returnstate (Vint Int.mone) k (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (int_arg err) /\
    (errno_bytes eb eo * R)%logic (m_phi ready) /\
    ProductionRootKernel.attached_resources (at_state run j) (at_state run (S j)).
Proof.
  intros (after & At & Alone & Event & Move & Project & Post) Map Sync Private Owned.
  destruct (semaphore_error_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ Alone Map Sync Private Move)
    as (err & out & Store & Reply & Region & SetSame & Adj & Fresh).
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Owned Store) as (ready & Dry & Frame). subst out.
  exists after,ready,err. refine (conj Post (conj Reply (conj Region (conj SetSame (conj Adj (conj Fresh (conj _ (conj Frame _)))))))).
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - unfold attached_resources, ProductionSingleRoot.single_root_resources.
    rewrite (attached_host _ _ _ Post), (attached_host _ _ _ At), Project. repeat split; try reflexivity; try assumption. cbn [project_kernel acquired_resources]. now rewrite app_nil_r.
Qed.
