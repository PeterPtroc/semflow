From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep MainForkEntry ProductionControl ProductionExecution
  ProductionConcurrentFork ProductionLedger ProductionParent ProductionRootKernel ProductionSpawn
  ProductionStartupFrame ProductionCFrame ProductionActionSpan WorkerSpawnResources.
From SemFlow Require MainChildLedger MainChildEntry MainSpawnLoop ConfigActors ProductionForkDenied
  ProductionWaitFrame SharedProjection WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

(* During the wait for fork the image in the parent may go stale. Import
   once at the actual kernel step, then update only the private errno. *)
Theorem partial_denied_reply points program call run n eb eo b base k ve te ids P R :
  let pid := root_pid call in
  concurrent_denial points program call run n eb eo b (m_dry base) k ve te ids ->
  eb <> b -> Mem.valid_block (m_dry base) b -> private_to b P ->
  (P * TT)%logic (m_phi base) -> P = (errno_bytes eb eo * R)%logic ->
  exists j err ready, (n <= j)%nat /\ not_selected run pid n j /\
    action_at run j = Some (KernelEvent (ProcessAction pid (ForkFailed err))) /\
    can_replay (at_state run j) pid /\ ledger pid ids (at_state run (S j)) /\
    at_control pid None (Vptr eb eo) b (m_dry ready) (Returnstate (Vint Int.mone) (fork_cont k ve te)) (at_state run (S j)) /\
    (err = 11 \/ err = 12) /\ Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (int_arg err) /\
    Mem.valid_block (m_dry ready) b /\ (P * TT)%logic (m_phi ready).
Proof.
  intros pid (j & err & next & Time & Wait & Event & Replay & Ledger & Here & Attached & Step & Project)
    Err Valid Outside Owned Shape.
  destruct Here as (old & bytes & archived & Found & Idle & Map & Size & Import).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (shared_refresh_preserves_private_assertion _ _ _ _ Direct (Outside bytes) Owned) as (jm & Dry & Frame).
  subst fresh. unfold visible_mapping in Map. destruct uses_shared_view; [|discriminate Map].
  destruct (ProductionForkDenied.failed_fork_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Found Map Refresh Err Step)
    as (out & Errors & Store & Sync & Changed).
  rewrite Shape,VST.msl.seplog.sepcon_assoc in Frame.
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Frame Store) as (ready & Dry & Keep). subst out.
  assert (Host : host_of (at_state run (S j)) = next).
  { rewrite Project. unfold projected_action, host_of. cbn [project_kernel runtime merge_runtime timed_process_host].
    rewrite Attached. now destruct next. }
  exists j,err,ready. refine (conj Time (conj Wait (conj Event (conj Replay (conj _ (conj _ (conj Errors (conj _ (conj _ _))))))))).
  - unfold ledger. rewrite Host,Changed. intro child. rewrite <- (Ledger child).
    eapply iff_trans; [eapply MainChildLedger.set_life_keeps_parent; [exact Found|reflexivity]|reflexivity].
  - exists bytes,bytes,(m_dry ready). unfold current_process. rewrite Host,Changed. split.
    + apply PTree.gss.
    + split; [rewrite Project; exact Idle|]. split; [|exact (conj eq_refl Sync)].
      unfold visible_mapping, uses_shared_view. rewrite Host,Changed.
      replace (root_mapping_detached (at_state run (S j))) with false by (rewrite Project; symmetry; exact Attached).
      reflexivity.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - unfold Mem.valid_block in *. rewrite (Mem.nextblock_store _ _ _ _ _ _ Store), (Mem.nextblock_storebytes _ _ _ _ _ Direct). exact Valid.
  - rewrite Shape,VST.msl.seplog.sepcon_assoc. exact Keep.
Qed.
