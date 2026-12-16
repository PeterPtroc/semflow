From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionRootKernel
  ProductionActionSpan ProductionRootSpan ProductionParent ProductionLedger ProductionMappedReport ProductionStartupFrame.
From SemFlow Require MainChildLedger ProductionReadStat ProductionDiagnosticFrame ProductionLibc
  ProductionDiagnostics ProductionWaitFrame SharedProjection ProcessProjectionLifecycle ConfigLibc ConfigWords WorkerSpawnResources.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation request msg k := (Callstate ProductionReadStat.perror_external [msg] k).

Lemma external_unless_killed program ext s pid p st event after :
  current_process s pid = Some p -> life p = Running st ->
  PTree.get pid (pending_sleeps (runtime s)) = None -> uses_shared_view s (Some pid) = true ->
  ~ timed_control st -> production_step program ext s event after -> event_process event = Some pid ->
  event <> SigkillDelivered pid -> exists reply, event = ExternalEvent pid reply /\
    external_call ext program pid reply s after.
Proof.
  intros Found Live Idle Visible Untimed Step Selected Clean.
  destruct Step as [s op next Timed | s file next file' result Open Write |
    s after who reply pr ef args ret cc operands k m Present At Free Clock External |
    s who pr source Signal Other Present Parent At].
  - change (timed_actor op = Some pid) in Selected. rewrite Selected in Timed.
    unfold runtime_for in Timed. rewrite Visible in Timed. unfold current_process, host_of in Found.
    remember (runtime s) as rt eqn:Runtime in *.
    destruct Timed as [w now sleeps future Advance | w now sleeps kind who w' Free Move |
      w now sleeps who pr src synced req Free Present At Import Enter |
      w now sleeps who pr src synced req wake out view Waiting Present At Import Wake Export];
      try discriminate Selected; injection Selected as ->.
    + destruct Move as (linked & Link & Move). inversion Move as [a z who pr src sync act life' region Present At Import Reduced Export]; subst.
      cbn [timed_process_host] in Found. assert (pr = p) as -> by congruence.
      assert (src = st) as -> by congruence. exfalso. apply Untimed. left.
      rewrite <- (ProductionRootKernel.kernel_control_with_mem st sync).
      exact (ProductionRootKernel.has_kernel_control _ _ _ _ _ _ _ _ Reduced).
    + cbn [timed_process_host] in Found. assert (pr = p) as -> by congruence.
      assert (src = st) as -> by congruence. exfalso. apply Untimed.
      rewrite <- (ProductionRootKernel.timed_control_with_mem st synced). inversion Enter; subst. right;left;reflexivity.
    + cbn [pending_sleeps] in Idle. congruence.
  - cbn [event_process] in Selected. injection Selected as Owner. rewrite Owner in Write.
    unfold runtime_for in Write. rewrite Visible in Write. unfold current_process, host_of in Found.
    inversion Write as [|w now sleeps out pr src synced answer dest bytes region Free Present At Import Call Export]; subst.
    match goal with Eq : timed_host _ _ _ = runtime s |- _ => rewrite <- Eq in Found end.
    cbn [timed_process_host] in Found. assert (pr = p) as -> by congruence.
    assert (src = st) as -> by congruence. rewrite <- (ProductionRootKernel.timed_control_with_mem st synced) in Untimed.
    destruct Call; exfalso; apply Untimed; right;right;reflexivity.
  - cbn [event_process] in Selected. injection Selected as ->. exists reply. now split.
  - exfalso. apply Clean. cbn [event_process] in Selected. congruence.
Qed.

Theorem fair_concurrent_perror points program call run n eb eo b base msg k ids label old P R :
  let pid := root_pid call in let ep := Vptr eb eo in
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) -> P = (errno_bytes eb eo * R)%logic ->
  (forall jm, (P * TT)%logic (m_phi jm) -> ConfigLibc.dry_cstring (m_dry jm) msg (ConfigWords.bytes label)) ->
  Mem.load Mint32 (m_dry base) eb (Ptrofs.unsigned eo) = Some (Vint old) -> ledger pid ids (at_state run n) ->
  at_control pid None ep b (m_dry base) (request msg k) (at_state run n) ->
  exists j ready, (n <= j)%nat /\ not_selected run pid n j /\
    action_at run j = Some (ExternalEvent pid ExternalOK) /\
    (forall i, (n <= i <= j)%nat -> pid_enabled program (linux points) pid (at_state run i)) /\
    ledger pid ids (at_state run (S j)) /\
    at_control pid None ep b (m_dry ready) (Returnstate Vundef k) (at_state run (S j)) /\
    Mem.valid_block (m_dry ready) b /\ (P * TT)%logic (m_phi ready).
Proof.
  intros pid ep Exec Fair Err Align Valid Outside Owned Shape Label Load Ledger Control.
  set (phase := fun s => reachable program (linux points) call s /\ ledger pid ids s /\
    at_control pid None ep b (m_dry base) (request msg k) s).
  assert (Start : phase (at_state run n)) by exact (conj (execution_reaches_states _ _ _ _ Exec n) (conj Ledger Control)).
  assert (Active : forall s, phase s -> ~ returned call s /\ pid_enabled program (linux points) pid s).
  { intros s [Reach [_ (oldbytes & bytes & archived & Found & Idle & Map & Size & Import)]]. split.
    - intros (status & pr & mem & Present & _ & Return). unfold pid in Found.
      rewrite Found in Present. injection Present as <-. discriminate Return.
    - destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
      destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct (Outside bytes) Owned)
        as (jm & Dry & Frame). subst fresh.
      refine (perror_ready_enabled points program call _ _ _ _ _ _ _ _ label old Found Idle Map Err Refresh
        (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct)
        (ProductionDiagnosticFrame.reachable_report_ready _ _ _ _ Reach) (Label _ Frame) _ _).
      + rewrite (Mem.load_storebytes_other _ _ _ _ _ Direct Mint32 eb _ (or_introl Err)). exact Load.
      + rewrite Shape,VST.msl.seplog.sepcon_assoc in Frame. exact (errno_bytes_access _ _ _ _ Align Frame). }
  assert (Peers : forall s event s', phase s -> production_step program (linux points) s event s' ->
    event_process event <> Some pid -> phase s').
  { intros s event s' H Step Other. pose proof (proj1 (Active s H)) as Running. destruct H as (Reach & Inv & At).
    split; [eapply ReachStep; eassumption|]. split.
    - eapply ledger_local_frame; [exact Inv|exact Step|now left].
    - eapply at_control_peer; eassumption. }
  destruct (first_fair_selection _ _ _ _ _ _ phase Exec Fair Start Active Peers)
    as (j & event & Time & Wait & (Reach & Inv & bytes0 & bytes & archived & Found & Idle & Map & Size & Import) & Action & Selected & Move).
  set (s := at_state run j) in *.
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct (Outside bytes) Owned)
    as (jm & Dry & Frame). subst fresh.
  pose proof Map as Visible. unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate Map].
  pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach)) as Launch.
  assert (Attached : root_mapping_detached s = false).
  { unfold uses_shared_view, pid in Uses. rewrite Launch, Pos.eqb_refl in Uses. now destruct (root_mapping_detached s). }
  assert (Clean : event <> SigkillDelivered pid) by (intro Bad; subst event; exact (linux_root_immune _ _ _ _ Exec j Action)).
  assert (Untimed : ~ timed_control (request msg k archived)).
  { unfold timed_control,kernel_control,ProductionReadStat.perror_external. simpl. intuition discriminate. }
  destruct (external_unless_killed _ _ _ _ _ _ _ _ Found eq_refl Idle Uses Untimed Move Selected Clean) as (reply & -> & Ext).
  destruct (perror_reply_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Found Map Visible Err Refresh
    (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct) Ext)
    as (out & error & log & attempt & emitted & -> & Update & Errno & Sync).
  assert (Kept : exists ready, m_dry ready = out /\ Mem.valid_block (m_dry ready) b /\ (P * TT)%logic (m_phi ready)).
  { assert (Region : Mem.valid_block (m_dry jm) b).
    { unfold Mem.valid_block. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Direct). exact Valid. }
    destruct error as [err|].
    - rewrite Shape,VST.msl.seplog.sepcon_assoc in Frame |- *.
      destruct (ProductionWaitFrame.errno_bytes_store jm eb eo (int_arg err) out _ Frame Errno) as (ready & Dry & Keep).
      exists ready. split; [exact Dry|]. split; [rewrite Dry; eapply Mem.store_valid_block_1; [exact Errno|exact Region]|exact Keep].
    - exists jm. split; [symmetry; exact Errno|exact (conj Region Frame)]. }
  destruct Kept as (ready & Dry & Valid' & Keep). subst out.
  exists j,ready. refine (conj Time (conj Wait (conj Action (conj _ (conj _ (conj _ (conj Valid' Keep))))))).
  - intros i Range. destruct (prefix_selection _ _ _ _ n i pid phase Exec (proj1 Range) Start Peers)
      as [[_ Here]|(t & e & Interval & _ & _ & Act & Sel & _)].
    + exact (proj2 (Active _ Here)).
    + exfalso. exact (Wait t e ltac:(lia) Act Sel).
  - rewrite Update. intro child. rewrite <- (Inv child). eapply iff_trans;
      [eapply MainChildLedger.set_life_keeps_parent; [exact Found|reflexivity]|reflexivity].
  - rewrite Update. exists bytes,bytes,(m_dry ready). split.
    + apply PTree.gss.
    + split; [exact Idle|]. split; [|exact (conj eq_refl Sync)].
      unfold visible_mapping, uses_shared_view, host_of, ProductionLibc.update_libc, merge_runtime. simpl.
      rewrite Attached. reflexivity.
Qed.
