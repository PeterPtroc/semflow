From SemFlow Require Import ProductionPrivateProgress ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainChildLedger MainReapEntry MainReapReturn ProcessCore ProcessSleep
  ProductionControl ProductionExecution ProductionLedger ProductionParent ProductionWait ProductionWaitFrame.
From SemFlow Require ConfigNumberEntry MainWait MmapGuard ProductionComposition ProductionDiagnostics ProgramLink WaitStatus.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation errno_call k := (Callstate ConfigNumberEntry.number_errno_external nil k).

Lemma errno_schedule_effect ge w pid ep k archived fresh b bytes op after :
  let p := process None ep (Running (errno_call k archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  schedule MmapGuard.linux_step ge w pid op after ->
  op = CStep /\ after = update_life w pid p (Running (Returnstate ep k fresh)).
Proof.
  intros p Found Map Refresh Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (errno_call k archived) = Running original) in Live. injection Live as <-.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = fresh) as -> by congruence.
  change (reduce MmapGuard.linux_step ge pid p w (errno_call k fresh) op next reduced) in Reduce.
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  cbn [reconcile state_mem] in Export. rewrite Map, (shared_snapshot_round_trip _ _ _ Refresh) in Export.
  injection Export as <-. rewrite <- Map. destruct reduced. split; reflexivity.
Qed.

Theorem fair_root_errno points program call run n ep b base k F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) -> at_control pid None ep b base (errno_call k) (at_state run n) ->
  exists j, (n <= j)%nat /\ private_span run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ at_control pid None ep b base (Returnstate ep k) (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Inv Start.
  assert (Enabled : forall w bytes m fresh, PTree.get pid (processes w) = Some (process None ep (Running (errno_call k m))) ->
    mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) base = Some fresh ->
    import_shared (Some (shared_view b bytes)) m = Some fresh ->
    exists op next, schedule MmapGuard.linux_step (globalenv program) w pid op next).
  { intros w bytes m fresh Found Map Direct Refresh. exists CStep. eexists.
    eapply Scheduled with (original := errno_call k m) (synchronized := fresh) (w' := w) (region := mapping w)
      (l := Running (Returnstate ep k fresh)); [exact Found|reflexivity|now rewrite Map| |].
    - apply ReduceErrno.
    - cbn [reconcile state_mem]. rewrite Map. exact (shared_snapshot_round_trip _ _ _ Refresh). }
  destruct (fair_root_kernel _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Stable Inv Start
    ltac:(intro; right; right; now left) ltac:(intros; discriminate) Enabled)
    as (j & op & bytes & archived & fresh & Later & Wait & KernelReplay & Frame & Action & Clean & Found & Map & Direct & Refresh & Step & Idle & Uses).
  destruct (errno_schedule_effect _ _ _ _ _ _ _ _ _ _ _ Found Map Refresh Step) as (-> & Next).
  exists j. split; [exact Later|]. split.
  { assert (Cert : c_ticket (at_state run j) pid).
    { split.
      2: { right. eapply (ProductionConcurrentFork.replay_kernel program pid None ep b base (errno_call k));
          [exact Linked| |exact Enabled].
        destruct (prefix_selection _ _ _ _ _ _ _ _ Exec Later Start (at_control_peer points program _ _ _ _ _ _))
          as [(_ & Here)|(t & ev & Time & _ & _ & A & Sel & _)]; [exact Here|].
        contradiction (Wait t ev Time A Sel). }
      intros prog a Link _ _ whole _ q src sync Present Active Before out reduced Reduce _.
      unfold current_process, pid in Present. rewrite Found in Present. injection Present as <-. cbn [life] in Active. injection Active as <-.
      cbn [with_mem] in Reduce.
      inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
      left. apply Mem.unchanged_on_refl. }
    apply span_tick; [exact Wait|exact Action|exact Cert|]. unfold visible_mapping. fold pid in Uses. rewrite Uses, Next.
    assert (Visible : uses_shared_view (at_state run j) (Some pid) = true).
    { destruct (prefix_selection _ _ _ _ _ _ _ _ Exec Later Start (at_control_peer points program _ _ _ _ _ _))
        as [(_ & old & cur & m & _ & _ & View & _)|(t & ev & Time & _ & _ & A & Sel & _)].
      - unfold visible_mapping in View. destruct (uses_shared_view (at_state run j) (Some pid)); [reflexivity|discriminate View].
      - contradiction (Wait t ev Time A Sel). }
    rewrite Visible. reflexivity. }
  refine (conj Action (conj _ _)).
  - pose proof (proj2 Exec j) as Move. rewrite Action in Move. exact (Stable _ _ _ Frame (proj2 Move) (or_intror eq_refl)).
  - exists bytes, bytes, fresh. split.
    + unfold current_process. rewrite Next. apply PTree.gss.
    + refine (conj Idle (conj _ (conj eq_refl Direct))). unfold visible_mapping, pid. rewrite Uses, Next. exact Map.
Qed.

Theorem fair_errno_control_path points program call run n ep b base c d P F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) -> refresh_guard b base P ->
  errno_control_path (globalenv program) ep P c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, (n <= j)%nat /\ private_span run pid n j /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Inv Guard Path. revert n Inv.
  induction Path as [c|c mid d Step Tail IH]; intros n Inv Start.
  - exists n. split; [lia|]. split; [intros j batch Time; lia|auto].
  - assert (Progress : exists j, (n <= j)%nat /\ private_span run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
      F (at_state run (S j)) /\ at_control pid None ep b base mid (at_state run (S j))).
    { destruct Step as [c mid LocalStep|k].
      - exact (framed_root_private_step _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Stable Inv Start
          (guarded_source _ _ _ _ _ _ _ _ P Guard LocalStep)
          (guarded_private_step program (linux points) pid None ep b base c mid P Guard LocalStep)).
      - exact (fair_root_errno _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Stable Inv Start). }
    destruct Progress as (j & Later & Quiet & Action & Kept & Next).
    destruct (IH (S j) Kept Next) as (t & Time & Post & End). exists t. split; [lia|exact (conj (span_join _ _ _ _ _ Quiet Post) End)].
Qed.

(* The cutoff bounds the times of interrupted calls, not the duration
   of any individual call or the number of interleaving worker steps. *)
Theorem fair_reap_returns points program call run n eb eo b jm k te status children old R :
  let pid := root_pid call in let ep := Vptr eb eo in let dst := Vptr status Ptrofs.zero in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  eb <> b -> status <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> private_to b R ->
  is_call_cont k -> Forall (fun child => Z.pos child <= Int.max_signed) children ->
  PTree.get _expected te = Some (Vint Int.mone) -> PTree.get _status te = Some dst ->
  (parent_wait_frame eb eo status old R * TT)%logic (m_phi jm) -> ledger pid children (at_state run n) ->
  at_control pid None ep b (m_dry jm) (at_waitpid_with_temps k te Int.mone dst) (at_state run n) ->
  exists j child t after, (n <= j < t)%nat /\ root_gap run pid status n t /\ action_at run j = Some (KernelEvent (ProcessAction pid (Reaped child Int.zero))) /\
    In child children /\ ledger pid (remove Pos.eq_dec child children) (at_state run t) /\
    at_control pid None ep b (m_dry after) (Returnstate (pid_result child) k) (at_state run t) /\
    (parent_wait_frame eb eo status (Vint Int.zero) R * TT)%logic (m_phi after).
Proof.
  intros pid ep dst Linked Exec [Fair [_ [limit Finite]]] Healthy Private Status Align Outside Caller Fits.
  pose (fuel := limit). assert (Bound : (limit <= n + fuel)%nat) by (unfold fuel; lia). clearbody fuel.
  revert n jm te Bound. induction fuel as [fuel IH] using lt_wf_ind. intros n jm te Bound Wanted Cell Frame Inv Start.
    destruct (fair_wait_owned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Private Status Align Outside
      Frame Fits Inv Start) as (j & op & reply & after & Later & Before & Action & Result & Owned & Ledger & At);
    assert (Good : MainWait.wait_reply Int.mone reply MainWait.eintr) by
      (destruct Result as [(_ & -> & _)|(child & Member & _ & ->)]; [now left|];
       split; [now apply Forall_forall with (x := child) in Fits|split; [now left|exact I]]);
    assert (Guard : refresh_guard b (m_dry after) (reply_guard ep reply MainWait.eintr)) by
      (intros bytes m Import Empty; subst reply; destruct Result as [(_ & _ & Load)|(child & _ & _ & Bad)]; [|discriminate];
       change (Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (int_arg 4));
       rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb (Ptrofs.unsigned eo) (or_introl Private)); exact Load);
    destruct (route_reap_control program ep k te Int.mone dst reply MainWait.eintr Linked Caller I Wanted Cell Good)
      as (next & Path & Route);
    destruct (fair_errno_control_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy (ledger_local_frame _ _ _ _) Ledger Guard Path At)
      as (t & Time & After & New & Returned);
    pose proof (root_gap_join _ _ _ _ _ _ Before (root_gap_private _ _ _ _ _ After)) as Quiet;
    destruct Result as [(-> & -> & Load)|(child & Member & -> & ->)].
  - assert (Early : (j < limit)%nat) by (destruct (le_lt_dec limit j); [exfalso; exact (Finite j _ l Action eq_refl)|assumption]).
    change (exists te', PTree.get _expected te' = Some (Vint Int.mone) /\ PTree.get _status te' = Some dst /\
      next = at_waitpid_with_temps k te' Int.mone dst) in Route.
    destruct Route as (te' & Target & Dest & ->).
    destruct (IH (limit - t)%nat ltac:(lia) t after te' ltac:(lia) Target Dest Owned New Returned)
      as (u & child & v & final & Range & Rest & Post).
    exists u, child, v, final. split; [lia|exact (conj (root_gap_join _ _ _ _ _ _ Quiet Rest) Post)].
  - unfold reply_route in Route. cbn [reap_retry] in Route. subst next.
    exists j, child, t, after. split; [exact (conj Later Time)|]. exact (conj Quiet (conj Action (conj Member (conj New (conj Returned Owned))))).
Qed.
