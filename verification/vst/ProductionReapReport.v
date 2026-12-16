From SemFlow Require Import ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainReapReport MainReapSearch MainReapTable ProcessCore
  ProcessSleep ProductionControl ProductionExecution ProductionLedger ProductionParent ProductionReap
  ProductionReapSearch ProductionSpawn ProductionStartupFrame ProductionWaitFrame WaitStatus.
From SemFlow Require MainChildEntry MainReapStart MainWait ProductionComposition ProductionDiagnostics
  ProgramLink ScalarStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation success := (ExitedWith Int.zero).

Definition collect_frame eb eo children status cfg slots old R :=
  parent_wait_frame eb eo status old (spawn_frame children (pid_cells slots) cfg (Zlength slots) R).

Lemma status_guard jm b status raw F :
  status <> b -> (data_at Tsh tint (Vint raw) (Vptr status Ptrofs.zero) * F)%logic (m_phi jm) ->
  refresh_guard b (m_dry jm) (status_loaded status raw).
Proof.
  intros Private Frame bytes m Import. unfold status_loaded.
  rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 status 0 (or_introl Private)).
  exact (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr status Ptrofs.zero)
    (Vint raw) F (Vint raw) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Frame).
Qed.

Definition report_control k children producers status temps rb cfg i child :=
  reap_trace_control (MainReapSearch.after_wait_cont k) (MainChildEntry.child_env children producers status)
    temps rb cfg i child Int.zero success.

Definition reported_pid call run eb eo b k children producers status rb cfg te remaining slots child n R :=
  let pid := root_pid call in
  exists j t i temps after, let next := upd_Znth i slots None in
    (n <= j < t)%nat /\ local_actions run pid n t /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    0 <= i < Zlength slots /\ Znth i slots = Some child /\
    outstanding next = remove Pos.eq_dec child (outstanding slots) /\ ledger pid (outstanding next) (at_state run t) /\
    PTree.get _run temps = Some (Vptr rb Ptrofs.zero) /\ PTree.get _config temps = Some (Vptr cfg Ptrofs.zero) /\
    PTree.get _index temps = Some (counter i) /\ PTree.get _pid__1 temps = Some (pid_result child) /\
    PTree.get _remaining temps = Some (counter remaining) /\ preserved_temps reap_lookup_changes te temps /\
    (collect_frame eb eo children status cfg next (Vint Int.zero) R * TT)%logic (m_phi after) /\
    at_control pid None (Vptr eb eo) b (m_dry after) (report_control k children producers status temps rb cfg i child)
      (at_state run t).

Theorem fair_parent_reports_pid points program call run n eb eo b k children producers status rb cfg te remaining slots child jm R :
  let pid := root_pid call in let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  children <> b -> cfg <> b -> eb <> b -> status <> b -> private_to b R ->
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  Zlength slots <= 32 -> NoDup (outstanding slots) -> Forall (fun x => Z.pos x <= Int.max_signed) (outstanding slots) ->
  In child (outstanding slots) -> (collect_frame eb eo children status cfg slots (Vint Int.zero) R * TT)%logic (m_phi jm) ->
  ledger pid (remove Pos.eq_dec child (outstanding slots)) (at_state run n) ->
  at_control pid None (Vptr eb eo) b (m_dry jm) (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining))
    (at_state run n) ->
  reported_pid call run eb eo b k children producers status rb cfg te remaining slots child n R.
Proof.
  intros pid ve Linked Exec Fair Healthy Table Cfg Err Status Private Run Config Count Unique Fits Member Frame Inv Start.
  set (W := parent_wait_frame eb eo status (Vint Int.zero) R).
  assert (Own : (spawn_frame children (pid_cells slots) cfg (Zlength slots) W * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold collect_frame, W, parent_wait_frame, spawn_frame, table_frame. cancel. }
  destruct (fair_parent_clears_pid points program call run n (Vptr eb eo) b k children producers status cfg te remaining
    slots child jm W Linked Exec Fair Healthy Table Cfg (wait_frame_private _ _ _ _ _ _ Err Status Private) Config Count
    Unique Fits Member Own Inv Start) as
    (j & i & temps & after & Later & Prefix & Action & Range & Entry & Removed & Ledger & Index & Pid & Remaining & Kept & Post & Clear).
  assert (Run' : PTree.get _run temps = Some (Vptr rb Ptrofs.zero)) by (rewrite Kept; [exact Run|cbn; intuition discriminate]).
  assert (Config' : PTree.get _config temps = Some (Vptr cfg Ptrofs.zero)) by (rewrite Kept; [exact Config|cbn; intuition discriminate]).
  set (next := upd_Znth i slots None) in *.
  set (F := spawn_frame children (pid_cells next) cfg (Zlength slots) R).
  assert (Cell : (data_at Tsh tint (Vint Int.zero) (Vptr status Ptrofs.zero) *
    (errno_bytes eb eo * (F * TT)))%logic (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact Post]. unfold F, W, parent_wait_frame, spawn_frame, table_frame. cancel. }
  pose proof (reap_trace_path program (MainReapSearch.after_wait_cont k) children producers status temps rb cfg i child
    success Linked ltac:(lia) I Run' Config' Index Pid) as Path.
  destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _) Ledger
    (status_guard _ _ _ _ _ Status Cell) Path Clear) as (t & Time & Suffix & Final & Trace).
  exists j, t, i, temps, after. cbn zeta. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Prefix Suffix)|].
  refine (conj Action (conj Range (conj Entry (conj Removed (conj Final (conj Run' (conj Config'
    (conj Index (conj Pid (conj Remaining (conj Kept (conj _ Trace)))))))))))).
  unfold collect_frame. rewrite upd_Znth_Zlength by lia.
  eapply WritevMemory.use_derives; [|exact Cell]. unfold F, parent_wait_frame, next. cancel.
Qed.

Theorem fair_parent_collects_and_reports points program call run n eb eo b k children producers status rb cfg te remaining slots jm old R :
  let pid := root_pid call in let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  children <> b -> cfg <> b -> eb <> b -> status <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> private_to b R ->
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  Zlength slots <= 32 -> NoDup (outstanding slots) -> Forall (fun x => Z.pos x <= Int.max_signed) (outstanding slots) ->
  (collect_frame eb eo children status cfg slots old R * TT)%logic (m_phi jm) ->
  ledger pid (outstanding slots) (at_state run n) ->
  at_control pid None (Vptr eb eo) b (m_dry jm) (MainReapStart.at_first_waitpid k ve te remaining status) (at_state run n) ->
  exists j child t, (n <= j < t)%nat /\ root_gap run pid status n t /\ action_at run j = Some (KernelEvent (ProcessAction pid (Reaped child Int.zero))) /\
    In child (outstanding slots) /\ reported_pid call run eb eo b k children producers status rb cfg te remaining slots child t R.
Proof.
  intros pid ve Linked Exec Allowed Healthy Table Cfg Err Status Align Private Run Config Count Unique Fits Own Inv Start.
  destruct (fair_parent_collect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Allowed Healthy Err Status Align
    (spawn_frame_outside _ _ _ _ _ _ Table Cfg Private) Fits Own Inv Start)
    as (j & child & t & after & Times & Quiet & Reap & Member & New & At & Cells).
  exists j, child, t. split; [exact Times|]. refine (conj Quiet (conj Reap (conj Member _))).
  exact (fair_parent_reports_pid points program call run t eb eo b k children producers status rb cfg te remaining slots
    child after R Linked Exec (proj1 Allowed) Healthy Table Cfg Err Status Private Run Config Count Unique Fits Member Cells New At).
Qed.
