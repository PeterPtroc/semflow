From Coq Require Import List ZArith.
From VST.veric Require Import juicy_mem.
From compcert Require Import AST Clight Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProductionDiagnosticFrame ProductionStreamPrefix ProductionReportImage ProductionMainLiterals
  ProcessDiagnostics MainClight ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionMainChildren ProductionFailureMap ProductionFailureInput ProductionRejection.
From SemFlow Require ProductionMainMap ProductionPublicText ProductionRuntimeInvariant ProductionDiagnostics
  ProductionComposition ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma actual_mapped_operands points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> mapped_entry points program call conf records run ->
  mapped_operands points program call conf records run.
Proof.
  intros Link Exec (ep & le & regs & ready & info & n & path & ofs & fd & finish & after & b & local & Context &
    Distinct & Pos & Here & Image & Memory & Perm & In & Out & Lib & Sig & Handle & Event & Move & Project).
  destruct (ProductionOutputMemory.signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context)
    as ((Trace & _ & cell & stream & Symbol & CellAway & Load & Channel) & _).
  destruct (output_stream_valid _ _ _ _ _ _ _ _ Exec Here) as (ptr & Current & Live).
  change (Mem.valid_pointer after ptr 0 = true) in Live.
  rewrite (run_channel _ _ _ _ _ Exec) in Current. rewrite Current in Channel.
  injection Channel as Owner Eq. subst ptr.
  destruct (main_literal _ _ _ ___stringlit_13 worker_format Link Trace
    ltac:(unfold main_texts; do 9 right; now left)) as (Format & (Nul & Fits & Text) & Valid & Diff).
  destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & Config & Info & Action &
    Stack & Disjoint & Cleanup & Signal & Access & Frame & Result & Input & _ & Closed & _ & Ids & Heap & Prefix &
    Owned & Inputs & _ & ErrOld & _ & log &
    ((_ & other & Std & _ & _ & (i & initial & First & block & Addr & OriginalStream & Away) & Symbols) & _)).
  pose proof (run_channel _ _ _ _ i Exec) as Previous. rewrite Current in Previous.
  unfold current_channel at 1 in Previous. rewrite First in Previous.
  change (Some (stderr_owner initial, stderr_pointer initial) = Some (root_pid call,Vptr stream Ptrofs.zero)) in Previous.
  rewrite Addr in Previous. injection Previous as _ Same. subst block.
  set (fmt := text_block program ___stringlit_13) in *.
  assert (Snapshot : forall x, ProductionFileOpen.outside_errno ep x ->
    Mem.unchanged_on (fun a _ => a = x) ready after).
  { intros x Separate. eapply Mem.unchanged_on_implies; [exact Memory|].
    intros z pos -> _ o Eq. contradiction (Separate o). }
  assert (Apart : ProductionFileOpen.outside_errno ep fmt).
  { intros pos Eq. exact (Diff fmt pos Eq eq_refl). }
  assert (Cell : Mem.valid_block ready cell).
  { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies;
      [eapply Mem.load_valid_access; exact Load|constructor]. }
  assert (Reports : mapping_report program call run ep le after).
  { intros rb base Run Fresh Failed.
    destruct (Stack _run MainClose.t_run eq_refl) as (r & At & New & _).
    rewrite Run in At. injection At as <-.
    assert (Fields : forall a, a = cell \/ a = stream \/ a = fmt ->
      Mem.valid_block after a /\ ProductionFileOpen.outside_errno ep a /\ Mem.valid_block before a).
    { intros a [-> | [-> | ->]].
      - exact (conj (Mem.valid_block_unchanged_on _ _ _ _ (Snapshot _ CellAway) Cell)
          (conj CellAway (Symbols _ _ Symbol))).
      - apply Mem.valid_pointer_nonempty_perm in Live. split; [eapply Mem.perm_valid_block; exact Live|now split].
      - exact (conj (Mem.valid_block_unchanged_on _ _ _ _ (Snapshot _ Apart) Valid)
          (conj Apart (Symbols _ _ Format))). }
    assert (Outside : forall a, a = cell \/ a = stream \/ a = fmt -> a <> base).
    { intros a Which ->. exact (Fresh (proj1 (Fields _ Which))). }
    exists cell,stream,fmt,after. split.
    - refine (conj Symbol (conj Format (conj Current (conj (Outside _ (or_intror (or_introl eq_refl)))
        (conj (Outside _ (or_introl eq_refl)) (conj (Outside _ (or_intror (or_intror eq_refl))) _)))))).
      split; [eapply Mem.load_unchanged_on; [exact (Snapshot _ CellAway)|intros;reflexivity|exact Load]|].
      refine (conj Live (conj Nul (conj Fits _))).
      eapply Mem.loadbytes_unchanged_on; [exact (Snapshot _ Apart)|intros;reflexivity|exact Text].
    - intros a Which. destruct (Fields _ Which) as (V & E & Earlier).
      refine (conj V (conj E (conj _ (Mem.unchanged_on_refl _ _)))).
      intros [Eq|[Eq|[]]]; subst a; contradiction. }
  assert (NoIPC : ProductionComposition.no_ipc_acquisition call (at_state run finish)).
  { intros r Listed Kind. apply (root_input_ledger _ _ _ _ Here r); [|exact Kind].
    apply in_app_or in Listed as [Old|LiveIPC]; [exact Old|].
    eapply ProductionRuntimeInvariant.linux_reachable_registers_live_ipc;
      [exact (execution_reaches_states _ _ _ _ Exec finish)|exact LiveIPC|exact Kind]. }
  pose proof (proj2 (proj2 (no_ipc_state_shape _ _ NoIPC))) as NoSet.
  set (ts := main_output_regs (PTree.set _t'29 (Vptr path ofs) regs) fd) in *.
  assert (Status : PTree.get _result ts = Some (Vint Int.one)).
  { unfold ts, main_output_regs. repeat rewrite PTree.gso by discriminate. exact Result. }
  assert (Kept : Mem.unchanged_on (ProductionMainMap.startup_untouched action ep) (m_dry parsed) after).
  { eapply Mem.unchanged_on_trans with (m2 := ready).
    - eapply Mem.unchanged_on_implies; [exact Frame|]. intros x pos [Safe _] _. exact Safe.
    - eapply Mem.unchanged_on_implies; [exact Memory|]. intros x pos [_ Safe] _. exact Safe. }
  rewrite Access in Perm.
  exists finish, ep, le, te, ts, fd, cfg, action, before, original, parsed, after, errno, actors, tasks, b, local.
  cbn zeta. rewrite In, Lib, Sig.
  refine (conj Here (conj Config (conj Action (conj Stack (conj Disjoint (conj Cleanup (conj ErrOld (conj (PTree.gss _ _ _)
    (conj Status (conj Distinct (conj Signal (conj Input (conj Out (conj Closed (conj NoSet (conj Handle (conj Ids
      (conj Heap (conj Prefix (conj Kept (conj Perm (conj _ (conj Reports (conj Owned (conj Event (conj Move Project)))))))))))))))))))))))))).
  exact (ProductionPublicText.public_inputs_frame _ _ _ _ _ _ Inputs Image).
Qed.

Theorem failures_at_semget points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    semget_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Next. apply failures_after_mmap. intros program call conf records run Link Exec Allowed Failed Valid At.
  exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid (mapped_operands_reach_semget _ _ _ _ _ _ Link Exec
    (proj1 Allowed) Valid (actual_mapped_operands _ _ _ _ _ _ Link Exec At))).
Qed.

Theorem failures_after_ipc_choice points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    ProductionComposition.valid_invocation call conf records ->
    initialization_failure points program call conf records run -> failure_result program (linux points) call run) ->
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    children_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intros Denied Next. apply failures_at_semget. intros program call conf records run Link Exec Allowed Failed Valid At.
  destruct (semget_entry_outcome _ _ _ _ _ _ Link Exec (proj1 Allowed) Valid At) as [Bad|Started].
  - exact (Denied _ _ _ _ _ Link Exec Allowed Valid Bad).
  - exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid Started).
Qed.
