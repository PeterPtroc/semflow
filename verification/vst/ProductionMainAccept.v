From Coq Require Import List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigHeapCalls ConfigLineInput ConfigNumber ConfigOwned ConfigReadPrefix
  ConfigReadState ConfigWords Input InputPrefix MainClight MainInput ProcessInputClose ProductionComposition
  ProductionConfigStorage ProductionDiagnostics ProductionMainRead ProductionOutputGuard ProductionReaderBindings ProductionReaderClose
  ProductionReaderEnd ProductionReaderStart ProgramLink.
Import ListNotations.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Lemma valid_reader_result_is_exact run initial status phase conf records :
  Input.valid_input (ConfigLineInput.unread initial) conf records ->
  ProductionComposition.fault_free run -> ProductionReaderEnd.reader_finished_ok run initial status phase ->
  status = Int.zero /\ exists actors tasks,
    phase = ConfigReadPrefix.AfterHeader conf records actors tasks /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (ConfigLineInput.unread initial)) phase.
Proof.
  intros Valid Healthy [(Zero & parsed & history & actors & tasks & Shape & Parsed & Prefix) | (_ & Rejected & _)].
  - destruct Valid as [_ Grammar]. destruct Parsed as [_ ParsedGrammar].
    pose proof (InputPrefix.configured_prefix_split (Input.lex [] (ConfigLineInput.unread initial)) parsed history [] conf records)
      as Split. rewrite app_nil_r in Split.
    destruct (Split ParsedGrammar Grammar) as (-> & rest & Records & Tail). inversion Tail; subst rest.
    rewrite app_nil_r in Records. subst records. split; [exact Zero|]. now exists actors, tasks.
  - destruct Rejected as [BadGrammar | Fault].
    + exact (False_rect _ (BadGrammar conf records Valid)).
    + exact (False_rect _ (Healthy Fault)).
Qed.

Definition main_after_read_success le te m :=
  State ProductionMainRead.main_code ProductionMainRead.after_read (Kseq ProductionMainRead.main_tail Kstop)
    le (PTree.set MainClight._t'1 (Vint Int.zero) te) m.

Lemma main_good_read_enters_startup program le te m :
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint Int.zero) (ProductionMainRead.main_read_cont le te) m) (main_after_read_success le te m).
Proof.
  unfold main_after_read_success, ProductionMainRead.main_read_cont, ProductionMainRead.read_guard.
  eapply next; [apply ClightLocal.step_returnstate|].
  eapply next; [apply ClightLocal.step_skip_seq|].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [|reflexivity].
    eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone).
    + apply eval_Etempvar, PTree.gss.
    + eapply eval_Eunop; [constructor|reflexivity].
    + reflexivity.
  - eapply next; [apply ClightLocal.step_skip_seq|apply done].
Qed.

Definition startup_entry program call conf records run :=
  exists (n : nat) (ep : val) (le : env) (te : temp_env) (cfg info : block)
    (before original : Memory.mem) (after : juicy_mem) (file : OpenInput) (log : ProcessDiagnostics.DiagnosticStream)
    (errno : int) (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (wb label fmt close_label : block),
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let ids := ConfigReadState.phase_ids phase in
    let gv := ProductionReaderBindings.parser_globals program in
    let keep := ((ProductionTraceStorage.trace_storage ep * ProductionConfigStorage.initial_config_padding cfg) *
      (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))%logic in
    PTree.get MainClight._config le = Some (cfg, MainInput.t_config) /\
    PTree.get MainClight._input_info le = Some (info, MainInput.t_stat) /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original /\
    ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.main_cleanup_initialized le te original /\
    single_root call ep (main_after_read_success le te (m_dry after)) (at_state run n) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    input_stream (libc (at_state run n)) = None /\ output_handle (at_state run n) = None /\
    allocations (libc (at_state run n)) = ids /\ ConfigHeapCalls.heap_matches ids after /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    (ProcessInputClose.closed_input_at 0 (stream_state file) * (ConfigOwned.heap_ids ids *
      (ConfigNumber.errno_at ep errno * (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) *
        ProductionReaderClose.caller_after_close_resources (Vptr cfg Ptrofs.zero) gv phase None log 1 wb label fmt keep))))%logic (m_phi after) /\
    ProductionPublicText.public_inputs program cfg tasks ep (m_dry after) /\
    ProductionOutputGuard.stat_loads (m_dry after) info (input_attributes call) /\
    (exists table offset path ofs, ProductionMainRead.output_argument_at call te table offset path ofs (m_dry after) /\
      Mem.valid_block before table /\ Mem.valid_block before path /\ (forall pos, ep <> Vptr path pos)) /\
    (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) /\ ProductionReadOpen.input_open_observed call run /\
    ProductionReaderStart.parser_channel program run before ep log.

Theorem fair_valid_input_enters_startup points program call conf records run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  startup_entry program call conf records run.
Proof.
  cbn zeta. intros Exec [Fair _] Valid Healthy.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & memory & main & fn & argv & ep & cell & Link & _)]; exact Link. }
  destruct (ProductionReaderStart.fair_execution_returns_from_initialized_parser _ _ _ _ Exec Fair) as
    [(failed & report & at_main & ep & m & after & le & te & cfg & info & path & tmps & _ & Failed & _) |
     (j & ep & le & te & cfg & info & result & close & phase & reply & file & log & errno & after &
      wb & label & fmt & close_label & before & original & Config & Info & Stack & Disjoint & Cleanup &
      Root & Input & Output & Closed & NoHandle & Allocations & Classified & Parsed & Heap & Owned & _ & Opened & CallerMemory)]; cbn zeta in *.
  - exfalso. apply Healthy. exists failed, (ExternalEvent (root_pid call) ExternalFailed). exact (conj Failed I).
  - destruct (valid_reader_result_is_exact run (ConfigLineInput.input_stream (input_image call) false false)
      _ phase conf records Valid Healthy Classified) as (Zero & actors & tasks & Shape & Prefix).
    subst phase. specialize (Parsed Zero). subst reply. rewrite Zero in Root.
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fair
      (main_good_read_enters_startup program le te (m_dry after)) j Root) as (n & _ & AtStartup & Frame).
    destruct Frame as (In & Out & Libc & _ & Handle & _).
    exists n, ep, le, te, cfg, info, before, original, after, file, log, errno, actors, tasks, wb, label, fmt, close_label.
    cbn zeta. rewrite In, Out, Libc, Handle.
    refine (conj Config (conj Info (conj Stack (conj Disjoint (conj Cleanup (conj AtStartup _)))))).
    refine (conj Input (conj Output (conj Closed (conj NoHandle (conj Allocations (conj Heap _)))))).
    destruct (CallerMemory Zero) as (Image & Stats & Argument & Err & Channel).
    exact (conj Prefix (conj Owned (conj Image (conj Stats (conj Argument (conj Err (conj Opened Channel))))))).
Qed.
