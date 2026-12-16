From Coq Require Import Bool Lia List Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Coqlib Integers Maps.
From SemFlow Require Import ProductionConfigImage ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigHeapCalls ConfigLineInput ConfigOwned ConfigReadEntryStep ConfigReadLoop ConfigReadStack
  HeapOracle MainReadParser ProcessDiagnostics ProcessInput ProcessInputClose ProcessInputSafety ProductionDiagnostics ProductionInput
  ConfigLibc ConfigNumber ConfigReadStatusStep ConfigWords DiagnosticHeap MainReadClose ScalarStore StdioToken WritevMemory
  ProductionFileOpen ProductionKill ProductionLibc ProductionMainRead ProductionOutputFile ProductionReadRequests
  ProductionReadStat ProductionSignalSetup ProductionUnmap ProgramLink.

Import ListNotations.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.


(* Stable reader-facing resources across a local C segment or a reply
   with a known allocation ledger. *)
Definition reader_open_frame (s : ProductionState) opened log ids :=
  output_handle s = None /\ input_stream (libc s) = Some opened /\
  diagnostics (libc s) = Some log /\ allocations (libc s) = ids.

Definition reader_loop_head (f cfg : val) caller_te caller_k lb fb cb xb jm :=
  State MainReadParser.linked_reader (fst ConfigReadEntryStep.reader_loop_site)
    (Kseq (snd ConfigReadEntryStep.reader_loop_site) (MainReadParser.parser_cont caller_te caller_k))
    (ConfigReadStack.reader_stack_env lb fb cb xb)
    (ConfigReadEntryStep.reader_initialized_temps (ConfigReadEntryStep.parser_parameter_temps f cfg))
    (m_dry jm).

(* Transport the existing VST stack contract along the actual scheduler.
   The caller retains its owned frame throughout entry and initialization. *)
Theorem fair_parser_call_enters_loop program ext call run ep f cfg caller_te caller_k jm ids (R : mpred) n :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep (MainReadParser.parser_callstate f cfg caller_te caller_k (m_dry jm)) (at_state run n) ->
  ConfigHeapCalls.heap_matches ids jm -> R (m_phi jm) ->
  exists j lb fb cb xb after,
    (n <= j)%nat /\ single_root call ep (reader_loop_head f cfg caller_te caller_k lb fb cb xb after) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    (forall x, In x [lb; fb; cb; xb] -> ~ Mem.valid_block (m_dry jm) x /\ Mem.valid_block (m_dry after) x) /\
    image_frame (m_dry jm) (m_dry after) /\ ConfigHeapCalls.heap_matches ids after /\ (ConfigReadEntryStep.reader_started lb fb cb xb * R)%logic (m_phi after).
Proof.
  intros Linked Exec Fairly AtCall Heap Frame.
  destruct (ConfigReadEntryStep.reader_stack_enters (globalenv program) jm f cfg ids R Heap Frame)
    as (lb & fb & cb & xb & allocated & Enter & Fresh & Stack & AllocHeap & AllocFrame).
  destruct (ConfigReadEntryStep.reader_initializes_to_loop (globalenv program) lb fb cb xb
    (ConfigReadEntryStep.parser_parameter_temps f cfg) (MainReadParser.parser_cont caller_te caller_k)
    allocated ids R AllocHeap AllocFrame) as (after & Init & Stores & Kept & Owned).
  assert (Steps : ClightStackInit.ordinary_steps (globalenv program)
    (MainReadParser.parser_callstate f cfg caller_te caller_k (m_dry jm))
    (reader_loop_head f cfg caller_te caller_k lb fb cb xb after)).
  { eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_internal_function; exact Enter | exact Init]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Steps _ AtCall)
    as (j & Later & AtLoop & Resources).
  exists j, lb, fb, cb, xb, after. refine (conj Later (conj AtLoop (conj Resources (conj _
    (conj (image_join _ _ _ Stack Stores) (conj Kept Owned)))))).
  intros x Member. destruct (Fresh x Member) as (New & Live). split; [exact New|].
  assert (Closed : ProductionClosedImages.closed_block (fun _ => true) (m_dry allocated) x) by (split; [exact Live|now intros]).
  exact (proj1 (Stores _ _ Closed)).
Qed.

(* The reader owns no allocations before its first libc call. Installing
   the empty heap oracle changes no byte of the production memory. *)
Theorem dry_memory_has_empty_reader_oracle m level_number :
  exists jm, m_dry jm = m /\ level (m_phi jm) = level_number /\ ConfigHeapCalls.heap_matches nil jm.
Proof.
  set (base := proj1_sig (make_rmap (fun _ => NO Share.bot bot_unreadable)
    [HeapOracle.oracle_entry (ConfigOwned.heap_members nil)] level_number eq_refl eq_refl)).
  assert (Empty : forall address, base @ address = NO Share.bot bot_unreadable).
  { intro address. unfold base. rewrite resource_at_make_rmap. reflexivity. }
  assert (Ok : initial_rmap_ok m base).
  { intro address. split.
    - intro Outside. rewrite <- core_resource_at, Empty. apply core_NO.
    - now rewrite Empty. }
  exists (initial_mem m base Ok). split; [reflexivity|]. split.
  - change (level (inflate_initial_mem m base) = level_number).
    rewrite inflate_initial_mem_level. unfold base. apply level_make_rmap.
  - unfold ConfigHeapCalls.heap_matches. split; [|split; constructor].
    change (hd_error (ghost_of (inflate_initial_mem m base)) = Some (HeapOracle.oracle_entry (ConfigOwned.heap_members nil))).
    unfold inflate_initial_mem. rewrite ghost_of_make_rmap.
    unfold base. rewrite ghost_of_make_rmap. reflexivity.
Qed.

Theorem fair_fault_free_execution_enters_reader_loop points program call run level_number :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ~ failure_seen run ->
  exists start j ep le te b fd cfg reader_te lb fb cb xb before after,
    let f := Vptr b Ptrofs.zero in
    let k := ProductionMainRead.main_read_cont le te in
    (start <= j)%nat /\
    single_root call ep (MainReadParser.parser_callstate f (Vptr cfg Ptrofs.zero) reader_te k (m_dry before))
      (at_state run start) /\
    single_root call ep (reader_loop_head f (Vptr cfg Ptrofs.zero) reader_te k lb fb cb xb after) (at_state run j) /\
    level (m_phi before) = level_number /\ ConfigHeapCalls.heap_matches nil after /\
    (ConfigReadEntryStep.reader_started lb fb cb xb * TT)%logic (m_phi after) /\
    input_stream (libc (at_state run j)) = Some (open_input (root_pid call) f fd (input_attributes call)
            (ConfigLineInput.input_stream (input_image call) false false)) /\
    allocations (libc (at_state run j)) = nil /\
    disk_input (at_state run j) = input_image call /\ disk_output (at_state run j) = output_image call /\
    output_handle (at_state run j) = None.
Proof.
  intros Exec Fairly NoFault.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & mem & block & fn & argv & errno & cell & Link & _)]; exact Link. }
  destruct (ProductionReadStat.fair_fault_free_execution_reaches_parser _ _ _ _ Exec Fairly NoFault)
    as (start & ep & dry & le & te & cfg & info & b & fd & reader_te & AtCall & _ & _ & _ & _ & In & Out & Handle & NoHeap & Stream & _).
  destruct (dry_memory_has_empty_reader_oracle dry level_number) as (before & Dry & Level & Heap).
  rewrite <- Dry in AtCall.
  assert (Unrestricted : TT (m_phi before)) by exact I.
  destruct (fair_parser_call_enters_loop _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly AtCall Heap Unrestricted)
    as (j & lb & fb & cb & xb & after & Later & AtLoop & Resources & _ & _ & Consistent & Started).
  destruct Resources as (In' & Out' & Libc' & _ & Handle' & _).
  exists start, j, ep, le, te, b, fd, cfg, reader_te, lb, fb, cb, xb, before, after. cbn zeta.
  split; [exact Later|]. split; [exact AtCall|]. split; [exact AtLoop|].
  split; [exact Level|]. split; [exact Consistent|]. split; [exact Started|].
  rewrite Libc', In', Out', Handle'. exact (conj Stream (conj NoHeap (conj In (conj Out Handle)))).
Qed.

(* One entire iteration must reach a post-loop checkpoint or reestablish
   the loop invariant after consuming input. The dispatcher proof supplies
   this premise for the actual run, including progress within the iteration. *)
Theorem reader_iteration_progress_to_exit
    (ready : nat -> ConfigLineInput.InputStream -> Prop) (exited : nat -> Prop) :
  (forall n stream, ready n stream ->
    (exists j, (n <= j)%nat /\ exited j) \/
    (exists j bytes rest status, (n < j)%nat /\
      ConfigLineInput.getline_effect stream (Some bytes) rest status /\ ready j rest)) ->
  forall n stream, ready n stream -> exists j, (n <= j)%nat /\ exited j.
Proof.
  intro Iteration.
  assert (Drain : forall budget n stream, (length (ConfigLineInput.unread stream) <= budget)%nat ->
      ready n stream -> exists j, (n <= j)%nat /\ exited j).
  { induction budget as [| budget IH]; intros n stream Within Ready;
      destruct (Iteration _ _ Ready) as [Exit | (j & bytes & rest & status & Later & Read & Rest)].
    - exact Exit.
    - pose proof (ConfigReadLoop.positive_getline_decreases _ _ _ _ Read). lia.
    - exact Exit.
    - pose proof (ConfigReadLoop.positive_getline_decreases _ _ _ _ Read) as Decreased.
      destruct (IH j rest ltac:(lia) Rest) as (done_at & End & Done).
      exists done_at. split; [lia|exact Done]. }
  intros n stream Ready. eapply Drain; [apply Nat.le_refl | exact Ready].
Qed.

Local Lemma input_session_keeps_file ge before event after :
  ProcessInput.input_step ge before event after ->
  ProcessInput.input_owner after = ProcessInput.input_owner before /\
  ProcessInput.input_handle after = ProcessInput.input_handle before.
Proof. destruct 1; split; reflexivity. Qed.

(* The concrete projection and the reader-session rules describe the same
   successor, so consecutive external replies share one stream and heap. *)
Theorem reader_projection_recovers_session program s before event after :
  ProductionInput.reader_of s = Some before ->
  ProcessInputClose.reader_session_step (globalenv program) before event after ->
  ProductionInput.reader_of (ProductionInput.project_reader s after) = Some after.
Proof.
  intros Active Step. destruct Step as [before after event Step | w log pid p f state ids pending returned reply Step1 Step2 Step3 Step4 |].
  - unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
    destruct (input_stream (libc s)) as [opened|] eqn:Opened;
      destruct (diagnostics (libc s)) as [log|] eqn:Log; try discriminate Active.
    injection Active as <-.
    destruct (input_session_keeps_file _ _ _ _ Step) as (Owner & Handle).
    destruct after as [d owner file stream ids]. destruct d as [host log'].
    cbn [ProcessInput.input_owner ProcessInput.input_handle] in Owner, Handle. subst owner file.
    unfold ProductionInput.reader_of, ProductionInput.input_host_of, ProductionInput.project_reader.
    now rewrite Opened.
  - reflexivity.
  - destruct after. reflexivity.
Qed.

Theorem actual_reader_external_recovers_session program pid reply s s' :
  ProductionInput.reader_external program pid reply s s' ->
  exists before event after,
    ProductionInput.reader_of s = Some before /\
    ProcessInputClose.reader_session_step (globalenv program) before event after /\
    ProductionInput.reader_reply event = Some (pid, reply) /\
    ProductionInput.reader_of s' = Some after /\ s' = ProductionInput.project_reader s after.
Proof.
  destruct 1 as [s session event next pid reply At Step Class _].
  exists session, event, next. split; [exact At|]. split; [exact Step|]. split; [exact Class|].
  split; [exact (reader_projection_recovers_session _ _ _ _ _ At Step) | reflexivity].
Qed.

Local Lemma linux_reader_reply_projects points program s session event next pid reply :
  ProductionInput.reader_of s = Some session ->
  ProcessInputClose.reader_session_step (globalenv program) session event next ->
  ProductionInput.reader_reply event = Some (pid, reply) ->
  uses_shared_view s (Some pid) = true -> PTree.get pid (pending_sleeps (runtime s)) = None ->
  production_step program (ProductionDiagnostics.linux_integration points) s (ExternalEvent pid reply)
    (ProductionInput.project_reader s next).
Proof.
  intros Active Step Class Visible Idle.
  pose proof (ProductionInput.reader_projection_complete program
    (runtime_integration points (fun _ _ _ _ _ => False)) s session event next pid reply
    Active Step Class Visible Idle) as Scheduled.
  inversion Scheduled; subst.
  eapply ProductionExternal; try eassumption.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].
  do 7 right. left. exact (ProductionInput.ReaderExternal _ _ _ _ _ _ _ Active Step Class Visible).
Qed.

Local Lemma reader_stdio_kernel_unsupported (ge : genv) name sg args ret cc operands k m :
  ProductionReadRequests.reader_stdio_call (Callstate (Ctypes.External (EF_external name sg) args ret cc) operands k m) = true ->
  kernel_unsupported ge (Callstate (Ctypes.External (EF_external name sg) args ret cc) operands k m).
Proof.
  cbn [ProductionReadRequests.reader_stdio_call]. rewrite !orb_true_iff.
  intros [[[Name | Name] | Name] | Name]; apply String.eqb_eq in Name; subst name;
    unfold kernel_unsupported, syscall; split.
  all: try solve [intros pid p w action next w' Step; inversion Step; subst; contradiction].
  all: intros now req Sleep; inversion Sleep.
Qed.

Local Lemma reader_session_wait_frame call ep st before after :
  single_root call ep st before -> single_root call ep st after ->
  libc after = libc before -> semaphore_set (host_of after) = semaphore_set (host_of before) ->
  adjustments (host_of after) = adjustments (host_of before) ->
  ProductionInput.reader_of after = ProductionInput.reader_of before.
Proof.
  intros Root Root' Libc Sem Adjust.
  assert (Processes : processes (host_of after) = processes (host_of before))
    by now rewrite (root_processes _ _ _ _ Root), (root_processes _ _ _ _ Root').
  assert (View : mapping (host_of after) = mapping (host_of before))
    by now rewrite (root_no_mapping _ _ _ _ Root), (root_no_mapping _ _ _ _ Root').
  assert (Host : host_of after = host_of before).
  { destruct (host_of before), (host_of after). cbn in Processes, View, Sem, Adjust. now subst. }
  unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Libc, Host.
Qed.

(* The progress proof is shared by stdio and all active reader requests.
   The caller discharges which part of the production external union owns
   the selected reply, given the stable local session. *)
Local Lemma fair_reader_reply_with_classification points program call run ep ef args ret cc operands k m n session :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  kernel_unsupported (globalenv program) request ->
  (forall s s' reply, single_root call ep request s -> output_handle s = None ->
    ProductionInput.reader_of s = Some session ->
    external_call (ProductionDiagnostics.linux_integration points) program (root_pid call) reply s s' ->
    ProductionInput.reader_external program (root_pid call) reply s s') ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  ProductionInput.reader_of (at_state run n) = Some session ->
  (exists event next reply, ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply)) ->
  exists j event next reply,
    (n <= j)%nat /\ single_root call ep request (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    ProductionInput.reader_of (at_state run j) = Some session /\
    ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply) /\
    ProductionInput.reader_of (at_state run (S j)) = Some next /\
    at_state run (S j) = ProductionInput.project_reader (at_state run j) next.
Proof.
  intros Linked Exec Fairly request Unsupported Classify Root NoOutput Active (possible & next & code & Step & Class).
  set (init := at_state run n) in *.
  set (P := fun s => libc s = libc init /\ output_handle s = None /\
    semaphore_set (host_of s) = semaphore_set (host_of init) /\ adjustments (host_of s) = adjustments (host_of init)).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { unfold P, single_root_resources. intros s s' (Libc & Handle & Sem & Adj) (_ & _ & Libc' & _ & Handle' & _ & Sem' & Adj').
    repeat split; congruence. }
  assert (SameSession : forall s, single_root call ep request s -> P s -> ProductionInput.reader_of s = Some session).
  { intros s Here (Libc & _ & Sem & Adj). rewrite (reader_session_wait_frame _ _ _ _ _ Root Here Libc Sem Adj). exact Active. }
  assert (Enabled : forall s, single_root call ep request s -> P s ->
        pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here Phase. exists (ExternalEvent (root_pid call) code), (ProductionInput.project_reader s next).
    split; [reflexivity|]. eapply linux_reader_reply_projects; [apply SameSession; assumption | exact Step | exact Class | |].
    - unfold uses_shared_view. now rewrite (root_not_detached _ _ _ _ Here).
    - rewrite (root_no_timer _ _ _ _ Here). apply PTree.gempty. }
  assert (InPhase : P init) by (unfold P; auto).
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Fairly
     Unsupported Preserve Enabled Root InPhase)
    as (j & reply & Later & AtCall & Phase & Frame & Action & External).
  destruct Phase as (Libc & Handle & Sem & Adj).
  assert (CurrentSession := SameSession _ AtCall (conj Libc (conj Handle (conj Sem Adj)))).
  destruct (actual_reader_external_recovers_session _ _ _ _ _
      (Classify _ _ _ AtCall Handle CurrentSession External))
    as (before & event & after & Before & Actual & Tagged & After & Projected).
  rewrite (SameSession _ AtCall (conj Libc (conj Handle (conj Sem Adj)))) in Before. injection Before as <-.
  exists j, event, after, reply. split; [exact Later|]. split; [exact AtCall|].
  exact (conj Frame (conj Action (conj (SameSession _ AtCall (conj Libc (conj Handle (conj Sem Adj))))
    (conj Actual (conj Tagged (conj After Projected)))))).
Qed.

(* A locally enabled stdio call has a reply in every fair production
   execution. The conclusion recovers whichever reply was actually taken. *)
Theorem fair_reader_stdio_reply points program call run ep name sg args ret cc operands k m n session :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  let request := Callstate (Ctypes.External (EF_external name sg) args ret cc) operands k m in
  ProductionReadRequests.reader_stdio_call request = true ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  ProductionInput.reader_of (at_state run n) = Some session ->
  (exists event next reply, ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply)) ->
  exists j event next reply,
    (n <= j)%nat /\ single_root call ep request (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    ProductionInput.reader_of (at_state run j) = Some session /\
    ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply) /\
    ProductionInput.reader_of (at_state run (S j)) = Some next /\
    at_state run (S j) = ProductionInput.project_reader (at_state run j) next.
Proof.
  intros Linked Exec Fairly request Stdio Root NoOutput Active Available.
  eapply fair_reader_reply_with_classification; try eassumption.
  - now apply reader_stdio_kernel_unsupported.
  - intros s s' reply Here Handle _ External.
    eapply ProductionReadRequests.linux_external_at_reader_stdio;
      [|exact (root_no_mapping _ _ _ _ Here)|exact Handle|exact External].
    unfold current_process. intros p st Found Live.
    rewrite (root_processes _ _ _ _ Here), PTree.gss in Found. injection Found as <-.
    cbn [life] in Live. injection Live as <-. exact Stdio.
Qed.

Local Lemma reader_active_kernel_unsupported (ge : genv) ef args ret cc operands k m :
  ProductionReadRequests.reader_active_call (Callstate (Ctypes.External ef args ret cc) operands k m) = true ->
  kernel_unsupported ge (Callstate (Ctypes.External ef args ret cc) operands k m).
Proof.
  destruct ef; try discriminate.
  - unfold ProductionReadRequests.reader_active_call. intros [Stdio | Memory]%orb_true_iff.
    + now apply reader_stdio_kernel_unsupported.
    + cbn [ProductionReadRequests.reader_memory_call] in Memory. rewrite !orb_true_iff in Memory.
      destruct Memory as [[[[[Name | Name] | Name] | Name] | Name] | Name]; apply String.eqb_eq in Name; subst name;
        unfold kernel_unsupported; split.
      all: try solve [intros pid p w action next w' Step; inversion Step; subst; contradiction].
      all: intros now req Sleep; inversion Sleep.
  - intros _. split.
    + intros pid p w action next w' Step. inversion Step; subst; contradiction.
    + intros now req Sleep. inversion Sleep.
Qed.

Theorem fair_active_reader_reply points program call run ep ef args ret cc operands k m n source :
  let session := ProcessInputClose.ReadingInput source in
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  ProductionReadRequests.reader_active_call request = true ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  ProductionInput.reader_of (at_state run n) = Some session ->
  (exists event next reply, ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply)) ->
  exists j event next reply,
    (n <= j)%nat /\ single_root call ep request (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    ProductionInput.reader_of (at_state run j) = Some session /\
    ProcessInputClose.reader_session_step (globalenv program) session event next /\
    ProductionInput.reader_reply event = Some (root_pid call, reply) /\
    ProductionInput.reader_of (at_state run (S j)) = Some next /\
    at_state run (S j) = ProductionInput.project_reader (at_state run j) next.
Proof.
  cbn zeta. intros Linked Exec Fairly Supported Root NoOutput Active Available.
  eapply fair_reader_reply_with_classification; try eassumption.
  - now apply reader_active_kernel_unsupported.
  - intros s s' reply Here Handle Reading External.
    eapply ProductionReadRequests.linux_external_at_open_reader_call;
      [|exact (root_no_mapping _ _ _ _ Here)|exact Handle| |exact External].
    + unfold current_process. intros p st Found Live.
      rewrite (root_processes _ _ _ _ Here), PTree.gss in Found. injection Found as <-.
      cbn [life] in Live. injection Live as <-. exact Supported.
    + intro Gone. unfold ProductionInput.reader_of, ProductionInput.input_host_of in Reading.
      rewrite Gone in Reading. destruct (diagnostics (libc s)); discriminate Reading.
Qed.

Local Lemma getline_response_available jm p line cap f k slot buffer stream old other R :
  (ConfigLineInput.at_eof stream = true -> ConfigLineInput.unread stream = nil) ->
  ConfigGetline.buffer_extent buffer -> ConfigHeapCalls.heap_matches (ConfigGetlineBuffer.line_heap buffer other) jm ->
  ConfigGetlineCall.getline_frame p line cap f slot buffer stream old other R (m_phi jm) ->
  exists status next current returned,
    ConfigGetlineCall.libc_getline p line cap f buffer stream old
      (ConfigGetlineCall.getline_request line cap f k (m_dry jm)) None status buffer next current returned.
Proof.
  intros Coherent Extent Heap Frame.
  assert (Fits : ConfigGetlineBuffer.buffer_bytes_fit buffer nil).
  { destruct buffer; [reflexivity|]. cbn [ConfigGetlineBuffer.buffer_bytes_fit] in *.
    cbn [ConfigGetline.buffer_extent] in Extent. rewrite Zlength_nil. lia. }
  assert (CanReply : forall status next current, ConfigLineInput.getline_effect stream None next status ->
      ConfigGetline.getline_errno status old current ->
      exists returned, ConfigGetlineCall.libc_getline p line cap f buffer stream old
        (ConfigGetlineCall.getline_request line cap f k (m_dry jm)) None status buffer next current returned).
  { intros status next current Effect Errno.
    eapply ConfigGetlineCall.getline_call_enabled with (bytes := nil) (resized := m_dry jm);
      try eassumption; [apply ConfigGetlineBuffer.KeepLineBuffer | reflexivity]. }
  destruct stream as [remaining eof error]. destruct error.
  - destruct (CanReply ConfigLineInput.ErrorAlreadySet (ConfigLineInput.input_stream remaining eof true) old
      (ConfigLineInput.ReadOnErroredStream remaining eof) eq_refl) as (returned & Called).
    eexists _, _, _, returned. exact Called.
  - assert (Effect : ConfigLineInput.getline_effect (ConfigLineInput.input_stream remaining eof false) None
        (ConfigLineInput.input_stream remaining eof true) (ConfigLineInput.ReadFailed ConfigLineInput.BufferAllocation)).
    { apply (ConfigLineInput.ReadAllocationFailure nil remaining eof).
      - exact (fun H => H).
      - intro End. exact (conj eq_refl (Coherent End)). }
    destruct (CanReply _ _ (Int.repr 12) Effect eq_refl) as (returned & Called).
    eexists _, _, _, returned. exact Called.
Qed.

Local Lemma reply_labels_input_actor event pid reply :
  ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, reply) ->
  ProcessInputSafety.input_event_pid event = pid.
Proof.
  destruct event as [action | who read status | who indicator value | who kind].
  - destruct action; cbn; congruence.
  - destruct status; cbn; congruence.
  - cbn; congruence.
  - destruct kind as [| | | |from to|from [allocated|]|]; cbn; congruence.
Qed.

Definition getline_event session_owner reply status :=
  ProcessInputClose.ReaderInput (ProcessInput.InputLine session_owner reply status).

(* Consume the actual reply selected at any iteration, using the existing
   ProcessInputSafety characterization and preserving the VST frame. *)
Theorem fair_reader_getline_reply points program call run ep opened log k line cap jm slot buffer old other R n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let stream := stream_state opened in
  let ids := ConfigGetlineBuffer.line_heap buffer other in
  let request := ConfigGetlineCall.getline_request line cap f k (m_dry jm) in
  let p := process None ep (Running request) in
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log -> allocations (libc (at_state run n)) = ids ->
  (ConfigLineInput.at_eof stream = true -> ConfigLineInput.unread stream = nil) ->
  ConfigGetline.buffer_extent buffer -> ConfigHeapCalls.heap_matches ids jm ->
  ConfigGetlineCall.getline_frame p line cap f slot buffer stream old other R (m_phi jm) ->
  exists j payload status fitted rest current after code,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent pid code) /\
    ProductionInput.reader_reply (getline_event pid payload status) = Some (pid, code) /\
    single_root call ep (Returnstate (ConfigLineInput.getline_value payload) k (m_dry after)) (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = Some (open_input pid f (stream_descriptor opened) (stream_attributes opened) rest) /\
    allocations (libc (at_state run (S j))) = ConfigGetlineBuffer.line_heap fitted other /\
    ConfigGetlineCall.libc_getline p line cap f buffer stream old request payload status fitted rest current
      (Returnstate (ConfigLineInput.getline_value payload) k (m_dry after)) /\
    ConfigLineInput.getline_effect stream payload rest status /\ ConfigGetline.getline_errno status old current /\
    ConfigGetline.buffer_extent fitted /\ ConfigGetline.getline_buffer_fits payload fitted /\
    ConfigHeapCalls.heap_matches (ConfigGetlineBuffer.line_heap fitted other) after /\
    ConfigGetlineCall.getline_return_frame p line cap f slot fitted rest current other payload R (m_phi after) /\
    diagnostics (libc (at_state run (S j))) = Some log /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\ output_handle (at_state run (S j)) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly Root NoOutput Open Owner Log Alloc Coherent Extent Heap Frame.
  set (pid := root_pid call).
  set (f := stream_pointer opened) in *.
  set (stream := stream_state opened) in *.
  set (ids := ConfigGetlineBuffer.line_heap buffer other) in *.
  set (request := ConfigGetlineCall.getline_request line cap f k (m_dry jm)) in *.
  set (p := process None ep (Running request)) in *.
  set (start := at_state run n) in *.
  set (w := host_of start) in *.
  set (session := ProcessInputClose.ReadingInput (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log)
    pid f stream ids)).
  assert (At : PTree.get pid (processes w) = Some p).
  { unfold w, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Active : ProductionInput.reader_of start = Some session).
  { unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Open, Log, Owner, Alloc. }
  destruct (getline_response_available jm p line cap f k slot buffer stream old other R Coherent Extent Heap Frame)
    as (status & rest & current & returned & Called).
  set (next := ProcessInputClose.ReadingInput (ProcessInput.input_host
    (ProcessDiagnostics.diagnostic_host (update_life w pid p (Running returned)) log) pid f rest ids)).
  assert (Possible : ProcessInputClose.reader_session_step (globalenv program) session (getline_event pid None status) next).
  { unfold session, next, getline_event, ids. apply ProcessInputClose.SessionRead.
    eapply ProcessInput.InputLineStep; [exact (root_no_mapping _ _ _ _ Root) | exact At | reflexivity | exact Extent | exact Called]. }
  assert (Enabled : exists event next' reply, ProcessInputClose.reader_session_step (globalenv program) session event next' /\
      ProductionInput.reader_reply event = Some (root_pid call, reply)).
  { exists (getline_event pid None status), next. destruct status; eexists; exact (conj Possible eq_refl). }
  destruct (fair_reader_stdio_reply points program call run ep "getline"%string _ _ _ _ _ _ _ n session Linked Exec Fairly
     ltac:(reflexivity) Root NoOutput Active Enabled)
    as (j & event & after & reply & Later & AtCall & Res & Action & Here & Actual & Class & AfterSession & Projected).
  assert (Live : life p = Running request) by reflexivity.
  assert (Step : exists ev after', event = ProcessInputClose.ReaderInput ev /\ after = ProcessInputClose.ReadingInput after' /\
        ProcessInput.input_step (globalenv program) (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log)
          pid f stream ids) ev after').
  { unfold session in Actual. inversion Actual; subst.
    - do 2 eexists. split; [reflexivity|]. split; [reflexivity|eassumption].
    - lazymatch goal with Close : ProcessInputClose.libc_fclose ?pr _ ?pending _ _ |- _ =>
        assert (pr = p) as -> by congruence;
        assert (pending = request) as -> by congruence; inversion Close
      end. }
  destruct Step as (ev & after' & -> & -> & ReadStep).
  destruct (ProcessInputSafety.pending_getline_step_realizes_contract (globalenv program) w log pid p line cap f k
    jm slot buffer stream old other R ev after' (root_no_mapping _ _ _ _ Root) At eq_refl Extent Heap Frame
    (reply_labels_input_actor _ _ _ Class) ReadStep)
    as (payload & actual_status & fitted & rest' & actual_errno & after_mem & -> & -> & GetlineCall & Read & Errno & Space & Fits & Ledger & Owned).
  assert (Result : single_root call ep (Returnstate (ConfigLineInput.getline_value payload) k (m_dry after_mem)) (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = Some (open_input pid f (stream_descriptor opened) (stream_attributes opened) rest') /\
    allocations (libc (at_state run (S j))) = ConfigGetlineBuffer.line_heap fitted other).
  { destruct Res as (_ & _ & Libc & _).
    assert (OpenAt : input_stream (libc (at_state run j)) = Some opened) by (rewrite Libc; exact Open).
    rewrite Projected. split.
    - constructor.
      + exact (root_invocation _ _ _ _ AtCall).
      + change (PTree.set pid (process None ep (Running (Returnstate (ConfigLineInput.getline_value payload) k (m_dry after_mem))))
          (processes w) = PTree.set pid (process None ep (Running (Returnstate (ConfigLineInput.getline_value payload) k (m_dry after_mem))))
          (PTree.empty _)).
        unfold w. now rewrite (root_processes _ _ _ _ Root), PTree.set2.
      + exact (root_no_mapping _ _ _ _ Root).
      + exact (root_no_timer _ _ _ _ AtCall).
      + exact (root_no_output _ _ _ _ AtCall).
      + exact (root_not_detached _ _ _ _ AtCall).
      + apply input_phase_ledger_add_heap. exact (root_input_ledger _ _ _ _ AtCall).
    - split; [|reflexivity].
      change (option_map (fun file => open_input (stream_owner file) (stream_pointer file)
        (stream_descriptor file) (stream_attributes file) rest') (input_stream (libc (at_state run j))) = Some (open_input pid f (stream_descriptor opened) (stream_attributes opened) rest')).
      rewrite OpenAt. cbn [option_map]. now rewrite Owner. }
  destruct Result as (Continued & Stream & Allocations).
  exists j, payload, actual_status, fitted, rest', actual_errno, after_mem, reply.
  split; [exact Later|]. split; [exact Action|]. split; [exact Class|]. split; [exact Continued|].
  refine (conj Stream (conj Allocations (conj GetlineCall (conj Read (conj Errno
    (conj Space (conj Fits (conj Ledger (conj Owned _))))))))).
  destruct Res as (In & Out & _ & _ & Handle & _).
  rewrite Projected. cbn [ProductionInput.project_reader ProcessInput.replace_input_life ProcessInput.input_diagnostics
    ProcessDiagnostics.diagnostic_stderr diagnostics libc disk_input disk_output output_handle].
  exact (conj eq_refl (conj In (conj Out (eq_trans Handle NoOutput)))).
Qed.

Local Lemma input_step_cannot_reply_to_fclose ge w log pid p f k m stream ids event after code :
  PTree.get pid (processes w) = Some p -> life p = Running (ProcessInputClose.close_request f k m) ->
  ProcessInput.input_step ge (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log)
    pid f stream ids) event after -> ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, code) -> False.
Proof.
  intros At Call Step Class. inversion Step; subst.
  - match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion D; subst end.
    + discriminate Class.
    + injection Class as Owner _. rewrite Owner in *.
      match goal with Current : PTree.get _ (processes w) = Some ?proc,
          Live : life ?proc = Running ?pending |- _ =>
        constr_eq pending pending;
        assert (proc = p) as -> by congruence;
        assert (pending = ProcessInputClose.close_request f k m) as Bad by congruence;
        discriminate Bad
      end.
    + injection Class as Owner _. rewrite Owner in *.
      match goal with Current : PTree.get _ (processes w) = Some ?proc,
          Live : life ?proc = Running ?pending |- _ =>
        assert (proc = p) as -> by congruence;
        assert (pending = ProcessInputClose.close_request f k m) as Bad by congruence;
        destruct kind; discriminate Bad
      end.
  - match goal with Current : PTree.get _ (processes w) = Some ?proc,
        Live : life ?proc = Running (ConfigGetlineCall.getline_request _ _ _ _ _) |- _ =>
      assert (proc = p) as -> by congruence;
      match type of Live with life p = Running ?pending =>
        assert (pending = ProcessInputClose.close_request f k m) as Bad by congruence;
        discriminate Bad
      end
    end.
  - destruct indicator;
      match goal with Current : PTree.get _ (processes w) = Some ?proc, Live : life ?proc = Running (Callstate _ _ _ _) |- _ =>
        assert (proc = p) as -> by congruence;
        match type of Live with life p = Running ?pending =>
          assert (pending = ProcessInputClose.close_request f k m) as Bad by congruence;
          discriminate Bad
        end
      end.
  - lazymatch goal with Memory : ProcessInput.input_memory_call ?proc ?kind ?pending _ |- _ =>
      assert (proc = p) as -> by congruence;
      assert (pending = ProcessInputClose.close_request f k m) as -> by congruence;
      destruct kind; inversion Memory
    end.
Qed.

Theorem fair_reader_fclose_reply points program call run ep opened log k m n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let request := ProcessInputClose.close_request f k m in
  let p := process None ep (Running request) in
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log -> (exists b ofs, f = Vptr b ofs) ->
  exists j result m' code,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent pid code) /\
    ProductionInput.reader_reply (ProcessInputClose.ReaderFclose pid result) = Some (pid, code) /\
    ProcessInputClose.libc_fclose p f request result (Returnstate (Vint (ProcessInputClose.close_code result)) k m') /\
    single_root call ep (Returnstate (Vint (ProcessInputClose.close_code result)) k m') (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = None /\
    allocations (libc (at_state run (S j))) = allocations (libc (at_state run n)) /\
    diagnostics (libc (at_state run (S j))) = Some log /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\ output_handle (at_state run (S j)) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly Root NoOutput Open Owner Log Pointer.
  set (pid := root_pid call).
  set (f := stream_pointer opened) in *.
  set (request := ProcessInputClose.close_request f k m) in *.
  set (p := process None ep (Running request)) in *.
  set (start := at_state run n) in *.
  set (w := host_of start) in *.
  set (ids := allocations (libc start)) in *.
  set (session := ProcessInputClose.ReadingInput (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log)
      pid f (stream_state opened) ids)).
  assert (Found : PTree.get pid (processes w) = Some p).
  { unfold w, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Active : ProductionInput.reader_of start = Some session).
  { unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Open, Log, Owner. }
  assert (Live : life p = Running request) by reflexivity.
  assert (Available : exists event next code, ProcessInputClose.reader_session_step (globalenv program) session event next /\
      ProductionInput.reader_reply event = Some (pid, code)).
  { set (success := ProcessInputClose.CloseSucceeded None).
    set (returned := Returnstate (Vint (ProcessInputClose.close_code success)) k m).
    exists (ProcessInputClose.ReaderFclose pid success),
      (ProcessInputClose.ClosedInput (ProcessDiagnostics.diagnostic_host (update_life w pid p (Running returned)) log) ids), ExternalOK.
    split; [|reflexivity]. eapply ProcessInputClose.SessionClose;
      [exact (root_no_mapping _ _ _ _ Root)|exact Found|exact Live|].
    unfold request, returned. apply ProcessInputClose.RunFclose.
    - destruct Pointer as (b & ofs & ->). exact I.
    - exact I.
    - reflexivity. }
  destruct (fair_reader_stdio_reply points program call run ep "fclose"%string _ _ _ _ _ k m n session
     Linked Exec Fairly ltac:(reflexivity) Root NoOutput Active Available)
    as (j & event & next & code & Later & AtCall & Frame & Action & _ & Actual & Class & _ & Projected).
  unfold session in Actual. inversion Actual; subst; clear Actual.
  - exfalso. eapply input_step_cannot_reply_to_fclose; [exact Found|exact Live|eassumption|exact Class].
  - lazymatch goal with Closed : ProcessInputClose.libc_fclose ?caller _ ?pending _ _ |- _ =>
      assert (caller = p) as -> by congruence;
      assert (pending = request) as -> by congruence;
      inversion Closed; subst
    end.
    match goal with Closed : ProcessInputClose.libc_fclose _ _ _ ?result (Returnstate _ _ ?m') |- _ =>
      exists j, result, m', code;
      split; [exact Later|]; split; [exact Action|]; split; [exact Class|]; split; [exact Closed|]
    end.
    destruct Frame as (In & Out & _ & _ & Handle & _).
    rewrite Projected. split.
    + constructor.
      * exact (root_invocation _ _ _ _ AtCall).
      * cbn [ProductionInput.project_reader host_of runtime timed_process_host ProcessDiagnostics.diagnostic_processes
          update_life replace_processes processes errno_cell parent_pid].
        unfold w, pid. now rewrite (root_processes _ _ _ _ Root), PTree.set2.
      * exact (root_no_mapping _ _ _ _ Root).
      * exact (root_no_timer _ _ _ _ AtCall).
      * exact (root_no_output _ _ _ _ AtCall).
      * exact (root_not_detached _ _ _ _ AtCall).
      * apply input_phase_ledger_add_heap. exact (root_input_ledger _ _ _ _ AtCall).
    + cbn [ProductionInput.project_reader disk_input disk_output input_stream libc allocations diagnostics output_handle].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact In|]. split; [exact Out|]. exact (eq_trans Handle NoOutput).
Qed.

Lemma errno_owned_access jm ep old R :
  (ConfigNumber.errno_at ep old * R)%logic (m_phi jm) ->
  Mem.loadv Mint32 (m_dry jm) ep = Some (Vint old) /\
  exists b ofs, ep = Vptr b ofs /\ Mem.valid_access (m_dry jm) Mint32 b (Ptrofs.unsigned ofs) Writable.
Proof.
  intro Owned. unfold ConfigNumber.errno_at in Owned. split.
  - eapply WritevMemory.errno_mapsto_load; exact Owned.
  - destruct (WritevMemory.errno_mapsto_storev jm ep old old Ews R writable_Ews Owned) as (after & Store & _).
    destruct ep as [| | | | |b ofs]; try discriminate.
    exists b, ofs. split; [reflexivity|]. eapply Mem.store_valid_access_3; exact Store.
Qed.

(* This is the caller-side close after config_read returns. In both branches
   the selected production close consumes FILE. Failure then executes the
   generated close diagnostic and overrides the parser's return value. *)
Local Lemma fclose_image p f k m reply after :
  ProcessInputClose.libc_fclose p f (ProcessInputClose.close_request f k m) reply
    (Returnstate (Vint (ProcessInputClose.close_code reply)) k after) -> image_frame m after.
Proof.
  intro Call. inversion Call; subst.
  match goal with Change : ConfigReadReportIO.report_errno _ _ _ _ |- _ =>
    unfold ConfigReadReportIO.report_errno in Change;
    destruct (ProcessInputClose.close_errno_change reply) as [err|]; [|rewrite Change; now intros d b Before];
    unfold set_errno, Mem.storev in Change; destruct (errno_cell p); try discriminate Change;
    eapply image_scalar_store; [exact Change|constructor]
  end.
Qed.

Theorem fair_read_input_closes points program call run ep opened log te k result jm slot dslot old sh label R n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let stream := stream_state opened in
  let ids := allocations (libc (at_state run n)) in
  let request := ProcessInputClose.close_request f (MainReadClose.fclose_cont te k) (m_dry jm) in
  let p := process None ep (Running request) in
  let close_frame := fun current => (cstring sh (ConfigWords.bytes "close input"%string) (Vptr label Ptrofs.zero) *
    (StdioToken.stdio_at dslot (ProcessDiagnostics.stderr_pointer current) current * R))%logic in
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep request (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log -> (exists b ofs, f = Vptr b ofs) ->
  ProcessDiagnostics.stderr_owner log = pid -> (exists b ofs, ProcessDiagnostics.stderr_pointer log = Vptr b ofs) ->
  Genv.find_symbol (globalenv program) MainReadClose.read_close_label = Some label -> readable_share sh ->
  PTree.get MainClight._result te = Some (Vint result) ->
  ConfigHeapCalls.heap_matches ids jm -> ProcessInputClose.close_input_frame p slot f stream old ids (close_frame log) (m_phi jm) ->
  exists j reply code after finish log' final_errno,
    (n <= j < finish)%nat /\ action_at run j = Some (ExternalEvent pid code) /\
    ProductionInput.reader_reply (ProcessInputClose.ReaderFclose pid reply) = Some (pid, code) /\
    (forall changed, reply = ProcessInputClose.CloseSucceeded changed -> image_frame (m_dry jm) (m_dry after)) /\
    ConfigHeapCalls.heap_matches ids after /\
    ProcessInputClose.closed_input_frame p slot stream final_errno ids (close_frame log') (m_phi after) /\
    single_root call ep (Returnstate (Vint (match reply with
      | ProcessInputClose.CloseSucceeded _ => result | ProcessInputClose.CloseFailed _ => Int.mone
      end)) (call_cont k) (m_dry after)) (at_state run finish) /\
    input_stream (libc (at_state run finish)) = None /\ allocations (libc (at_state run finish)) = ids /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    disk_output (at_state run finish) = disk_output (at_state run n) /\ output_handle (at_state run finish) = None /\
    diagnostics (libc (at_state run finish)) = Some log' /\
    ProcessDiagnostics.stderr_pointer log' = ProcessDiagnostics.stderr_pointer log /\
    ProcessDiagnostics.stderr_owner log' = ProcessDiagnostics.stderr_owner log.
Proof.
  cbn zeta. intros Linked Exec Fairly Root NoOutput Open Owner Log Pointer LogOwner LogPtr Symbol Read Result Heap Own.
  set (f := stream_pointer opened) in *.
  set (ids := allocations (libc (at_state run n))) in *.
  set (cont := MainReadClose.fclose_cont te k) in *.
  set (pending := ProcessInputClose.close_request f cont (m_dry jm)).
  set (p := process None ep (Running pending)) in *.
  set (close_msg := cstring sh (ConfigWords.bytes "close input"%string) (Vptr label Ptrofs.zero)) in *.
  set (close_frame := fun current => (close_msg *
    (StdioToken.stdio_at dslot (ProcessDiagnostics.stderr_pointer current) current * R))%logic) in *.
  destruct (fair_reader_fclose_reply points program call run ep opened log cont (m_dry jm) n
    Linked Exec Fairly Root NoOutput Open Owner Log Pointer)
    as (j & reply & mem' & code & Later & Act & Class & Called & Returned & Closed & Alloc & Diag & In & Out & Handle).
  destruct (ProcessInputClose.fclose_realizes_contract p f slot (stream_state opened) old ids (close_frame log) jm cont reply _
    Heap Own Called) as (closed & ReturnedMem & Consistent & Resources).
  pose proof (f_equal state_mem ReturnedMem) as Dry.
  change (mem' = m_dry closed) in Dry. subst mem'.
  assert (Continue : exists finish after log' final_errno, (S j <= finish)%nat /\
    (forall changed, reply = ProcessInputClose.CloseSucceeded changed -> image_frame (m_dry jm) (m_dry after)) /\
    ConfigHeapCalls.heap_matches ids after /\
    ProcessInputClose.closed_input_frame p slot (stream_state opened) final_errno ids (close_frame log') (m_phi after) /\
    single_root call ep (Returnstate (Vint (match reply with
      | ProcessInputClose.CloseSucceeded _ => result | ProcessInputClose.CloseFailed _ => Int.mone
      end)) (call_cont k) (m_dry after)) (at_state run finish) /\
    input_stream (libc (at_state run finish)) = None /\ allocations (libc (at_state run finish)) = ids /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    disk_output (at_state run finish) = disk_output (at_state run n) /\ output_handle (at_state run finish) = None /\
    diagnostics (libc (at_state run finish)) = Some log' /\
    ProcessDiagnostics.stderr_pointer log' = ProcessDiagnostics.stderr_pointer log /\
    ProcessDiagnostics.stderr_owner log' = ProcessDiagnostics.stderr_owner log).
  { destruct reply as [changed|err].
    - destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
        (MainReadClose.read_input_returns_after_fclose_success (globalenv program) te k (m_dry closed) result Result) _ Returned)
        as (finish & End & Final & In' & Out' & Libc' & _ & Handle' & _).
      exists finish, closed, log, (ProcessInputClose.close_errno_after (ProcessInputClose.CloseSucceeded changed) old).
      rewrite Libc', In', Out', Handle'.
      split; [exact End|]. split.
      { intros _ _. eapply fclose_image; exact Called. }
      exact ((conj Consistent (conj Resources (conj Final
        (conj Closed (conj Alloc (conj In (conj Out (conj Handle (conj Diag (conj eq_refl eq_refl))))))))))).
    - destruct (MainReadClose.read_input_reports_failed_fclose program te k (m_dry closed) err Linked)
        as (resolved & Found & Path).
      assert (resolved = label) as -> by congruence.
      destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ Returned)
        as (report & Reaches & Ready & In' & Out' & Libc' & _ & Handle' & _).
      assert (ReportReady : ProductionReadStat.report_ready call (at_state run report)).
      { exists log. rewrite Libc'. exact (conj Diag (conj LogOwner LogPtr)). }
      assert (ReportHandle : output_handle (at_state run report) = None) by congruence.
      assert (LabelReady : ConfigLibc.dry_cstring (m_dry closed) (Vptr label Ptrofs.zero) (ConfigWords.bytes "close input"%string)).
      { eapply ConfigLibc.owned_cstring_load with
          (R := (ProcessInputClose.closed_input_at slot (stream_state opened) *
            (ConfigOwned.heap_ids ids * (ConfigNumber.errno_at ep (Int.repr err) *
              (StdioToken.stdio_at dslot (ProcessDiagnostics.stderr_pointer log) log * R))))%logic); [exact Read|].
        eapply WritevMemory.use_derives; [|exact Resources]. unfold ProcessInputClose.closed_input_frame, close_frame, close_msg.
        change (errno_cell p) with ep. cbn [ProcessInputClose.close_errno_after ProcessInputClose.close_errno_change]. cancel. }
      assert (ErrnoReady : (ConfigNumber.errno_at ep (Int.repr err) *
          (StdioToken.stdio_at dslot (ProcessDiagnostics.stderr_pointer log) log * (ConfigOwned.heap_ids ids *
            (ProcessInputClose.closed_input_at slot (stream_state opened) * (close_msg * R)))))%logic (m_phi closed)).
      { eapply WritevMemory.use_derives; [|exact Resources]. unfold ProcessInputClose.closed_input_frame, close_frame.
        change (errno_cell p) with ep. cbn [ProcessInputClose.close_errno_after ProcessInputClose.close_errno_change]. cancel. }
      destruct (errno_owned_access _ _ _ _ ErrnoReady) as (Loaded & Writable).
      set (diag_cont := MainReadClose.fclose_perror_cont te k err) in *.
      destruct (ProductionReadStat.fair_perror_then_ordinary points program call run ep "close input"%string
          (Vptr label Ptrofs.zero) diag_cont (m_dry closed) (Int.repr err) report
          (fun m' => Returnstate (Vint Int.mone) (call_cont k) m')
          Linked Exec Fairly Ready ReportReady ReportHandle LabelReady Loaded Writable
          (fun m' => MainReadClose.read_input_returns_after_fclose_report (globalenv program) te k m' err))
        as (finish & m' & error & prior_log & attempt & emitted & End & Final & In'' & Out'' & Closed' & Alloc' & _ & Handle''
          & Prior & AfterDiag & Errno).
      assert (prior_log = log) as -> by congruence.
      set (log' := ProcessDiagnostics.after_end_report log attempt emitted) in *.
      set (reporting := process None ep (Running
        (Callstate ProductionReadStat.perror_external [Vptr label Ptrofs.zero] diag_cont (m_dry closed)))).
      destruct (DiagnosticHeap.report_errno_realizes_heap closed reporting error m' dslot log log' ids (Int.repr err)
        (ProcessInputClose.closed_input_at slot (stream_state opened) * (close_msg * R))%logic Consistent ErrnoReady Errno)
        as (after & ReturnedDry & FinalHeap & AfterReport).
      subst m'.
      set (final_errno := match error with None => Int.repr err | Some e => Int.repr e end) in *.
      assert (AfterFrame : ProcessInputClose.closed_input_frame p slot (stream_state opened) final_errno ids
        (close_frame log') (m_phi after)).
      { eapply WritevMemory.use_derives; [|exact AfterReport]. unfold ProcessInputClose.closed_input_frame, close_frame.
        change (errno_cell p) with ep. assert (Same : ProcessDiagnostics.stderr_pointer log' = ProcessDiagnostics.stderr_pointer log)
          by reflexivity. rewrite Same. cancel; try apply VST.msl.seplog.derives_refl. }
      exists finish, after, log', final_errno. split; [lia|].
      split; [intros changed Eq; discriminate Eq|].
      rewrite Closed', Alloc', In'', Out'', Handle'', Libc', In', Out', Handle'.
      exact (conj FinalHeap (conj AfterFrame (conj Final (conj Closed (conj Alloc (conj In (conj Out
        (conj Handle (conj AfterDiag (conj eq_refl eq_refl)))))))))). }
  destruct Continue as (finish & after & log' & final_errno & End & ResourcesAtEnd).
  exists j, reply, code, after, finish, log', final_errno. split; [lia|]. exact (conj Act (conj Class ResourcesAtEnd)).
Qed.

Definition indicator_request indicator f k m := Callstate (ProcessInput.indicator_external indicator) [f] k m.

Local Lemma indicator_request_injective a b f k k' m m' :
  indicator_request a f k m = indicator_request b f k' m' -> a = b /\ k = k' /\ m = m'.
Proof.
  unfold indicator_request. destruct a, b; intro Same; try discriminate Same.
  all: split; [reflexivity| now injection Same as -> ->].
Qed.

(* The decoding is tied to the pending function symbol, rather than only
   the generic ExternalOK label shared by unrelated libc operations. *)
Local Lemma selected_indicator_step ge w log pid p f indicator k m stream ids event after code :
  PTree.get pid (processes w) = Some p -> life p = Running (indicator_request indicator f k m) ->
  ProcessInput.input_step ge (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log) pid f stream ids) event after ->
  ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, code) ->
  event = ConfigReadStatusStep.event pid stream indicator /\
  after = ProcessInput.replace_input_life w log pid p f stream ids
    (Returnstate (ProcessInput.indicator_result indicator stream) k m).
Proof.
  intros At Call Step Class.
  inversion Step as
    [h h' owner fp input allocations action Diagnostic
    |host log' owner fp input proc line cap before k' m' old reply status buffer state current returned others
      Unmapped Current Pending Size Called
    |host log' owner fp input proc selected k' m' allocations Unmapped Current Pending
    |host log' owner fp input proc kind pending returned allocations allocations' Unmapped Current Pending Called Ledger]; subst.
  - inversion Diagnostic as
      [wk wk' diagnostic caller op Scheduled
      |wk diagnostic proc fmt number ptr k' m' returned emitted Unmapped Current pending Pending Called
      |wk diagnostic proc kind ptr k' m' returned attempt emitted Unmapped Current pending Pending Called]; subst.
    + discriminate Class.
    + injection Class as Actor _. rewrite Actor, At in Current. injection Current as <-.
      unfold pending in Pending. rewrite Call in Pending. destruct indicator; discriminate Pending.
    + injection Class as Actor _. rewrite Actor, At in Current. injection Current as <-.
      unfold pending in Pending. rewrite Call in Pending. destruct kind, indicator; discriminate Pending.
  - rewrite At in Current. injection Current as <-. rewrite Call in Pending. destruct indicator; discriminate Pending.
  - rewrite At in Current. injection Current as <-. rewrite Call in Pending.
    change (Running (indicator_request indicator f k m) = Running (indicator_request selected f k' m')) in Pending.
    assert (Same : indicator_request indicator f k m = indicator_request selected f k' m') by congruence.
    apply indicator_request_injective in Same as (<- & <- & <-). split; reflexivity.
  - rewrite At in Current. injection Current as <-.
    assert (pending = indicator_request indicator f k m) as -> by congruence.
    destruct kind; inversion Called; destruct indicator; discriminate.
Qed.

Theorem fair_reader_indicator_reply points program call run ep opened log indicator k m n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let result := ProcessInput.indicator_result indicator (stream_state opened) in
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (indicator_request indicator f k m) (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log ->
  exists j, (n <= j)%nat /\ action_at run j = Some (ExternalEvent pid ExternalOK) /\
    single_root call ep (Returnstate result k m) (at_state run (S j)) /\
    single_root_resources (at_state run n) (at_state run (S j)).
Proof.
  cbn zeta. intros Linked Exec Fairly Root NoOutput Open Owner Log.
  set (pid := root_pid call).
  set (f := stream_pointer opened) in *.
  set (stream := stream_state opened) in *.
  set (request := indicator_request indicator f k m) in *.
  set (p := process None ep (Running request)).
  set (start := at_state run n) in *.
  set (w := host_of start) in *.
  set (ids := allocations (libc start)).
  set (session := ProcessInputClose.ReadingInput
    (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log) pid f stream ids)).
  assert (Found : PTree.get pid (processes w) = Some p).
  { unfold w, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Active : ProductionInput.reader_of start = Some session).
  { unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Open, Log, Owner. }
  assert (Available : exists event next code, ProcessInputClose.reader_session_step (globalenv program) session event next /\
      ProductionInput.reader_reply event = Some (pid, code)).
  { exists (ProcessInputClose.ReaderInput (ConfigReadStatusStep.event pid stream indicator)),
      (ProcessInputClose.ReadingInput (ProcessInput.replace_input_life w log pid p f stream ids
        (Returnstate (ProcessInput.indicator_result indicator stream) k m))), ExternalOK.
    split; [|reflexivity]. apply ProcessInputClose.SessionRead. unfold request, indicator_request in p.
    apply ProcessInput.InputIndicatorStep; [exact (root_no_mapping _ _ _ _ Root)|exact Found|reflexivity]. }
  destruct (fair_reader_stdio_reply points program call run ep (ProcessInput.indicator_name indicator)
      _ _ _ _ [f] k m n session Linked Exec Fairly ltac:(destruct indicator; reflexivity) Root NoOutput Active Available)
    as (j & event & next & code & Later & AtCall & Frame & Action & _ & Actual & Class & _ & Projected).
  assert (Live : life p = Running request) by reflexivity.
  unfold session in Actual. inversion Actual; subst; clear Actual.
  - match goal with Read : ProcessInput.input_step _ _ ?ev ?after |- _ =>
      destruct (selected_indicator_step _ _ _ _ _ _ _ _ _ _ _ ev after _ Found Live Read Class) as (-> & ->)
    end.
    cbn [ProductionInput.reader_reply ConfigReadStatusStep.event] in Class. injection Class as <-.
    exists j. split; [exact Later|]. split; [exact Action|].
    destruct Frame as (In & Out & Libc & Acq & Handle & Sig & Sem & Adj).
    rewrite Projected. split.
    + constructor.
      * exact (root_invocation _ _ _ _ AtCall).
      * change (PTree.set pid (process None ep (Running (Returnstate (ProcessInput.indicator_result indicator stream) k m)))
          (processes w) = PTree.set pid (process None ep (Running (Returnstate (ProcessInput.indicator_result indicator stream) k m)))
          (PTree.empty _)).
        unfold w, pid. now rewrite (root_processes _ _ _ _ Root), PTree.set2.
      * exact (root_no_mapping _ _ _ _ Root).
      * exact (root_no_timer _ _ _ _ AtCall).
      * exact (root_no_output _ _ _ _ AtCall).
      * exact (root_not_detached _ _ _ _ AtCall).
      * apply input_phase_ledger_add_heap. exact (root_input_ledger _ _ _ _ AtCall).
    + unfold single_root_resources. cbn [ProductionInput.project_reader ProcessInput.replace_input_life
        ProcessInput.input_diagnostics ProcessInput.input_heap ProcessInput.input_state ProcessDiagnostics.diagnostic_processes
        ProcessDiagnostics.diagnostic_stderr update_life replace_processes host_of runtime timed_process_host libc
        disk_input disk_output acquired_resources output_handle sigchld_configured semaphore_set adjustments].
      rewrite Libc, ProductionReadRequests.unchanged_heap_acquires_nothing, app_nil_r, Acq, In, Out, Handle, Sig.
      assert (LibcSame : libc_state
          (option_map (fun file => open_input (stream_owner file) (stream_pointer file) (stream_descriptor file)
            (stream_attributes file) stream) (input_stream (libc start))) (Some log) ids = libc start).
      { rewrite Open. unfold stream, ids. destruct (libc start), opened. cbn in Open, Log |- *. congruence. }
      split; [reflexivity|]. split; [reflexivity|]. split; [exact LibcSame|]. repeat split.
  - exfalso. lazymatch goal with Closed : ProcessInputClose.libc_fclose ?caller _ ?pending _ _ |- _ =>
      assert (caller = p) as -> by congruence;
      assert (pending = request) as -> by congruence;
      inversion Closed; destruct indicator; discriminate
    end.
Qed.

(* Embedding of the fragment's selected replies in the production trace.
   Bounds are inclusive at entry and exclusive at exit. *)
Inductive reader_events_between run : nat -> nat -> list ProcessInput.InputEvent -> Prop :=
| ReaderEventsEmpty first last :
    reader_events_between run first last []
| ReaderEventsCons first at_reply last event events pid code :
    (first <= at_reply < last)%nat ->
    ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, code) ->
    action_at run at_reply = Some (ExternalEvent pid code) ->
    reader_events_between run (S at_reply) last events ->
    reader_events_between run first last (event :: events).

Lemma reader_events_prepend_silent run first middle last events :
  (first <= middle)%nat -> reader_events_between run middle last events ->
  reader_events_between run first last events.
Proof.
  intros Order Seen. destruct Seen as [lo hi | lo reply hi ev rest pid code Bounds Class Action Tail].
  - apply ReaderEventsEmpty.
  - eapply ReaderEventsCons with (at_reply := reply); [lia|exact Class|exact Action|exact Tail].
Qed.

Lemma reader_events_append run first middle last earlier later :
  (first <= middle <= last)%nat -> reader_events_between run first middle earlier ->
  reader_events_between run middle last later -> reader_events_between run first last (earlier ++ later).
Proof.
  intros Order Earlier. revert last later Order.
  induction Earlier as [lo mid | lo reply mid ev rest pid code Bounds Class Action Tail IH];
    intros finish later Order Later; cbn [app].
  - apply (reader_events_prepend_silent run lo mid finish later); [lia|exact Later].
  - eapply ReaderEventsCons with (at_reply := reply); [lia|exact Class|exact Action|].
    apply IH; [lia|exact Later].
Qed.

(* Reinterpret the existing status control proof over suffixes of one
   arbitrary fair production execution. Ordinary segments and both
   deterministic indicator calls preserve the full pre-mmap resource frame. *)
Theorem fair_reader_follows_status points program call run ep opened log code ve k te m :
  let ge := globalenv program in
  let fragment := hd Sskip (ConfigGetline.find_file_status (fn_body code)) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> isptr (stream_pointer opened) ->
  ConfigGetline.find_file_status (fn_body code) = [ConfigGetline.file_status_fragment] ->
  PTree.get ConfigClight._input te = Some (stream_pointer opened) ->
  ConfigReadStatusStep.indicator_resolves ge ve ProcessInput.EndOfFile ->
  ConfigReadStatusStep.indicator_resolves ge ve ProcessInput.InputError ->
  forall n,
    single_root call ep (State code fragment k ve te m) (at_state run n) ->
    output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
    diagnostics (libc (at_state run n)) = Some log ->
    exists j, (n <= j)%nat /\ single_root call ep
      (State code Sskip k ve (ConfigReadStatusStep.status_temps (stream_state opened) te) m) (at_state run j) /\
      single_root_resources (at_state run n) (at_state run j) /\
      reader_events_between run n j (ConfigReadStatusStep.status_events (root_pid call) (stream_state opened)).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Pointer Fragment Input EOFSymbol ErrorSymbol.
  set (path := fun s es t => forall n,
    single_root call ep s (at_state run n) ->
    output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
    diagnostics (libc (at_state run n)) = Some log ->
    exists j, (n <= j)%nat /\ single_root call ep t (at_state run j) /\
      single_root_resources (at_state run n) (at_state run j) /\ reader_events_between run n j es).
  assert (Trans : forall a b c, single_root_resources a b -> single_root_resources b c -> single_root_resources a c).
  { unfold single_root_resources. intros a b c (In & Out & Libc & Acq & Handle & Sig & Sem & Adj)
      (In' & Out' & Libc' & Acq' & Handle' & Sig' & Sem' & Adj'). repeat split; congruence. }
  apply (ConfigReadStatusStep.config_read_status_composes (globalenv program) code (root_pid call)
    (stream_pointer opened) (stream_state opened) ve m path k te); try assumption.
  - intros s t Ordinary n Root Handle Open Log.
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Ordinary _ Root)
      as (j & End & Final & Frame).
    exists j. exact (conj End (conj Final (conj Frame (ReaderEventsEmpty run n j)))).
  - intros s t u es fs First Second n Root Handle Open Log.
    destruct (First n Root Handle Open Log) as (middle & Later & At & Frame & Earlier).
    pose proof Frame as (_ & _ & Libc & _ & Out & _).
    destruct (Second middle At (eq_trans Out Handle) ltac:(now rewrite Libc) ltac:(now rewrite Libc))
      as (finish & End & Final & Rest & Seen).
    exists finish. split; [lia|]. split; [exact Final|]. split; [eapply Trans; eassumption|].
    eapply reader_events_append with (middle := middle); [lia|exact Earlier|exact Seen].
  - intros indicator cont temps Resolves HasInput n Root Handle Open Log.
    pose proof (ConfigReadStatusStep.enter_indicator (globalenv program) code ve temps m cont indicator
      (stream_pointer opened) Resolves HasInput Pointer) as Enter.
    assert (Ordinary : ClightStackInit.ordinary_steps (globalenv program) _ _)
      by (eapply Relation_Operators.rt1n_trans; [exact Enter|apply Relation_Operators.rt1n_refl]).
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Ordinary _ Root)
      as (pending & Reaches & Here & Before).
    pose proof Before as (_ & _ & Libc & _ & Out & _).
    destruct (fair_reader_indicator_reply points program call run ep opened log indicator _ m pending
        Linked Exec Fairly Here (eq_trans Out Handle) ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc))
      as (reply & Replies & Seen & Returned & Between).
    assert (Resume : ClightStackInit.ordinary_steps (globalenv program)
        (Returnstate (ProcessInput.indicator_result indicator (stream_state opened))
          (Kcall (Some (ConfigReadStatusStep.indicator_temp indicator)) code ve temps cont) m)
        (State code Sskip cont ve (ConfigReadStatusStep.assign_result (stream_state opened) indicator temps) m)).
    { eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_returnstate|apply Relation_Operators.rt1n_refl]. }
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Resume _ Returned)
      as (finish & Ends & Final & After).
    exists finish. split; [lia|]. split; [exact Final|]. split; [eapply Trans; [exact Before|]; eapply Trans; eassumption|].
    eapply ReaderEventsCons with (at_reply := reply); [lia|reflexivity|exact Seen|constructor].
Qed.

Local Lemma selected_reader_memory_step ge w log pid p f pending stream ids event after code :
  ProductionReadRequests.reader_memory_call pending = true ->
  PTree.get pid (processes w) = Some p -> life p = Running pending ->
  ProcessInput.input_step ge (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log) pid f stream ids) event after ->
  ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, code) ->
  exists kind ids' returned,
    event = ProcessInput.InputMemory pid kind /\
    after = ProcessInput.replace_input_life w log pid p f stream ids' returned /\
    ProcessInput.input_memory_call p kind pending returned /\ ProcessInput.input_memory_heaps kind ids ids'.
Proof.
  intros Memory At Live Step Class.
  inversion Step as
    [h h' owner fp input allocations action Diagnostic
    |host log' owner fp input proc line cap before k' m' old reply status buffer state current returned others
      Unmapped Current Pending Size Called
    |host log' owner fp input proc selected k' m' allocations Unmapped Current Pending
    |host log' owner fp input proc kind request returned allocations allocations' Unmapped Current Pending Called Ledger]; subst.
  - inversion Diagnostic as
      [wk wk' diagnostic caller op Scheduled
      |wk diagnostic proc fmt number ptr k' m' returned emitted Unmapped Current request Pending Called
      |wk diagnostic proc kind ptr k' m' returned attempt emitted Unmapped Current request Pending Called]; subst.
    + discriminate Class.
    + injection Class as Actor _. rewrite Actor, At in Current. injection Current as <-.
      assert (pending = request) as -> by congruence. discriminate Memory.
    + injection Class as Actor _. rewrite Actor, At in Current. injection Current as <-.
      assert (pending = request) as -> by congruence. destruct kind; discriminate Memory.
  - rewrite At in Current. injection Current as <-.
    assert (pending = ConfigGetlineCall.getline_request line cap f k' m') as -> by congruence.
    discriminate Memory.
  - rewrite At in Current. injection Current as <-.
    change (life p = Running (indicator_request selected f k' m')) in Pending.
    assert (pending = indicator_request selected f k' m') as -> by congruence.
    destruct selected; discriminate Memory.
  - rewrite At in Current. injection Current as <-.
    assert (request = pending) as -> by congruence.
    exists kind, allocations', returned. exact (conj eq_refl (conj eq_refl (conj Called Ledger))).
Qed.

Local Lemma fclose_is_not_reader_memory p f pending reply returned :
  ProcessInputClose.libc_fclose p f pending reply returned ->
  ProductionReadRequests.reader_memory_call pending = false.
Proof. destruct 1. reflexivity. Qed.

(* One parser memory call in the open reader session. The witness used for
   enabledness is separate from whichever allocation or reply was selected. *)
Theorem fair_reader_memory_call_reply points program call run ep opened log ef args ret cc operands k m n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let stream := stream_state opened in
  let ids := allocations (libc (at_state run n)) in
  let pending := Callstate (Ctypes.External ef args ret cc) operands k m in
  let p := process None ep (Running pending) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ProductionReadRequests.reader_memory_call pending = true ->
  single_root call ep pending (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log ->
  (exists kind ids' returned, ProcessInput.input_memory_call p kind pending returned /\
     ProcessInput.input_memory_heaps kind ids ids') ->
  exists j kind ids' returned code,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent pid code) /\
    ProductionInput.reader_reply (ProcessInputClose.ReaderInput (ProcessInput.InputMemory pid kind)) = Some (pid, code) /\
    ProcessInput.input_memory_call p kind pending returned /\ ProcessInput.input_memory_heaps kind ids ids' /\
    single_root call ep returned (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = Some opened /\ diagnostics (libc (at_state run (S j))) = Some log /\
    allocations (libc (at_state run (S j))) = ids' /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\ output_handle (at_state run (S j)) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly Memory Root Handle Open Owner Log (kind & updated & possible & Call & Heaps).
  set (pid := root_pid call).
  set (f := stream_pointer opened) in *.
  set (stream := stream_state opened) in *.
  set (request := Callstate (Ctypes.External ef args ret cc) operands k m) in *.
  set (p := process None ep (Running request)) in *.
  set (start := at_state run n) in *.
  set (w := host_of start) in *.
  set (ids := allocations (libc start)) in *.
  set (source := ProcessInput.input_host (ProcessDiagnostics.diagnostic_host w log) pid f stream ids).
  assert (Found : PTree.get pid (processes w) = Some p).
  { unfold w, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Active : ProductionInput.reader_of start = Some (ProcessInputClose.ReadingInput source)).
  { unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Open, Log, Owner. }
  assert (Available : exists event next code,
      ProcessInputClose.reader_session_step (globalenv program) (ProcessInputClose.ReadingInput source) event next /\
      ProductionInput.reader_reply event = Some (pid, code)).
  { exists (ProcessInputClose.ReaderInput (ProcessInput.InputMemory pid kind)),
      (ProcessInputClose.ReadingInput (ProcessInput.replace_input_life w log pid p f stream updated possible)).
    assert (Step : ProcessInput.input_step (globalenv program) source (ProcessInput.InputMemory pid kind)
      (ProcessInput.replace_input_life w log pid p f stream updated possible)).
    { unfold source, ProcessInput.replace_input_life. eapply ProcessInput.InputMemoryStep;
        [exact (root_no_mapping _ _ _ _ Root)|exact Found|reflexivity|exact Call|exact Heaps]. }
    destruct kind as [| | | |a b|a [b|]|]; eexists.
    all: split; [now apply ProcessInputClose.SessionRead|reflexivity]. }
  assert (Supported : ProductionReadRequests.reader_active_call request = true).
  { unfold ProductionReadRequests.reader_active_call. now rewrite Memory, orb_true_r. }
  destruct (fair_active_reader_reply points program call run ep ef args ret cc operands k m n source
      Linked Exec Fairly Supported Root Handle Active Available)
    as (j & event & next & code & Later & AtCall & Frame & Action & _ & Actual & Class & _ & Projected).
  assert (Live : life p = Running request) by reflexivity.
  unfold source in Actual. inversion Actual; subst; clear Actual.
  - match goal with Read : ProcessInput.input_step _ _ ?ev ?after |- _ =>
      destruct (selected_reader_memory_step _ _ _ _ _ _ _ _ _ ev after _ Memory Found Live Read Class)
        as (selected & ids' & returned & -> & -> & Contract & Ledger)
    end.
    exists j, selected, ids', returned, code. split; [exact Later|]. split; [exact Action|].
    split; [exact Class|]. split; [exact Contract|]. split; [exact Ledger|].
    destruct Frame as (In & Out & Libc & _ & Output & _).
    rewrite Projected. split.
    + constructor.
      * exact (root_invocation _ _ _ _ AtCall).
      * change (PTree.set pid (process None ep (Running returned)) (processes w) =
          PTree.set pid (process None ep (Running returned)) (PTree.empty _)).
        unfold w, pid. now rewrite (root_processes _ _ _ _ Root), PTree.set2.
      * exact (root_no_mapping _ _ _ _ Root).
      * exact (root_no_timer _ _ _ _ AtCall).
      * exact (root_no_output _ _ _ _ AtCall).
      * exact (root_not_detached _ _ _ _ AtCall).
      * apply input_phase_ledger_add_heap. exact (root_input_ledger _ _ _ _ AtCall).
    + cbn [ProductionInput.project_reader ProcessInput.replace_input_life ProcessInput.input_diagnostics
        ProcessInput.input_state ProcessInput.input_heap ProcessDiagnostics.diagnostic_stderr
        input_stream diagnostics allocations libc disk_input disk_output output_handle].
      split.
      * change (option_map (fun file => open_input (stream_owner file) (stream_pointer file)
            (stream_descriptor file) (stream_attributes file) stream) (input_stream (libc (at_state run j))) = Some opened).
        assert (OpenAt : input_stream (libc (at_state run j)) = Some opened) by (rewrite Libc; exact Open).
        rewrite OpenAt. now destruct opened.
      * exact (conj eq_refl (conj eq_refl (conj In (conj Out (eq_trans Output Handle))))).
  - exfalso. lazymatch goal with Closed : ProcessInputClose.libc_fclose ?caller _ ?pending _ _ |- _ =>
      assert (caller = p) as -> by congruence;
      assert (pending = request) as Pending by congruence;
      pose proof (fclose_is_not_reader_memory _ _ _ _ _ Closed) as NotMemory;
      fold request in Memory; rewrite Pending, Memory in NotMemory; discriminate NotMemory
    end.
Qed.

Theorem fair_reader_memory_reply points program call run ep opened log name sg args ret cc operands k m n :
  let pid := root_pid call in
  let f := stream_pointer opened in
  let stream := stream_state opened in
  let ids := allocations (libc (at_state run n)) in
  let pending := syscall name sg args ret cc operands k m in
  let p := process None ep (Running pending) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ProductionReadRequests.reader_memory_call pending = true ->
  single_root call ep pending (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = pid ->
  diagnostics (libc (at_state run n)) = Some log ->
  (exists kind ids' returned, ProcessInput.input_memory_call p kind pending returned /\
     ProcessInput.input_memory_heaps kind ids ids') ->
  exists j kind ids' returned code,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent pid code) /\
    ProductionInput.reader_reply (ProcessInputClose.ReaderInput (ProcessInput.InputMemory pid kind)) = Some (pid, code) /\
    ProcessInput.input_memory_call p kind pending returned /\ ProcessInput.input_memory_heaps kind ids ids' /\
    single_root call ep returned (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = Some opened /\ diagnostics (libc (at_state run (S j))) = Some log /\
    allocations (libc (at_state run (S j))) = ids' /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\ output_handle (at_state run (S j)) = None.
Proof.
  cbn zeta. exact (fair_reader_memory_call_reply points program call run ep opened log
    (EF_external name sg) args ret cc operands k m n).
Qed.
