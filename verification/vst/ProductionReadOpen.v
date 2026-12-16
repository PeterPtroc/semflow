From Coq Require Import Lia List PArith ZArith Relation_Operators Strings.Ascii Strings.String.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Globalenvs Integers Maps Memory Values.
From VST.veric Require Import val_lemmas.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigEndDiagnostics ConfigHeap ConfigLineInput ConfigReadReport ConfigReadReportIO MainInput MainReadParser Observation ProcessDiagnostics ProcessInputClose ProductionFileOpen
  ProductionDiagnostics ProductionInput ProductionKill ProductionLibc ProductionMainRead ProductionOutputFile
  ProductionSignalSetup ProductionStartup ProductionUnmap ProgramLink.

Import ListNotations.
Local Open Scope Z_scope.

Definition mode_symbol := MainReadParser.read_global ___stringlit_1.
Definition open_args := [MainInput.path_type; MainInput.path_type].
Definition file_ptr := tptr MainInput.t_file.
Definition open_external : Clight.fundef := External
  (EF_external "fopen"%string (mksignature [AST.Xptr; AST.Xptr] AST.Xptr cc_default)) open_args file_ptr cc_default.
Definition open_call := Scall (Some _t'1) (Evar _fopen (Tfunction open_args file_ptr cc_default))
  [Etempvar _path MainInput.path_type; Evar mode_symbol (tarray tuchar 2)].
Definition save_stream := Sset _input (Etempvar _t'1 file_ptr).
Definition after_open :=
  match fn_body MainReadParser.linked_reader_caller with Ssequence _ tail => tail | _ => Sskip end.
Definition open_cont te k := Kcall (Some _t'1) MainReadParser.linked_reader_caller (PTree.empty _) te
  (Kseq save_stream (Kseq after_open k)).

Theorem generated_read_open_sites :
  fn_body MainReadParser.linked_reader_caller = Ssequence (Ssequence open_call save_stream) after_open /\
  match ProgramLink.linked with
  | Some program =>
      PTree.get _fopen (prog_defmap program) = Some (Gfun open_external) /\
      match Genv.find_symbol (globalenv program) mode_symbol with
      | Some b => Genv.find_var_info (Genv.globalenv (loader_program program)) b = Some v___stringlit_1
      | None => False
      end
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem loaded_read_mode program globals m cell :
  ProgramLink.linked = Some program ->
  Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (globalenv program) _stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  exists b, Genv.find_symbol (globalenv program) mode_symbol = Some b /\
    c_string_at m (Vptr b Ptrofs.zero) [ascii_of_nat 114].
Proof.
  intros Linked Loaded Stderr Kept. destruct generated_read_open_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as [_ Literal].
  destruct (Genv.find_symbol (globalenv program) mode_symbol) as [b|] eqn:Symbol; [|contradiction].
  exists b. split; [reflexivity|].
  assert (Apart : b <> cell).
  { intro Same. rewrite <- Same in Stderr.
    assert (Names : mode_symbol = _stderr) by (eapply Genv.genv_vars_inj; eassumption).
    vm_compute in Names. discriminate. }
  pose proof (Genv.find_var_info_not_fresh _ _ Loaded Literal) as Valid.
  pose proof (Genv.init_mem_characterization _ _ Literal Loaded) as (_ & _ & _ & Init).
  specialize (Init eq_refl).
  split.
  - cbn [In]. intros [Bad | []]. vm_compute in Bad. discriminate.
  - exists b, Ptrofs.zero. split; [reflexivity|].
    eapply Mem.loadbytes_unchanged_on; [exact Kept | intros; exact (conj Apart Valid) | exact Init].
Qed.

Local Definition reader := MainReadParser.linked_reader_caller.
Local Definition reader_temps path config info :=
  PTree.set _info info (PTree.set _config config (PTree.set _path path (create_undef_temps (fn_temps reader)))).

Local Lemma reader_entry (ge : genv) path config info m :
  function_entry2 ge reader [path; config; info] m (PTree.empty _) (reader_temps path config info) m.
Proof.
  apply function_entry2_intro.
  - apply Coqlib.list_norepet_nil.
  - vm_compute. repeat (apply Coqlib.list_norepet_cons; [cbn; intuition discriminate |]). apply Coqlib.list_norepet_nil.
  - vm_compute. intros x y X Y Same. subst y. intuition congruence.
  - constructor.
  - reflexivity.
Qed.

Theorem read_input_calls_fopen program path config info k m globals cell :
  ProgramLink.linked = Some program ->
  Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (globalenv program) _stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  (exists b ofs, path = Vptr b ofs) ->
  exists te mode,
    ClightStackInit.ordinary_steps (globalenv program) (Callstate (Internal reader) [path; config; info] k m)
      (ProductionFileOpen.fopen_input path mode (open_cont te k) m) /\
    c_string_at m mode [ascii_of_nat 114] /\
    PTree.get _path te = Some path /\
    PTree.get _config te = Some config /\ PTree.get _info te = Some info.
Proof.
  intros Linked Init Stderr Frame (path_block & path_ofs & ->).
  destruct (loaded_read_mode _ _ _ _ Linked Init Stderr Frame) as (mode_block & ModeSymbol & ModeText).
  destruct generated_read_open_sites as [Body Sites]. rewrite Linked in Sites. destruct Sites as [Open _].
  apply MainReadParser.defmap_callable in Open as (open_block & OpenSymbol & OpenFunction).
  set (path := Vptr path_block path_ofs).
  set (te := reader_temps path config info).
  exists te, (Vptr mode_block Ptrofs.zero). split; [|exact (conj ModeText (conj eq_refl (conj eq_refl eq_refl)))].
  eapply rt1n_trans; [apply ClightLocal.step_internal_function, reader_entry|].
  change (fn_body reader = Ssequence (Ssequence open_call save_stream) after_open) in Body.
  rewrite Body. eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [|apply rt1n_refl].
  eapply ClightLocal.step_call with (vf := Vptr open_block Ptrofs.zero) (tyargs := open_args)
    (tyres := file_ptr) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := open_block) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [apply PTree.gempty | exact OpenSymbol].
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := path).
    + apply eval_Etempvar. reflexivity.
    + reflexivity.
    + eapply eval_Econs with (v1 := Vptr mode_block Ptrofs.zero).
      * eapply eval_Elvalue with (loc := mode_block) (ofs := Ptrofs.zero) (bf := Full).
        -- apply eval_Evar_global; [apply PTree.gempty | exact ModeSymbol].
        -- now apply deref_loc_reference.
      * reflexivity.
      * constructor.
  - cbn [Genv.find_funct].
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact OpenFunction | congruence].
  - reflexivity.
Qed.

Theorem fair_execution_requests_fopen program ext call run :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  exists n ep m le te reader_te argv path mode cfg info before,
    single_root call ep (ProductionFileOpen.fopen_input path mode
      (open_cont reader_te (ProductionMainRead.main_read_cont le te)) m) (at_state run n) /\
    c_string_at m path (input_path call) /\ c_string_at m mode [ascii_of_nat 114] /\
    argv_at m [program_name call; input_path call; output_path call] argv /\
    PTree.get _path reader_te = Some path /\
    PTree.get _config reader_te = Some (Vptr cfg Ptrofs.zero) /\
    PTree.get _info reader_te = Some (Vptr info Ptrofs.zero) /\
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before m /\
    ScalarImage.scalar_image m cfg /\
    (forall target ofs, ep = Vptr target ofs -> target <> info) /\
    (forall b ofs eo, path = Vptr b ofs -> ep <> Vptr b eo) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    acquired_resources (at_state run n) = [] /\ output_handle (at_state run n) = None /\
    semaphore_set (host_of (at_state run n)) = None /\ sigchld_configured (at_state run n) = false /\
    exists stream text globals cell,
      libc (at_state run n) = initial_libc (root_pid call) stream text /\
      isptr stream /\ Mem.load Mptr m cell 0 = Some stream /\
      (exists eb ofs, ep = Vptr eb ofs /\ Mem.valid_block before eb /\ ~ Mem.valid_block globals eb /\
         Mem.valid_access m Mint32 eb (Ptrofs.unsigned ofs) Writable /\
         Mem.loadv Mint32 m ep = Some (Vint Int.zero)) /\
      (forall b, Mem.valid_block globals b -> Mem.valid_block before b) /\
      Genv.init_mem (loader_program program) = Some globals /\
      Genv.find_symbol (globalenv program) _stderr = Some cell /\
      Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m /\
      Mem.unchanged_on (fun b _ => Mem.valid_block before b) before m /\
      ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.stack_initial_loads le m /\
      ProductionMainRead.main_cleanup_initialized le te m /\
      ProductionMainRead.loader_output_argument call te before globals ep m stream.
Proof.
  intros Linked Exec Fairly.
  destruct (ProductionMainRead.fair_execution_requests_read_input _ _ _ _ Exec Fairly) as
    (start & ep & globals & before & le & te & argv & path & cfg & info & m & cell & Root & Text & Args & Config &
     Info & Own & Image & Apart & PathApart & Loaded & StdSymbol & Global & Input & Output & Acquired & NoHandle & NoSem & Unconfigured &
     stream & text & Libc & LogPtr & LogLoad & Err & LiveGlobals & Kept & Distinct & Initialized & Cleanup & OutputArgument).
  assert (PathPointer : exists b ofs, path = Vptr b ofs) by (destruct Text as [_ [b [ofs [Ptr _]]]]; eauto).
  destruct (read_input_calls_fopen program path (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero)
    (ProductionMainRead.main_read_cont le te) m globals cell Linked Loaded StdSymbol Global PathPointer)
    as (reader_te & mode & Steps & Mode & PathArg & ConfigArg & InfoArg).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Steps _ Root)
    as (finish & Later & At & Frame).
  destruct Frame as (In' & Out' & Lib' & Acq' & Handle' & Sig' & Sem' & Adj').
  exists finish, ep, m, le, te, reader_te, argv, path, mode, cfg, info, before.
  split; [exact At|]. split; [exact Text|]. split; [exact Mode|]. split; [exact Args|].
  split; [exact PathArg|]. split; [exact ConfigArg|]. split; [exact InfoArg|]. split; [exact Config|]. split; [exact Info|].
  split; [exact Own|]. split; [exact Image|]. split; [exact Apart|]. split; [exact PathApart|].
  repeat split; try congruence.
  exists stream, text, globals, cell. rewrite Lib'.
  exact (conj Libc (conj LogPtr (conj LogLoad (conj Err (conj LiveGlobals (conj Loaded (conj StdSymbol (conj Global
    (conj Kept (conj Distinct (conj Initialized (conj Cleanup OutputArgument)))))))))))).
Qed.

Local Ltac unfold_linux_external :=
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].

Theorem linux_input_management_projects points program pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> mapping (host_of s) = None ->
  ProductionFileOpen.input_management program pid reply s s' ->
  production_step program (ProductionDiagnostics.linux_integration points) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Unmapped Step. inversion Step; subst.
  all: eapply ProductionExternal; [eassumption | eassumption | exact Idle | reflexivity |].
  all: unfold_linux_external; tauto.
Qed.

Theorem single_root_fopen_enabled points program call ep path mode k m s :
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
  c_string_at m path (input_path call) -> c_string_at m mode [ascii_of_nat 114] ->
  input_stream (libc s) = None ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Root Path Mode Closed.
  set (pid := root_pid call).
  set (p := process None ep (Running (ProductionFileOpen.fopen_input path mode k m))).
  assert (Present : current_process s pid = Some p).
  { unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  destruct (Mem.alloc m 0 1) as [allocated b] eqn:Allocated.
  set (stream := Vptr b Ptrofs.zero).
  set (after := ProductionFileOpen.file_return s pid p stream k allocated
    (ProductionFileOpen.register_input s pid stream Int.zero)
    [Observation.resource Observation.FileHandle (Pos.to_nat b)]).
  assert (Open : ProductionFileOpen.input_management program pid ExternalOK s after).
  { unfold after, stream. eapply ProductionFileOpen.FopenSuccess with (err := None).
    - exact Present.
    - reflexivity.
    - exact Closed.
    - now rewrite (root_invocation _ _ _ _ Root).
    - exact Mode.
    - exact Allocated.
    - vm_compute. discriminate.
    - split; [exact I|reflexivity]. }
  exists (ExternalEvent pid ExternalOK), after. split; [reflexivity |].
  apply linux_input_management_projects.
  - rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - exact (root_no_mapping _ _ _ _ Root).
  - exact Open.
Qed.

Local Lemma fopen_external_is_input_management points program pid p path mode k m reply s s' :
  current_process s pid = Some p -> life p = Running (ProductionFileOpen.fopen_input path mode k m) ->
  input_stream (libc s) = None -> mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionFileOpen.input_management program pid reply s s'.
Proof.
  intros At Call Closed Unmapped External. revert External. unfold_linux_external. intro External.
  assert (CallSource : forall pr st, current_process s pid = Some pr -> life pr = Running st ->
       st = ProductionFileOpen.fopen_input path mode k m) by (intros; congruence).
  destruct External as [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  all: try solve [exact Input | contradiction].
  all: let match_call := fun dummy =>
    match goal with
    | Lookup : current_process ?state ?who = Some ?pr, Life : life ?pr = Running ?before |- _ =>
        first [constr_eq Lookup At; fail 1 |
          let Source := fresh "Source" in
          pose proof (CallSource _ _ Lookup Life) as Source; rewrite Source in *; clear Source]
    end in
    first [solve [inversion Print; subst; match_call constr:(tt);
                  match goal with H : ProductionDiagnostics.diagnostic_reply _ _ _ _ _ _ _ |- _ => inversion H end]
          |solve [inversion Unmap; subst; congruence]
          |solve [inversion Kill; subst; match_call constr:(tt);
                  match goal with H : ProductionKill.kill_reply _ _ _ _ _ _ _ _ |- _ => inversion H end]
          |solve [inversion Signal; subst; match_call constr:(tt);
                  match goal with H : ProductionSignalSetup.signal_setup_reply _ _ _ _ _ _ |- _ => inversion H end]
          |solve [inversion Libc; subst; match_call constr:(tt);
                  match goal with H : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ =>
                    inversion H; subst;
                    match goal with
                    | Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion Report
                    | Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free
                    | Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt
                    end
                  end]
          |solve [inversion Output; subst; match_call constr:(tt);
                  match goal with H : ProductionOutputFile.output_reply _ _ _ _ _ _ _ _ |- _ => inversion H end]
          | idtac].
  destruct Reader as [before session event next who code Active Step Class Visible].
  unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active. rewrite Closed in Active.
  destruct (diagnostics (libc before)) as [log|] eqn:Log; try discriminate Active.
  injection Active as <-. inversion Step; subst. clear Step.
  match goal with Run : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion Run; subst end.
  - discriminate Class.
  - cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
    unfold current_process in At. unfold ProductionFileOpen.fopen_input, syscall in Call.
    unfold pending in *. cbn [ProcessDiagnostics.diagnostic_processes] in *. congruence.
  - cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
    unfold current_process in At. unfold ProductionFileOpen.fopen_input, syscall in Call.
    unfold pending in *. destruct kind;
      cbn [ProcessDiagnostics.diagnostic_processes] in *;
      match goal with Active : life _ = Running (ConfigEndDiagnostics.end_report_request _ _ _ _ _) |- _ =>
        unfold ConfigEndDiagnostics.end_report_request, ConfigEndDiagnostics.end_report_external,
          ConfigEndDiagnostics.end_report_args, ConfigReadReport.report_external in Active;
        cbn in Active; congruence
      end.
Qed.

Local Lemma fopen_kernel_unsupported ge path mode k m :
  kernel_unsupported ge (ProductionFileOpen.fopen_input path mode k m).
Proof.
  unfold kernel_unsupported, ProductionFileOpen.fopen_input, syscall. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Local Lemma single_root_fopen_external points program call ep path mode k m s reply s' :
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
  input_stream (libc s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program (root_pid call) reply s s' ->
  ProductionFileOpen.input_management program (root_pid call) reply s s'.
Proof.
  intros Root Closed External.
  eapply fopen_external_is_input_management with
    (p := process None ep (Running (ProductionFileOpen.fopen_input path mode k m)));
    [|reflexivity|exact Closed|exact (root_no_mapping _ _ _ _ Root)|exact External].
  unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss.
Qed.

Theorem single_root_fopen_step points program call ep path mode k m s event s' :
  ProgramLink.linked = Some program ->
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
  input_stream (libc s) = None ->
  production_step program (ProductionDiagnostics.linux_integration points) s event s' ->
  (event = ProductionExecution.KernelEvent Tick /\ single_root call ep (ProductionFileOpen.fopen_input path mode k m) s' /\
    single_root_resources s s') \/
  exists reply, event = ExternalEvent (root_pid call) reply /\
    ProductionFileOpen.input_management program (root_pid call) reply s s'.
Proof.
  intros Linked Root Closed Step.
  pose proof (fopen_kernel_unsupported (globalenv program) path mode k m) as NoKernel.
  destruct (single_root_external_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Root NoKernel Step)
    as [Tick | [reply [Event External]]].
  - exact (or_introl Tick).
  - right. exists reply. split; [exact Event | eapply single_root_fopen_external; eassumption].
Qed.

Theorem fair_single_root_fopen_reply points program call run ep path mode k m n :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) (at_state run n) ->
  c_string_at m path (input_path call) -> c_string_at m mode [ascii_of_nat 114] ->
  input_stream (libc (at_state run n)) = None ->
  exists j reply,
    (n <= j)%nat /\ single_root call ep (ProductionFileOpen.fopen_input path mode k m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    ProductionFileOpen.input_management program (root_pid call) reply (at_state run j) (at_state run (S j)).
Proof.
  intros Exec Fairly Root Path Mode Closed.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & mem & b & fn & argv & errno & cell & Link & _)]; exact Link. }
  pose proof (fopen_kernel_unsupported (globalenv program) path mode k m) as NoKernel.
  set (P := fun s => input_stream (libc s) = None).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { unfold P. intros s s' ClosedHere (_ & _ & Libc & _). now rewrite Libc. }
  assert (Enabled : forall s, single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
    P s -> pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here ClosedHere. exact (single_root_fopen_enabled _ _ _ _ _ _ _ _ _ Here Path Mode ClosedHere). }
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Fairly NoKernel
    Preserve Enabled Root Closed) as (j & reply & Later & Here & ClosedHere & Frame & Action & External).
  exists j, reply. split; [exact Later|]. split; [exact Here|]. split; [exact Frame|]. split; [exact Action|].
  eapply single_root_fopen_external; eassumption.
Qed.

Theorem input_file_return_keeps_root call ep st s k v m metadata resources :
  single_root call ep st s ->
  input_phase_ledger (acquired_resources s ++ resources) ->
  single_root call ep (Returnstate v k m)
    (ProductionFileOpen.file_return s (root_pid call) (process None ep (Running st)) v k m metadata resources).
Proof.
  intros Root Ledger. constructor.
  - exact (root_invocation _ _ _ _ Root).
  - cbn [host_of runtime timed_process_host ProductionFileOpen.file_return update_life replace_processes
         parent_pid errno_cell processes]. rewrite (root_processes _ _ _ _ Root), PTree.set2. reflexivity.
  - exact (root_no_mapping _ _ _ _ Root).
  - exact (root_no_timer _ _ _ _ Root).
  - exact (root_no_output _ _ _ _ Root).
  - exact (root_not_detached _ _ _ _ Root).
  - exact Ledger.
Qed.

Lemma input_file_return_no_acquisition call ep st s k v m metadata :
  single_root call ep st s ->
  single_root call ep (Returnstate v k m)
    (ProductionFileOpen.file_return s (root_pid call) (process None ep (Running st)) v k m metadata []).
Proof.
  intro Root. apply input_file_return_keeps_root; [exact Root|].
  rewrite app_nil_r. exact (root_input_ledger _ _ _ _ Root).
Qed.

Definition input_open_observed call run :=
  exists n ep path mode k m,
    action_at run n = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep (ProductionFileOpen.fopen_input path mode k m) (at_state run n) /\
    file_handle_count (acquired_resources (at_state run (S n))) =
      S (file_handle_count (acquired_resources (at_state run n))).

Theorem single_root_fopen_reply program call ep path mode k m s reply s' :
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
  acquired_resources s = [] ->
  ProductionFileOpen.input_management program (root_pid call) reply s s' ->
  exists v m', single_root call ep (Returnstate v k m') s' /\
    disk_input s' = disk_input s /\ disk_output s' = disk_output s /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m m' /\
    ((reply = ExternalOK /\ exists b fd,
        v = Vptr b Ptrofs.zero /\ Mem.valid_pointer m' b 0 = true /\
        input_stream (libc s') = Some (open_input (root_pid call) v fd (input_attributes call)
          (ConfigLineInput.input_stream (disk_input s) false false)) /\
        file_handle_count (acquired_resources s') = 1%nat) \/
     (reply = ExternalFailed /\ v = Vnullptr /\ input_stream (libc s') = None /\ acquired_resources s' = [])).
Proof.
  intros Root NoAcquisitions Step.
  set (request := ProductionFileOpen.fopen_input path mode k m) in *.
  assert (Source : forall p before, current_process s (root_pid call) = Some p ->
    life p = Running before -> p = process None ep (Running request) /\ before = request).
  { intros p before Lookup Life. unfold current_process in Lookup.
    rewrite (root_processes _ _ _ _ Root), PTree.gss in Lookup. injection Lookup as <-.
    split; [reflexivity|]. symmetry. now injection Life. }
  inversion Step; subst;
    match goal with At : current_process s (root_pid call) = Some ?p, Life : life ?p = Running _ |- _ =>
      destruct (Source _ _ At Life) as [-> CallShape];
      unfold request, ProductionFileOpen.fopen_input, ProductionFileOpen.fileno_input,
        ProductionFileOpen.fstat_input, syscall in CallShape;
      try discriminate CallShape; injection CallShape; intros; subst
    end.
  - eexists (Vptr b Ptrofs.zero), _. split.
    { apply input_file_return_keeps_root; [exact Root|]. rewrite NoAcquisitions.
      split; [|reflexivity]. intros r [<- | []] [Bad | [Bad | Bad]]; discriminate Bad. }
    do 2 (split; [reflexivity|]).
    assert (Frame : ProductionFileOpen.input_memory_frame ep (fun _ => False) allocated reply_mem).
    { match goal with Reply : ProductionFileOpen.errno_reply _ _ _ _ |- _ =>
        exact (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ _ (proj2 Reply))
      end. }
    split.
    + eapply ProductionFileOpen.input_memory_frame_trans; [|exact Frame]. split.
      * eapply Mem.alloc_unchanged_on; eassumption.
      * split.
        -- intros b' ofs p Perm. eapply Mem.perm_alloc_1; eassumption.
        -- intros _ (old & Load).
           destruct ep as [| | | | |peer ofs]; try discriminate Load.
           exists old. cbn [Mem.loadv] in Load |- *.
           erewrite Mem.load_alloc_unchanged; [exact Load|eassumption|].
           eapply Mem.perm_valid_block.
           exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) (Ptrofs.unsigned ofs) ltac:(cbn; lia)).
    + left. split; [reflexivity|]. exists b, fd. split; [reflexivity|]. split.
      * apply Mem.valid_pointer_nonempty_perm. apply (proj1 (proj2 Frame)).
        apply Mem.perm_implies with (p1 := Freeable); [eapply Mem.perm_alloc_2; [eassumption|lia] | constructor].
      * cbn [ProductionFileOpen.file_return libc ProductionFileOpen.register_input input_stream acquired_resources].
        rewrite (root_invocation _ _ _ _ Root), NoAcquisitions. now split.
  - eexists Vnullptr, _. split; [apply input_file_return_no_acquisition; exact Root |].
    do 2 (split; [reflexivity|]). split.
    + eapply (ProductionFileOpen.errno_reply_frames_memory (process None ep (Running request)) _ _ (Some err)).
      cbn [ConfigReadReportIO.report_errno]. eassumption.
    + right. do 2 (split; [reflexivity|]).
      cbn [ProductionFileOpen.file_return libc input_stream acquired_resources]. now rewrite NoAcquisitions.
Qed.
