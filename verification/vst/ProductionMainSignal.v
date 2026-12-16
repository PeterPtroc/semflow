From Coq Require Import Bool Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Clightdefs Coqlib Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionConfigImage ProductionPublicText MainClight ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigEndDiagnostics ConfigHeap ConfigHeapCalls ConfigNumber
  ConfigOwned ConfigReadPrefix ConfigReadState ConfigWords InitialMemoryFrame Input MainInput MainReadParser
  MmapGuard ProcessDiagnostics ProcessInput ProcessInputClose ProductionDiagnostics ProductionFileOpen
  ProductionInput ProductionKill ProductionLibc ProductionMainAccept ProductionMainRead
  ProductionComposition ProductionConfigStorage ProductionOutputFile ProductionOutputGuard ProductionReaderBindings ProductionReaderClose
  ProductionReaderStart ProductionSignalSetup ProductionUnmap ProcessInputClose ProgramLink WritevMemory.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Notation action_type := ProductionSignalSetup.action_type.
Local Notation mask_type := ProductionSignalSetup.sigset_type.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Definition action_address := Eaddrof (Evar _action action_type) (tptr action_type).
Local Definition mask_field := Efield (Evar _action action_type) _sa_mask mask_type.
Local Definition mask_address := Eaddrof mask_field (tptr mask_type).
Local Definition signal_arguments := [tint; tptr action_type; tptr action_type].
Local Definition clear_mask := Scall (Some _t'2)
  (Evar _sigemptyset (Tfunction [tptr mask_type] tint cc_default)) [mask_address].
Local Definition install_action := Scall (Some _t'4)
  (Evar _sigaction (Tfunction signal_arguments tint cc_default))
  [Econst_int (Int.repr 17) tint; action_address; Ecast (Econst_int Int.zero tint) (tptr tvoid)].
Local Definition failed tmp := Ebinop Oeq (Etempvar tmp tint)
  (Eunop Oneg (Econst_int Int.one tint) tint) tint.
Local Definition save_signal_result := Sset _t'3 (Ecast (failed _t'4) tbool).
Local Definition test_mask := Sifthenelse (failed _t'2) (Sset _t'3 (Econst_int Int.one tint))
  (Ssequence install_action save_signal_result).

Local Fixpoint drop_assignments s :=
  match s with Ssequence (Sassign _ _) rest => drop_assignments rest | _ => s end.
Local Definition signal_parts :=
  match drop_assignments ProductionMainRead.after_read with
  | Ssequence (Ssequence _ (Sifthenelse _ error Sskip)) rest => (error, rest)
  | _ => (Sskip, Sskip)
  end.
Local Definition report_signal_failure := fst signal_parts.
Definition after_signal := snd signal_parts.
Local Definition test_signal := Sifthenelse (Etempvar _t'3 tint) report_signal_failure Sskip.
Local Definition signal_site := Ssequence (Ssequence (Ssequence clear_mask test_mask) test_signal) after_signal.
Local Definition signal_tail := Kseq after_signal (Kseq ProductionMainRead.main_tail Kstop).
Local Definition clear_mask_tail := Kseq test_mask (Kseq test_signal signal_tail).
Local Definition install_tail := Kseq save_signal_result (Kseq test_signal signal_tail).
Local Definition signal_stack := PTree.set _action action_type (PTree.empty type).

Definition main_mask_request le te b m :=
  ProductionSignalSetup.sigemptyset_request (Vptr b (Ptrofs.repr 8))
    (Kcall (Some _t'2) ProductionMainRead.main_code le te clear_mask_tail) m.
Definition main_action_request le te b m :=
  ProductionSignalSetup.sigaction_request (Vptr b Ptrofs.zero)
    (Kcall (Some _t'4) ProductionMainRead.main_code le te install_tail) m.
Definition main_after_signal le te m :=
  State ProductionMainRead.main_code after_signal (Kseq ProductionMainRead.main_tail Kstop) le te m.

Local Definition signal_bindings (program : Clight.program) :=
  PTree.get _sigemptyset (prog_defmap program) = Some (Gfun ProductionSignalSetup.sigemptyset_fn) /\
  PTree.get _sigaction (prog_defmap program) = Some (Gfun ProductionSignalSetup.sigaction_fn).

Local Definition action_handler : ClightStackInit.stack_scalar := (_action, 0, Mptr).
Local Definition action_flags : ClightStackInit.stack_scalar := (_action, 136, Mint32).

Theorem linked_main_signal_sites program : ProgramLink.linked = Some program ->
  let ge := globalenv program in
  signal_bindings program /\
  PTree.get _action ProductionMainRead.main_types = Some action_type /\
  PTree.get _sigemptyset ProductionMainRead.main_types = None /\
  PTree.get _sigaction ProductionMainRead.main_types = None /\
  @Ctypes.sizeof ge action_type = 152 /\
  ClightStackInit.local_place ge mask_field = Some (_action, action_type, Ptrofs.repr 8) /\
  ClightStackInit.initialization_tail ge signal_stack ProductionMainRead.after_read = signal_site /\
  ClightStackInit.initialization_load ge signal_stack ProductionMainRead.after_read action_handler None = Some Vnullptr /\
  ClightStackInit.initialization_load ge signal_stack ProductionMainRead.after_read action_flags None = Some (Vint Int.zero).
Proof.
  assert (Computed : match ProgramLink.linked with Some p =>
    let ge := globalenv p in
    signal_bindings p /\
    PTree.get _action ProductionMainRead.main_types = Some action_type /\
    PTree.get _sigemptyset ProductionMainRead.main_types = None /\
    PTree.get _sigaction ProductionMainRead.main_types = None /\
    @Ctypes.sizeof ge action_type = 152 /\
    ClightStackInit.local_place ge mask_field = Some (_action, action_type, Ptrofs.repr 8) /\
    ClightStackInit.initialization_tail ge signal_stack ProductionMainRead.after_read = signal_site /\
    ClightStackInit.initialization_load ge signal_stack ProductionMainRead.after_read action_handler None = Some Vnullptr /\
    ClightStackInit.initialization_load ge signal_stack ProductionMainRead.after_read action_flags None = Some (Vint Int.zero)
    | None => False end).
  { vm_compute. repeat split; reflexivity. }
  intro Linked. now rewrite Linked in Computed.
Qed.

Local Lemma main_signal_keeps_caller_temps program :
  ProgramLink.linked = Some program ->
  forall id, id = _argv \/ id = _output_fd \/ id = _result ->
    ClightStackInit.initialization_keeps_temp (globalenv program) signal_stack
      ProductionMainRead.after_read id = true.
Proof.
  assert (Checked : match ProgramLink.linked with
    | Some p =>
        ClightStackInit.initialization_keeps_temp (globalenv p) signal_stack ProductionMainRead.after_read _argv = true /\
        ClightStackInit.initialization_keeps_temp (globalenv p) signal_stack ProductionMainRead.after_read _output_fd = true /\
        ClightStackInit.initialization_keeps_temp (globalenv p) signal_stack ProductionMainRead.after_read _result = true
    | None => False
    end).
  { vm_compute. repeat split; reflexivity. }
  intros Linked id [-> | [-> | ->]]; rewrite Linked in Checked; tauto.
Qed.

Lemma linked_function_value (program : Clight.program) le te m id types result convention fn :
  PTree.get id le = None -> PTree.get id (prog_defmap program) = Some (Gfun fn) ->
  exists b, eval_expr (globalenv program) le te m (Evar id (Tfunction types result convention)) (Vptr b Ptrofs.zero) /\
    Genv.find_funct (globalenv program) (Vptr b Ptrofs.zero) = Some fn.
Proof.
  intros Local Function. destruct (MainReadParser.defmap_callable _ _ _ Function) as (b & Symbol & Found).
  exists b. split.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + exact (eval_Evar_global _ _ _ _ _ _ _ Local Symbol).
    + now apply deref_loc_reference.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found|congruence].
Qed.

Lemma main_global_slot le id :
  (forall slot, option_map (@snd block type) (PTree.get slot le) = PTree.get slot ProductionMainRead.main_types) ->
  PTree.get id ProductionMainRead.main_types = None -> PTree.get id le = None.
Proof.
  intros Layout Absent. specialize (Layout id). rewrite Absent in Layout. now destruct (PTree.get id le) as [[b ty]|].
Qed.

Local Ltac control step := eapply next; [step |].
Local Ltac sequence := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem main_initializes_signal_mask program le te before m b :
  ProgramLink.linked = Some program -> ClightStackInit.stack_blocks_disjoint le ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _action le = Some (b, action_type) -> ~ Mem.valid_block before b ->
  Mem.range_perm m b 0 152 Cur Freeable ->
  exists regs ready,
    ClightStackInit.ordinary_steps (globalenv program)
      (ProductionMainAccept.main_after_read_success le te m) (main_mask_request le regs b ready) /\
    Mem.mem_access ready = Mem.mem_access m /\
    Mem.range_perm ready b 0 152 Cur Freeable /\
    image_frame m ready /\ Mem.unchanged_on (fun peer pos => peer = b -> ~ (0 <= pos < 152)) m ready /\
    Mem.load Mptr ready b 0 = Some Vnullptr /\
    Mem.load Mint32 ready b 136 = Some (Vint Int.zero) /\
    (forall id, ClightStackInit.initialization_keeps_temp (globalenv program) signal_stack
      ProductionMainRead.after_read id = true ->
      PTree.get id regs = PTree.get id (PTree.set _t'1 (Vint Int.zero) te)) /\
    (forall cell prior, ClightStackInit.scalar_load le m cell prior ->
      ClightStackInit.scalar_load le ready cell (ClightStackInit.initialization_load (globalenv program)
        signal_stack ProductionMainRead.after_read cell prior)).
Proof.
  intros Linked Distinct Layout Slot Fresh Writable.
  destruct (linked_main_signal_sites _ Linked) as ([Clear Install] & Action & NoMask & NoAction & Size & Field & Site & Handler & Flags).
  assert (Stack : ClightStackInit.stack_frame (globalenv program) signal_stack le before m).
  { intros id ty Found. unfold signal_stack in Found. rewrite PTree.gsspec, PTree.gempty in Found.
    destruct (peq id _action) as [->|]; [|discriminate]. injection Found as <-.
    exists b. exact (conj Slot (conj Fresh (eq_ind_r (fun n => Mem.range_perm m b 0 n Cur Freeable) Writable Size))). }
  destruct (ClightStackInit.checked_initialization_prefix _ _ ProductionMainRead.main_code le
    (PTree.set _t'1 (Vint Int.zero) te) before m (Kseq ProductionMainRead.main_tail Kstop)
    ProductionMainRead.after_read Stack) as (regs & ready & Prefix & Access & _ & Image & Frame & Keep & Temps & _ & Loads).
  assert (Private : PTree.get _sigemptyset le = None) by (eapply main_global_slot; eassumption).
  destruct (linked_function_value program le regs ready _sigemptyset [tptr mask_type] tint cc_default
    _ Private Clear) as (f & Expr & Function).
  pose proof (Frame _ _ (PTree.gss _action action_type (PTree.empty _))) as (slot & At & _ & Owned).
  rewrite Slot in At. injection At as <-. rewrite Size in Owned.
  exists regs, ready. split.
  - unfold ProductionMainAccept.main_after_read_success.
    rewrite Site in Prefix. eapply ProductionMainRead.ordinary_steps_trans; [exact Prefix|].
    unfold signal_site, main_mask_request, clear_mask_tail, signal_tail. do 3 sequence.
    control ltac:(eapply ClightLocal.step_call with (vf := Vptr f Ptrofs.zero) (tyargs := [tptr mask_type])
      (tyres := tint) (cconv := cc_default)).
    + reflexivity.
    + exact Expr.
    + eapply eval_Econs with (v1 := Vptr b (Ptrofs.repr 8)).
      * apply eval_Eaddrof. eapply ClightStackInit.local_place_sound; eassumption.
      * reflexivity.
      * constructor.
    + exact Function.
    + reflexivity.
    + apply done.
  - split; [exact Access|]. split; [exact Owned|]. split; [exact Image|]. split.
    { eapply Mem.unchanged_on_implies; [exact Keep|].
      intros peer ofs Different Valid id ty SlotType Lookup.
      unfold signal_stack in SlotType. rewrite PTree.gsspec, PTree.gempty in SlotType.
      destruct (peq id _action) as [->|]; [|discriminate]. injection SlotType as <-.
      rewrite Slot in Lookup. injection Lookup as <-. rewrite Size. now apply Different. }
    pose proof (Loads Distinct action_handler None I) as HandlerValue. rewrite Handler in HandlerValue.
    pose proof (Loads Distinct action_flags None I) as FlagsValue. rewrite Flags in FlagsValue.
    exact (conj (HandlerValue _ _ Slot) (conj (FlagsValue _ _ Slot) (conj Temps (Loads Distinct)))).
Qed.

Local Lemma zero_is_not_failed ge le te m tmp :
  PTree.get tmp te = Some (Vint Int.zero) -> eval_expr ge le te m (failed tmp) (Vint Int.zero).
Proof.
  intro Value. unfold failed. eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone).
  - now apply eval_Etempvar.
  - eapply eval_Eunop; [constructor|reflexivity].
  - reflexivity.
Qed.

Definition mask_return le te m := Returnstate (Vint Int.zero)
  (Kcall (Some _t'2) ProductionMainRead.main_code le te clear_mask_tail) m.
Definition action_return le te m := Returnstate (Vint Int.zero)
  (Kcall (Some _t'4) ProductionMainRead.main_code le te install_tail) m.

Theorem main_mask_reply_requests_sigaction program le te b m :
  ProgramLink.linked = Some program ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _action le = Some (b, action_type) ->
  ClightStackInit.ordinary_steps (globalenv program) (mask_return le te m)
    (main_action_request le (PTree.set _t'2 (Vint Int.zero) te) b m).
Proof.
  intros Linked Layout Slot. destruct (linked_main_signal_sites _ Linked) as ([_ Install] & _ & _ & NoAction & _).
  assert (Global : PTree.get _sigaction le = None) by (eapply main_global_slot; eassumption).
  set (regs := PTree.set _t'2 (Vint Int.zero) te).
  destruct (linked_function_value program le regs m _sigaction signal_arguments tint cc_default
    _ Global Install) as (f & Expr & Function).
  unfold mask_return, clear_mask_tail, main_action_request, test_mask.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply zero_is_not_failed, PTree.gss | reflexivity]).
  sequence. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr f Ptrofs.zero) (tyargs := signal_arguments)
    (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Expr.
  - eapply eval_Econs with (v1 := Vint (Int.repr 17)); [constructor|reflexivity|].
    eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
    + apply eval_Eaddrof, eval_Evar_local. exact Slot.
    + reflexivity.
    + eapply eval_Econs with (v1 := Vnullptr).
      * eapply eval_Ecast; [constructor|reflexivity].
      * reflexivity.
      * constructor.
  - exact Function.
  - reflexivity.
Qed.

Definition installed_signal_regs te := PTree.set _t'3 (Vint Int.zero) (PTree.set _t'4 (Vint Int.zero) te).

Theorem main_sigaction_reply_continues program le te m :
  ClightStackInit.ordinary_steps (globalenv program) (action_return le te m)
    (main_after_signal le (installed_signal_regs te) m).
Proof.
  unfold action_return, install_tail, main_after_signal, installed_signal_regs, signal_tail.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Ecast; [apply zero_is_not_failed, PTree.gss | reflexivity]).
  skip. unfold test_signal.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]).
  skip. apply done.
Qed.

(* These libc requests occur in the startup phase after the input stream has
   been closed. Classifying the caller's actual request excludes the other
   projections in the Linux external union. *)
Definition startup_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      existsb (String.eqb name) ["sigemptyset"%string; "sigaction"%string; "open"%string;
        "fstat"%string; "ftruncate"%string; "close"%string]
  | _ => false
  end.

Definition startup_or_mmap_call st :=
  startup_call st || match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ => String.eqb name "mmap"%string
  | _ => false
  end.

Local Lemma startup_call_with_mem st m : startup_or_mmap_call (with_mem st m) = startup_or_mmap_call st.
Proof. now destruct st. Qed.

Local Ltac identify_startup_request Caller :=
  match goal with
  | Found : current_process ?s ?pid = Some ?p, RunningAt : life ?p = Running ?st |- _ =>
      let Site := fresh "Site" in
      pose proof (Caller _ _ Found RunningAt) as Site;
      first [discriminate Site | match goal with
      | Reply : context [with_mem st ?memory] |- _ =>
          rewrite <- (startup_call_with_mem st memory) in Site; revert Site
      end]
  end.

Theorem linux_external_at_startup_or_mmap points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> startup_or_mmap_call st = true) ->
  input_stream (libc s) = None -> mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionSignalSetup.scheduled_signal_setup pid reply s s' \/
  ProductionOutputFile.output_management program pid reply s s'.
Proof.
  intros Caller Closed Unmapped.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. identify_startup_request Caller.
    match goal with Reply : ProductionDiagnostics.diagnostic_reply _ _ _ _ _ _ _ |- _ =>
      inversion Reply; discriminate
    end.
  - inversion Unmap; subst; congruence.
  - inversion Kill; subst. identify_startup_request Caller.
    match goal with Reply : ProductionKill.kill_reply _ _ _ _ _ _ _ _ |- _ => inversion Reply; discriminate end.
  - now left.
  - inversion Libc; subst. identify_startup_request Caller.
    match goal with Reply : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ => inversion Reply; subst end.
    + match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free; discriminate end.
    + match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
        inversion Report; subst; destruct label; discriminate
      end.
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt; subst; discriminate end.
  - now right.
  - inversion Input; subst; try congruence; identify_startup_request Caller.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active. rewrite Closed in Active.
    destruct (diagnostics (libc before)) as [log|]; [|discriminate Active].
    injection Active as <-. inversion Step; subst.
    match goal with Run : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion Run; subst end.
    + discriminate Class.
    + cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
      unfold current_process in Caller.
      match goal with At : PTree.get _ (processes _) = Some ?p, Live : life ?p = Running _ |- _ =>
        let Site := fresh "Site" in pose proof (Caller _ _ At Live) as Site; discriminate Site
      end.
    + cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
      destruct kind; unfold current_process in Caller;
        match goal with At : PTree.get _ (processes _) = Some ?p, Live : life ?p = Running _ |- _ =>
          let Site := fresh "Site" in pose proof (Caller _ _ At Live) as Site; discriminate Site
        end.
  - contradiction.
Qed.

Theorem linux_external_at_startup_call points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> startup_call st = true) ->
  input_stream (libc s) = None -> mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionSignalSetup.scheduled_signal_setup pid reply s s' \/
  ProductionOutputFile.output_management program pid reply s s'.
Proof.
  intros Caller. apply linux_external_at_startup_or_mmap.
  intros p st Found Live. unfold startup_or_mmap_call. now rewrite (Caller p st Found Live).
Qed.

Theorem startup_call_kernel_unsupported ge st : startup_call st = true -> kernel_unsupported ge st.
Proof.
  destruct st as [|[|ef args ret cc] operands k m|]; try discriminate.
  destruct ef; try discriminate.
  cbn [startup_call existsb]. intro Known.
  repeat rewrite orb_true_iff in Known. repeat rewrite String.eqb_eq in Known.
  destruct Known as [-> | [-> | [-> | [-> | [-> | [-> | Impossible]]]]]]; try discriminate Impossible.
  all: split; [intros pid p w kind status after Run; inversion Run; subst; contradiction |
    intros now req Step; inversion Step].
Qed.

Local Lemma root_call_present call ep st s :
  single_root call ep st s -> current_process s (root_pid call) = Some (process None ep (Running st)).
Proof. intro Root. unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. Qed.

Local Lemma root_without_view call ep st s : single_root call ep st s -> visible_mapping s (Some (root_pid call)) = None.
Proof. intro Root. unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Root). now destruct (uses_shared_view s _). Qed.

Local Lemma signal_external_enabled points program call ep ef args ret cc operands k m s after configured :
  let request := Callstate (External ef args ret cc) operands k m in
  single_root call ep request s ->
  ProductionSignalSetup.signal_setup_reply (process None ep (Running request)) (sigchld_configured s)
    request ExternalOK after configured ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  cbn zeta. intros Root Reply.
  pose proof (root_call_present _ _ _ _ Root) as Present.
  pose proof (root_without_view _ _ _ _ Root) as NoView.
  set (pid := root_pid call) in *. set (p := process None ep (Running (Callstate (External ef args ret cc) operands k m))) in *.
  set (returned := ProductionSignalSetup.after_signal_setup s pid p after None configured).
  exists (ExternalEvent pid ExternalOK), returned. split; [reflexivity|].
  eapply ProductionExternal; [exact Present|reflexivity| |reflexivity|].
  - rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
      ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
      ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
      ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup external_call].
    do 3 right. left. unfold returned.
    eapply ProductionSignalSetup.ScheduleSignalSetup; [|exact Present|reflexivity| | |].
    + unfold pid. now rewrite (root_invocation _ _ _ _ Root).
    + rewrite NoView. reflexivity.
    + exact Reply.
    + rewrite NoView. reflexivity.
Qed.

Local Lemma signal_returns_in_root call ep st s after configured :
  single_root call ep st s ->
  single_root call ep after
    (ProductionSignalSetup.after_signal_setup s (root_pid call) (process None ep (Running st)) after None configured).
Proof.
  intros [Invocation Processes View Timer Output Attached Ledger].
  unfold ProductionSignalSetup.after_signal_setup, merge_runtime. rewrite Attached.
  constructor; cbn [launch host_of runtime timed_process_host pending_sleeps active_output root_mapping_detached acquired_resources];
    try assumption; try reflexivity.
  change (PTree.set (root_pid call) (process None ep (Running after)) (processes (host_of s)) =
    PTree.set (root_pid call) (process None ep (Running after)) (PTree.empty _)).
  now rewrite Processes, PTree.set2.
Qed.

Local Lemma fair_signal_external points program call run ep name signature args ret cc operands k m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := Callstate (External (EF_external name signature) args ret cc) operands k m in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  startup_call request = true -> input_stream (libc (at_state run n)) = None ->
  single_root call ep request (at_state run n) ->
  (forall s, single_root call ep request s -> pid_enabled program ext (root_pid call) s) ->
  (forall s p memory reply after configured,
    ProductionSignalSetup.signal_setup_reply p (sigchld_configured s) (with_mem request memory) reply after configured ->
    reply = ExternalOK) ->
  (forall s p memory reply after effects,
    ProductionOutputFile.output_reply program s (root_pid call) p (with_mem request memory) reply after effects -> False) ->
  exists j after configured,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    ProductionSignalSetup.signal_setup_reply (process None ep (Running request)) (sigchld_configured (at_state run j))
      request ExternalOK after configured /\
    single_root call ep after (at_state run (S j)) /\ sigchld_configured (at_state run (S j)) = configured /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\
    libc (at_state run (S j)) = libc (at_state run n) /\
    acquired_resources (at_state run (S j)) = acquired_resources (at_state run n) /\
    output_handle (at_state run (S j)) = output_handle (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fairly Name Closed Root Enabled SignalOK NotOutput.
  set (request := Callstate (External (EF_external name signature) args ret cc) operands k m) in *.
  set (ClosedAt := fun s => input_stream (libc s) = None).
  assert (Preserve : forall s s', ClosedAt s -> single_root_resources s s' -> ClosedAt s').
  { intros s s' H (_ & _ & Same & _). unfold ClosedAt in *. now rewrite Same. }
  assert (Ready : forall s, single_root call ep request s -> ClosedAt s ->
      pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s)
    by (intros s Here _; exact (Enabled s Here)).
  pose proof (startup_call_kernel_unsupported (globalenv program) request Name) as NoKernel.
  destruct (fair_single_root_external_reply program (ProductionDiagnostics.linux_integration points) call run
    ep (EF_external name signature) args ret cc operands k m n ClosedAt Linked Exec Fairly NoKernel Preserve Ready Root Closed)
    as (j & reply & Later & Here & Closed' & Frame & Action & External).
  pose proof (root_call_present call ep request (at_state run j) Here) as Present.
  assert (Actual : forall p st, current_process (at_state run j) (root_pid call) = Some p -> life p = Running st -> st = request).
  { intros p st Found Live. rewrite Present in Found. injection Found as <-. now injection Live. }
  destruct (linux_external_at_startup_call _ _ _ _ _ _
    ltac:(intros p st Found Live; now rewrite (Actual p st Found Live)) Closed' (root_no_mapping _ _ _ _ Here) External)
    as [Signal|Output].
  2: { destruct Output as [s pid reply p st imported after view effects Found Live Sync Call Exported].
       rewrite (Actual _ _ Found Live) in Call. exact (False_rect _ (NotOutput _ _ _ _ _ _ Call)). }
  inversion Signal as [s pid p st imported code after view configured Owner Found Live Sync Call Exported]; subst.
  assert (p = process None ep (Running request)) as -> by now rewrite Present in Found; injection Found.
  rewrite (Actual _ _ Found Live) in Sync, Call.
  assert (reply = ExternalOK) as -> by (eapply SignalOK; exact Call).
  pose proof (root_without_view _ _ _ _ Here) as NoView. rewrite NoView in Sync, Exported.
  cbn [import_shared state_mem] in Sync. injection Sync as <-. change (with_mem request m) with request in Call.
  cbn [export_shared] in Exported. injection Exported as <-.
  exists j, after, configured. split; [exact Later|]. split; [exact Action|]. split; [exact Call|].
  match goal with Updated : ProductionSignalSetup.after_signal_setup _ _ _ _ _ _ = at_state run (S j) |- _ =>
    rewrite <- Updated
  end.
  split; [now apply signal_returns_in_root|].
  destruct Frame as (Input & Output & Libc & Ledger & Handle & _).
  exact (conj eq_refl (conj Input (conj Output (conj Libc (conj Ledger Handle))))).
Qed.

Theorem fair_main_signal_setup points program call run ep le te before m b n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep (ProductionMainAccept.main_after_read_success le te m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> ClightStackInit.stack_blocks_disjoint le ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _action le = Some (b, action_type) -> ~ Mem.valid_block before b ->
  Mem.range_perm m b 0 152 Cur Freeable ->
  exists mask_event install_event finish regs ready,
    (n <= mask_event)%nat /\ (mask_event < install_event)%nat /\ (install_event < finish)%nat /\
    action_at run mask_event = Some (ExternalEvent (root_pid call) ExternalOK) /\
    action_at run install_event = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep (main_after_signal le regs ready) (at_state run finish) /\
    sigchld_configured (at_state run finish) = true /\
    Mem.mem_access ready = Mem.mem_access m /\
    image_frame m ready /\ Mem.unchanged_on (fun peer pos => peer = b -> ~ (0 <= pos < 152)) m ready /\
    (forall id, ClightStackInit.initialization_keeps_temp (globalenv program) signal_stack
      ProductionMainRead.after_read id = true -> id <> _t'1 -> id <> _t'2 -> id <> _t'3 -> id <> _t'4 ->
      PTree.get id regs = PTree.get id te) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    disk_output (at_state run finish) = disk_output (at_state run n) /\
    libc (at_state run finish) = libc (at_state run n) /\
    acquired_resources (at_state run finish) = acquired_resources (at_state run n) /\
    output_handle (at_state run finish) = output_handle (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fairly Root Closed Distinct Layout Slot Fresh Bytes.
  destruct (main_initializes_signal_mask program le te before m b Linked Distinct Layout Slot Fresh Bytes)
    as (regs & initialized & Prefix & SameAccess & ActionBytes & InitImage & InitKeep & Handler & Flags & Temps & _).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix n Root)
    as (mask_at & Later & AtMask & (In1 & Out1 & Lib1 & Acq1 & Handle1 & _)).
  assert (MaskAccess : Mem.valid_access initialized Mint64 b 8 Writable).
  { split; [|exists 1; reflexivity]. intros ofs Range.
    eapply Mem.perm_implies; [apply ActionBytes; change (8 <= ofs < 16) in Range; lia|constructor]. }
  assert (EnabledMask : forall s, single_root call ep (main_mask_request le regs b initialized) s ->
      pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here.
    destruct (ProductionSignalSetup.verified_sigemptyset_initializes_action
      (process None ep (Running (main_mask_request le regs b initialized))) (sigchld_configured s)
      (Kcall (Some _t'2) ProductionMainRead.main_code le regs clear_mask_tail)
      initialized b Ptrofs.zero eq_refl MaskAccess Handler Flags) as (ready & Reply & _).
    eapply signal_external_enabled; [exact Here|exact Reply]. }
  assert (MaskOK : forall s p memory reply after configured,
    ProductionSignalSetup.signal_setup_reply p (sigchld_configured s)
      (with_mem (main_mask_request le regs b initialized) memory) reply after configured -> reply = ExternalOK).
  { intros s p memory reply after configured Reply. inversion Reply; reflexivity. }
  assert (MaskNoOutput : forall s p memory reply after effects,
    ProductionOutputFile.output_reply program s (root_pid call) p
      (with_mem (main_mask_request le regs b initialized) memory) reply after effects -> False).
  { intros s p memory reply after effects Reply. inversion Reply. }
  assert (ClosedAtMask : input_stream (libc (at_state run mask_at)) = None) by (now rewrite Lib1).
  destruct (fair_signal_external points program call run ep "sigemptyset"%string _ _ _ _
    [Vptr b (Ptrofs.repr 8)] _ initialized mask_at Linked Exec Fairly eq_refl ClosedAtMask AtMask
    EnabledMask MaskOK MaskNoOutput) as (mask_event & after_mask & c & WaitMask & MaskAction & MaskReply &
      AtMaskReply & _ & In2 & Out2 & Lib2 & Acq2 & Handle2).
  assert (ClosedMask : exists updated, after_mask = mask_return le regs updated /\
    Mem.store Mint64 initialized b 8 (Vlong Int64.zero) = Some updated).
  { inversion MaskReply; subst. eexists. split; [reflexivity|eassumption]. }
  destruct ClosedMask as (updated & -> & Store).
  assert (Default : ProductionSignalSetup.default_child_action updated b 0).
  { split.
    - erewrite Mem.load_store_other; [exact Handler|exact Store|]. right; left. reflexivity.
    - split.
      + exact (Mem.load_store_same _ _ _ _ _ _ Store).
      + erewrite Mem.load_store_other; [exact Flags|exact Store|]. right; right. vm_compute. discriminate. }
  set (mask_regs := PTree.set _t'2 (Vint Int.zero) regs).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
    (main_mask_reply_requests_sigaction program le regs b updated Linked Layout Slot)
    (S mask_event) AtMaskReply) as (sig_at & LaterSig & AtSignal & (In3 & Out3 & Lib3 & Acq3 & Handle3 & _)).
  assert (EnabledSignal : forall s, single_root call ep (main_action_request le mask_regs b updated) s ->
      pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here. eapply signal_external_enabled; [exact Here|now apply ProductionSignalSetup.InstallChildAction]. }
  assert (SignalOK : forall s p memory reply after configured,
    ProductionSignalSetup.signal_setup_reply p (sigchld_configured s)
      (with_mem (main_action_request le mask_regs b updated) memory) reply after configured -> reply = ExternalOK).
  { intros s p memory reply after configured Reply. inversion Reply; reflexivity. }
  assert (SignalNoOutput : forall s p memory reply after effects,
    ProductionOutputFile.output_reply program s (root_pid call) p
      (with_mem (main_action_request le mask_regs b updated) memory) reply after effects -> False).
  { intros s p memory reply after effects Reply. inversion Reply. }
  assert (ClosedAtSignal : input_stream (libc (at_state run sig_at)) = None) by (now rewrite Lib3, Lib2, Lib1).
  destruct (fair_signal_external points program call run ep "sigaction"%string _ _ _ _
    [int_arg 17; Vptr b Ptrofs.zero; Vnullptr] _ updated sig_at Linked Exec Fairly eq_refl ClosedAtSignal AtSignal
    EnabledSignal SignalOK SignalNoOutput) as (install_event & after_signal_call & configured & WaitSig & SigAction & SigReply &
      AtSigReply & Installed & In4 & Out4 & Lib4 & Acq4 & Handle4).
  assert (InstalledReply : after_signal_call = action_return le mask_regs updated /\ configured = true).
  { inversion SigReply; subst. now split. }
  destruct InstalledReply as (-> & ->).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
    (main_sigaction_reply_continues program le mask_regs updated) (S install_event) AtSigReply)
    as (finish & End & AtFinish & (In5 & Out5 & Lib5 & Acq5 & Handle5 & Sig5 & _)).
  exists mask_event, install_event, finish, (installed_signal_regs mask_regs), updated.
  do 3 (split; [lia|]). refine (conj MaskAction (conj SigAction (conj AtFinish _))).
  rewrite Sig5, Installed. split; [reflexivity|].
  split; [exact (eq_trans (Mem.store_access _ _ _ _ _ _ Store) SameAccess)|]. split.
  { eapply image_join; [exact InitImage|]. eapply image_scalar_store; [exact Store|constructor]. }
  split.
  - eapply Mem.unchanged_on_trans; [exact InitKeep|].
    eapply Mem.store_unchanged_on; [exact Store|]. intros ofs Range Different.
    apply (Different eq_refl). change (8 <= ofs < 16) in Range. lia.
  - split.
    + intros id Kept Read Mask Result Install. unfold installed_signal_regs, mask_regs.
      rewrite !PTree.gso by assumption. rewrite Temps by exact Kept. now rewrite PTree.gso.
    + rewrite In5, In4, In3, In2, In1, Out5, Out4, Out3, Out2, Out1, Lib5, Lib4, Lib3, Lib2, Lib1,
        Acq5, Acq4, Acq3, Acq2, Acq1, Handle5, Handle4, Handle3, Handle2, Handle1.
      repeat split.
Qed.

Definition signal_entry program call conf records run :=
  exists (entry cleared installed finish : nat) (ep : val) (le : env) (te : temp_env)
    (cfg info action : block) (before original : mem) (parsed : juicy_mem) (regs : temp_env) (ready : mem)
    (file : OpenInput) (log : ProcessDiagnostics.DiagnosticStream) (errno : int)
    (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (wb label fmt close_label : block),
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let ids := ConfigReadState.phase_ids phase in
    let gv := ProductionReaderBindings.parser_globals program in
    let keep := ((ProductionTraceStorage.trace_storage ep * ProductionConfigStorage.initial_config_padding cfg) *
      (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))%logic in
    (entry <= cleared)%nat /\ (cleared < installed)%nat /\ (installed < finish)%nat /\
    action_at run cleared = Some (ExternalEvent (root_pid call) ExternalOK) /\
    action_at run installed = Some (ExternalEvent (root_pid call) ExternalOK) /\
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    PTree.get _action le = Some (action, action_type) /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original /\
    ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.main_cleanup_initialized le te original /\
    single_root call ep (main_after_signal le regs ready) (at_state run finish) /\
    sigchld_configured (at_state run finish) = true /\
    Mem.mem_access ready = Mem.mem_access (m_dry parsed) /\
    Mem.unchanged_on (fun peer pos => peer = action -> ~ (0 <= pos < 152)) (m_dry parsed) ready /\
    (forall id, id = _argv \/ id = _output_fd \/ id = _result -> PTree.get id regs = PTree.get id te) /\
    disk_input (at_state run finish) = input_image call /\ disk_output (at_state run finish) = output_image call /\
    input_stream (libc (at_state run finish)) = None /\ output_handle (at_state run finish) = None /\
    allocations (libc (at_state run finish)) = ids /\ ConfigHeapCalls.heap_matches ids parsed /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    (ProcessInputClose.closed_input_at 0 (stream_state file) * (ConfigOwned.heap_ids ids *
      (ConfigNumber.errno_at ep errno * (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) *
        ProductionReaderClose.caller_after_close_resources (Vptr cfg Ptrofs.zero) gv phase None log 1 wb label fmt keep))))%logic (m_phi parsed) /\
    public_inputs program cfg tasks ep ready /\
    ProductionOutputGuard.stat_loads ready info (input_attributes call) /\
    (exists table offset path ofs, ProductionMainRead.output_argument_at call regs table offset path ofs ready /\
      Mem.valid_block before table /\ Mem.valid_block before path /\ (forall pos, ep <> Vptr path pos)) /\
    (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) /\ ProductionReadOpen.input_open_observed call run /\
    ProductionReaderStart.parser_channel program run before ep log.

Theorem startup_installs_sigchld points program call conf records run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> allowed_schedule program ext call run ->
  ProductionMainAccept.startup_entry program call conf records run ->
  signal_entry program call conf records run.
Proof.
  cbn zeta. intros Exec Allowed Read.
  destruct Read as (entry & ep & le & te & cfg & info & before & original & parsed & file & log &
    errno & actors & tasks & wb & label & fmt & close_label & Config & Info & Stack & Distinct & Cleanup &
    Root & In & Out & Closed & Handle & Allocations & Heap & Prefix & Owned & Image & Stat & Argument & ErrBefore).
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & memory & main & fn & argv & err & cell & Link & _)]; exact Link. }
  destruct (linked_main_signal_sites _ Linked) as (_ & ActionType & _ & _ & ActionSize & _).
  destruct (Stack _ _ ActionType) as (action & Slot & Fresh & _).
  set (caller := ProductionReaderStart.main_caller_storage (globalenv program) le original) in *.
  assert (Storage : (caller * TT)%logic (m_phi parsed)).
  { assert (Room : (caller * (TT * TT))%logic = (caller * TT)%logic).
    { f_equal. apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). }
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold ProductionReaderClose.caller_after_close_resources, ProductionReaderClose.caller_config_frame.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (ProductionReaderStart.main_caller_slice_owned _ _ _ _ _ _ _ _ Slot ltac:(discriminate) Storage)
    as (w & Sub & Slice).
  rewrite ActionSize in Slice.
  pose proof (proj1 (InitialMemoryFrame.full_dry_slice_agrees _ _ _ _ _ _ Sub Slice)) as Bytes.
  pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup) as Layout.
  destruct (fair_main_signal_setup points program call run ep le te before (m_dry parsed) action entry
    Linked Exec (proj1 Allowed) Root Closed Distinct Layout Slot Fresh Bytes)
    as (cleared & installed & finish & regs & ready & ClearLater & InstallLater & FinishLater & ClearAction &
      InstallAction & AtFinish & Installed & Access & SetupImage & Frame & Temps & Input & Output & Libc & _ & OutputHandle).
  assert (Registers : forall id, id = _argv \/ id = _output_fd \/ id = _result -> PTree.get id regs = PTree.get id te).
  { intros id Caller. apply Temps; [now apply (main_signal_keeps_caller_temps _ Linked)|..];
      destruct Caller as [-> | [-> | ->]]; discriminate. }
  assert (StatAfter : ProductionOutputGuard.stat_loads ready info (input_attributes call)).
  { assert (Different : info <> action) by (eapply Distinct; [exact Info|exact Slot|discriminate]).
    destruct Stat as (Dev & Inode & Mode). split; [|split].
    all: eapply Mem.load_unchanged_on; [exact Frame|intros i Range Equal _; exact (Different Equal)|eassumption]. }
  assert (ArgumentAfter : exists table offset path ofs,
    ProductionMainRead.output_argument_at call regs table offset path ofs ready /\
    Mem.valid_block before table /\ Mem.valid_block before path /\ (forall pos, ep <> Vptr path pos)).
  { destruct Argument as (table & offset & path & ofs & Arg & TableOld & PathOld & Apart).
    exists table, offset, path, ofs. split; [|exact (conj TableOld (conj PathOld Apart))].
    assert (Saved : ProductionMainRead.output_argument_at call te table offset path ofs ready).
    { eapply ProductionMainRead.output_argument_preserved; [exact Arg|].
      eapply Mem.unchanged_on_implies; [exact Frame|]. intros peer pos [-> | ->] _ Equal _;
        apply Fresh; now rewrite <- Equal. }
    destruct Saved as (Argv & Word & Text). split; [|now split]. rewrite (Registers _ (or_introl eq_refl)). exact Argv. }
  exists entry, cleared, installed, finish, ep, le, te, cfg, info, action, before, original, parsed, regs, ready,
    file, log, errno, actors, tasks, wb, label, fmt, close_label. cbn zeta.
  rewrite Input, Output, Libc, OutputHandle.
  refine (conj ClearLater (conj InstallLater (conj FinishLater (conj ClearAction (conj InstallAction
    (conj Config (conj Info (conj Slot (conj Stack (conj Distinct (conj Cleanup (conj AtFinish
      (conj Installed (conj Access (conj Frame _))))))))))))))).
  exact (conj Registers (conj In (conj Out (conj Closed (conj Handle (conj Allocations (conj Heap (conj Prefix
    (conj Owned (conj (public_inputs_frame _ _ _ _ _ _ Image SetupImage) (conj StatAfter (conj ArgumentAfter ErrBefore)))))))))))).
Qed.

Theorem fair_valid_input_installs_sigchld points program call conf records run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  signal_entry program call conf records run.
Proof.
  cbn zeta. intros Exec Allowed Valid Healthy.
  exact (startup_installs_sigchld points program call conf records run Exec Allowed
    (ProductionMainAccept.fair_valid_input_enters_startup _ _ _ _ _ _ Exec Allowed Valid Healthy)).
Qed.
