From Coq Require Import Bool Lia List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Coqlib Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionConfigImage.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit MainInput MainMapRequest MainMmap Observation ProductionComposition ProductionDiagnostics ProductionMainRead
  ProductionFileOpen ProductionKill ProductionLibc ProductionMainSignal ProductionOutputFile ProductionOutputGuard
  ProcessWritev ProductionReadStat ProductionSignalSetup ProductionUnmap ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Local Definition output_symbol := MainMmap.main_rename _open_output.
Local Definition output_types := [ProductionMainRead.arg_type; tptr MainInput.t_stat].
Local Definition output_path_expr := Ederef (Ebinop Oadd
  (Etempvar _argv ProductionMainRead.argv_type) (Econst_int (Int.repr 2) tint)
  ProductionMainRead.argv_type) ProductionMainRead.arg_type.
Local Definition load_path := Sset _t'29 output_path_expr.
Local Definition output_call := Scall (Some _t'5)
  (Evar output_symbol (Tfunction output_types tint cc_default))
  [Etempvar _t'29 ProductionMainRead.arg_type;
   Eaddrof (Evar _input_info MainInput.t_stat) (tptr MainInput.t_stat)].
Local Definition save_fd := Sset _output_fd (Etempvar _t'5 tint).
Definition after_output := match ProductionMainSignal.after_signal with
  | Ssequence _ rest => rest
  | _ => Sskip
  end.

Definition main_output_cont le te := Kcall (Some _t'5) ProductionMainRead.main_code le te
  (Kseq save_fd (Kseq after_output (Kseq ProductionMainRead.main_tail Kstop))).

Definition main_output_request le te path info m :=
  Callstate (Internal ProductionOutputGuard.output_code) [path; Vptr info Ptrofs.zero]
    (main_output_cont le (PTree.set _t'29 path te)) m.

Theorem linked_main_output_site program :
  ProgramLink.linked = Some program ->
  ProductionMainSignal.after_signal = Ssequence (Ssequence (Ssequence load_path output_call) save_fd) after_output /\
  PTree.get output_symbol ProductionMainRead.main_types = None /\
  PTree.get output_symbol (prog_defmap program) = Some (Gfun (Internal ProductionOutputGuard.output_code)).
Proof.
  assert (Checked : match ProgramLink.linked with
    | Some p =>
        ProductionMainSignal.after_signal = Ssequence (Ssequence (Ssequence load_path output_call) save_fd) after_output /\
        PTree.get output_symbol ProductionMainRead.main_types = None /\
        PTree.get output_symbol (prog_defmap p) = Some (Gfun (Internal ProductionOutputGuard.output_code))
    | None => False end).
  { vm_compute. repeat split; reflexivity. }
  now intros Linked; rewrite Linked in Checked.
Qed.

Local Definition open_types := [ProductionMainRead.arg_type; tint].
Local Definition open_function : Clight.fundef := External (EF_external "open"%string
  (mksignature [AST.Xptr; AST.Xint] AST.Xint ProductionOutputFile.open_cc))
  open_types tint ProductionOutputFile.open_cc.
Local Definition flags_expr := Ebinop Oor
  (Ebinop Oor (Ebinop Oor (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 64) tint) tint)
    (Econst_int (Int.repr 2048) tint) tint) (Econst_int (Int.repr 524288) tint) tint.
Local Definition open_call := Scall (Some _t'1)
  (Evar _open (Tfunction open_types tint ProductionOutputFile.open_cc))
  [Etempvar _path ProductionMainRead.arg_type; flags_expr; Econst_int (Int.repr 438) tint].
Local Definition save_open_fd := Sset _fd (Etempvar _t'1 tint).
Local Definition after_open := match fn_body ProductionOutputGuard.output_code with
  | Ssequence _ rest => rest
  | _ => Sskip
  end.
Definition open_cont le te k := Kcall (Some _t'1) ProductionOutputGuard.output_code le te
  (Kseq save_open_fd (Kseq after_open k)).

Definition output_env info := PTree.set _info (info, MainInput.t_stat) empty_env.
Local Definition output_regs path info := PTree.set _input_info (Vptr info Ptrofs.zero)
  (PTree.set _path path (create_undef_temps (fn_temps ProductionOutputGuard.output_code))).

Theorem linked_open_output_entry program :
  ProgramLink.linked = Some program ->
  fn_body ProductionOutputGuard.output_code = Ssequence (Ssequence open_call save_open_fd) after_open /\
  PTree.get _open (prog_defmap program) = Some (Gfun open_function) /\
  @Ctypes.sizeof (globalenv program) MainInput.t_stat = 128.
Proof.
  assert (Checked : match ProgramLink.linked with
    | Some p => fn_body ProductionOutputGuard.output_code = Ssequence (Ssequence open_call save_open_fd) after_open /\
        PTree.get _open (prog_defmap p) = Some (Gfun open_function) /\
        @Ctypes.sizeof (globalenv p) MainInput.t_stat = 128
    | None => False end).
  { vm_compute. repeat split; reflexivity. }
  now intros Linked; rewrite Linked in Checked.
Qed.

Local Lemma output_function_entry (ge : genv) path info m allocated slot :
  @Ctypes.sizeof ge MainInput.t_stat = 128 -> Mem.alloc m 0 128 = (allocated, slot) ->
  function_entry2 ge ProductionOutputGuard.output_code [path; Vptr info Ptrofs.zero] m
    (output_env slot) (output_regs path info) allocated.
Proof.
  intros Size Alloc. apply function_entry2_intro.
  - repeat (apply list_norepet_cons; [simpl; intuition discriminate|]). apply list_norepet_nil.
  - repeat (apply list_norepet_cons; [simpl; intuition discriminate|]). apply list_norepet_nil.
  - vm_compute. intros x y Var Param Same. subst y. intuition congruence.
  - change (alloc_variables ge empty_env m [(_info, MainInput.t_stat)] (output_env slot) allocated).
    eapply alloc_variables_cons with (m1 := allocated) (b1 := slot).
    + now rewrite Size.
    + constructor.
  - reflexivity.
Qed.

Local Lemma output_open_flags_evaluates ge le te m :
  eval_expr ge le te m flags_expr (Vint ProductionOutputFile.output_open_flags).
Proof.
  unfold flags_expr. eapply eval_Ebinop with (v1 := Vint (Int.repr 2113)) (v2 := Vint (Int.repr 524288)).
  - eapply eval_Ebinop with (v1 := Vint (Int.repr 65)) (v2 := Vint (Int.repr 2048)).
    + eapply eval_Ebinop with (v1 := Vint (Int.repr 1)) (v2 := Vint (Int.repr 64)); constructor || reflexivity.
    + constructor.
    + reflexivity.
  - constructor.
  - reflexivity.
Qed.

Theorem open_output_requests_open program path ofs info k m :
  ProgramLink.linked = Some program ->
  exists slot le te ready,
    clos_refl_trans_1n _ (local_kernel_step (globalenv program))
      (Callstate (Internal ProductionOutputGuard.output_code) [Vptr path ofs; Vptr info Ptrofs.zero] k m)
      (ProductionOutputFile.open_request (Vptr path ofs) (open_cont le te k) ready) /\
    le = output_env slot /\
    PTree.get _input_info te = Some (Vptr info Ptrofs.zero) /\
    PTree.get _path te = Some (Vptr path ofs) /\
    Mem.alloc m 0 128 = (ready, slot).
Proof.
  intro Linked. destruct (linked_open_output_entry _ Linked) as (Body & Binding & Size).
  destruct (Mem.alloc m 0 128) as (ready & slot) eqn:Alloc.
  set (le := output_env slot). set (te := output_regs (Vptr path ofs) info).
  assert (RootPath : te ! _path = Some (Vptr path ofs)) by reflexivity.
  assert (Global : le ! _open = None) by reflexivity.
  destruct (ProductionMainSignal.linked_function_value program le te ready _open open_types tint
    ProductionOutputFile.open_cc _ Global Binding) as (b & Expr & Function).
  exists slot, le, te, ready. split.
  2: exact (conj eq_refl (conj eq_refl (conj RootPath eq_refl))).
  assert (Ordinary : forall from to, ClightLocal.ordinary_step (globalenv program) from to ->
    local_kernel_step (globalenv program) from to).
  { intros from to Step. pose proof (ClightLocal.ordinary_step_has_local_source _ _ _ Step) as Local.
    split; [exact Local|].
    intros pid p w. exact (ReduceC clight_internal_step (globalenv program) pid p w from to Local Step). }
  pose proof (output_function_entry (globalenv program) (Vptr path ofs) info m ready slot Size Alloc) as Enter.
  eapply next; [exact (Ordinary _ _ (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Enter))|].
  rewrite Body. do 2 (eapply next; [apply Ordinary, ClightLocal.step_seq|]).
  eapply next; [|apply done]. unfold open_call, ProductionOutputFile.open_request, open_cont, open_function.
  split; [exact I|]. intros pid p w.
  eapply ReduceVararg with (ptr := Vptr b Ptrofs.zero) (fixed := open_types)
    (rty := tint) (cc := ProductionOutputFile.open_cc).
  - reflexivity.
  - reflexivity.
  - cbn. lia.
  - exact Expr.
  - exact Function.
  - eapply eval_Econs with (v1 := Vptr path ofs); [now apply eval_Etempvar|reflexivity|].
    eapply eval_Econs with (v1 := Vint ProductionOutputFile.output_open_flags);
      [apply output_open_flags_evaluates|reflexivity|].
    eapply eval_Econs with (v1 := Vint (Int.repr 438)); [constructor|reflexivity|constructor].
Qed.

Theorem main_after_signal_calls_open_output program call le te table offset path ofs info m :
  ProgramLink.linked = Some program ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  ProductionMainRead.output_argument_at call te table offset path ofs m ->
  ClightStackInit.ordinary_steps (globalenv program) (ProductionMainSignal.main_after_signal le te m)
    (main_output_request le te (Vptr path ofs) info m).
Proof.
  intros Linked Layout Slot (Argv & Word & _).
  destruct (linked_main_output_site _ Linked) as (Site & NoLocal & Binding).
  pose proof (ProductionMainSignal.main_global_slot _ _ Layout NoLocal) as Global.
  set (regs := PTree.set _t'29 (Vptr path ofs) te).
  destruct (ProductionMainSignal.linked_function_value program le regs m output_symbol output_types tint cc_default
    _ Global Binding) as (f & Expr & Function).
  unfold ProductionMainSignal.main_after_signal. rewrite Site.
  do 3 (eapply next; [apply ClightLocal.step_seq|]).
  eapply next.
  { unfold load_path. apply ClightLocal.step_set.
    eapply eval_Elvalue with (loc := table) (ofs := Ptrofs.add offset (Ptrofs.repr 16)) (bf := Full).
    - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr table offset) (v2 := Vint (Int.repr 2)).
      + now apply eval_Etempvar.
      + constructor.
      + reflexivity.
    - eapply deref_loc_value with (chunk := Mptr); [reflexivity|exact Word]. }
  eapply next; [apply ClightLocal.step_skip_seq|].
  eapply next; [|apply done]. unfold output_call, main_output_request, main_output_cont.
  eapply ClightLocal.step_call with (vf := Vptr f Ptrofs.zero) (tyargs := output_types)
    (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Expr.
  - eapply eval_Econs with (v1 := Vptr path ofs); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := Vptr info Ptrofs.zero); [apply eval_Eaddrof, eval_Evar_local; exact Slot|reflexivity|constructor].
  - exact Function.
  - reflexivity.
Qed.

Theorem fair_main_calls_open_output points program call run ep le te table offset path ofs info m n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep (ProductionMainSignal.main_after_signal le te m) (at_state run n) ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  ProductionMainRead.output_argument_at call te table offset path ofs m ->
  exists j, (n <= j)%nat /\
    single_root call ep (main_output_request le te (Vptr path ofs) info m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  cbn zeta. intros Linked Exec Fair Root Layout Slot Arg.
  eapply fair_single_root_follows_ordinary_steps; [exact Linked|exact Exec|exact Fair| |exact Root].
  eapply main_after_signal_calls_open_output; eassumption.
Qed.

Theorem fair_open_output_requests_open points program call run ep path ofs info k m n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep
    (Callstate (Internal ProductionOutputGuard.output_code) [Vptr path ofs; Vptr info Ptrofs.zero] k m) (at_state run n) ->
  exists j slot le te ready, (n <= j)%nat /\
    single_root call ep (ProductionOutputFile.open_request (Vptr path ofs) (open_cont le te k) ready) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    le = output_env slot /\
    PTree.get _input_info te = Some (Vptr info Ptrofs.zero) /\
    PTree.get _path te = Some (Vptr path ofs) /\
    Mem.alloc m 0 128 = (ready, slot).
Proof.
  cbn zeta. intros Linked Exec Fair Root.
  destruct (open_output_requests_open program path ofs info k m Linked)
    as (slot & le & te & ready & Path & Own & Input & Out & Alloc).
  destruct (fair_single_root_follows_local_kernel_steps _ _ _ _ _ _ _ Linked Exec Fair Path n Root)
    as (j & Later & At & Frame).
  exists j, slot, le, te, ready. exact (conj Later (conj At (conj Frame (conj Own (conj Input (conj Out Alloc)))))).
Qed.

Section OutputManagement.
Context {detached : bool} {writer : option ProcessWritev.OutputFile}.

Local Lemma output_management_enabled ledger points program call ep name sg args ret cc operands k m s reply returned effects :
  let request := syscall name sg args ret cc operands k m in
  let p := process None ep (Running request) in
  single_root_at detached ledger writer call ep request s ->
  ProductionOutputFile.output_reply program s (root_pid call) p request reply returned effects ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  cbn zeta. intros Root Reply.
  set (pid := root_pid call). set (request := syscall name sg args ret cc operands k m) in *.
  set (p := process None ep (Running request)) in *.
  assert (Present : current_process s pid = Some p).
  { unfold current_process, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Visible : visible_mapping s (Some pid) = None).
  { unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Root). now destruct (uses_shared_view s (Some pid)). }
  exists (ExternalEvent pid reply), (ProductionOutputFile.publish_output s pid p returned None effects).
  split; [reflexivity|].
  eapply ProductionExternal; [exact Present|reflexivity| |reflexivity|].
  - rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
      ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap ProductionKill.integrate_kill_signal_libc_files
      ProductionKill.integrate_kill ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
      ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
      ProductionOutputFile.integrate_output_management external_call].
    do 5 right. left. eapply ProductionOutputFile.OutputManagement.
    + exact Present.
    + reflexivity.
    + now rewrite Visible.
    + exact Reply.
    + now rewrite Visible.
Qed.

Theorem fair_output_management_reply ledger points program call run ep name sg args ret cc operands k m n
    (P : ProductionState -> Prop) :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := syscall name sg args ret cc operands k m in
  let p := process None ep (Running request) in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  In name ["open"%string; "fstat"%string; "ftruncate"%string; "close"%string] ->
  (forall s s', P s -> single_root_resources s s' -> P s') ->
  (forall s, single_root_at detached ledger writer call ep request s -> P s ->
    exists code next effects, ProductionOutputFile.output_reply program s (root_pid call) p request code next effects) ->
  single_root_at detached ledger writer call ep request (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> P (at_state run n) ->
  exists j reply next effects,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    single_root_at detached ledger writer call ep request (at_state run j) /\ P (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    ProductionOutputFile.output_reply program (at_state run j) (root_pid call) p request reply next effects /\
    at_state run (S j) = ProductionOutputFile.publish_output (at_state run j) (root_pid call) p next None effects.
Proof.
  cbn zeta. intros Linked Exec Fair Name Preserve Possible Root Closed Ready.
  set (request := syscall name sg args ret cc operands k m) in *.
  set (Q := fun s => input_stream (libc s) = None /\ P s).
  assert (Startup : ProductionMainSignal.startup_call request = true).
  { destruct Name as [<- | [<- | [<- | [<- | []]]]]; reflexivity. }
  assert (Stable : forall s s', Q s -> single_root_resources s s' -> Q s').
  { intros s s' [Stream Local] Frame. split.
    - destruct Frame as (_ & _ & Libc & _). now rewrite Libc.
    - exact (Preserve _ _ Local Frame). }
  assert (Enabled : forall s, single_root_at detached ledger writer call ep request s -> Q s ->
    pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Only [_ Local].
    destruct (Possible _ Only Local) as (code & returned & effects & Reply).
    exact (output_management_enabled ledger points program call ep name sg args ret cc operands k m s code returned effects Only Reply). }
  pose proof (ProductionMainSignal.startup_call_kernel_unsupported (globalenv program) request Startup) as NoKernel.
  assert (NoWrite : no_writev_request request).
  { destruct Name as [<- | [<- | [<- | [<- | []]]]]; intro Bad; discriminate Bad. }
  destruct (fair_single_root_external_reply_writer program (ProductionDiagnostics.linux_integration points) call run ep
    (EF_external name sg) args ret cc operands k m n Q Linked Exec Fair (or_intror NoWrite) NoKernel Stable Enabled Root (conj Closed Ready))
    as (j & reply & Later & Here & [Closed' Ready'] & Frame & Event & External).
  change (single_root_at detached ledger writer call ep request (at_state run j)) in Here.
  assert (Present : current_process (at_state run j) (root_pid call) = Some (process None ep (Running request))).
  { unfold current_process. rewrite (root_processes _ _ _ _ Here). apply PTree.gss. }
  assert (Actual : forall p st, current_process (at_state run j) (root_pid call) = Some p -> life p = Running st -> st = request).
  { intros p st Found Live. rewrite Present in Found. injection Found as <-. now injection Live. }
  destruct (ProductionMainSignal.linux_external_at_startup_call _ _ _ _ _ _
    ltac:(intros p st Found Live; rewrite (Actual p st Found Live); exact Startup) Closed'
      (root_no_mapping _ _ _ _ Here) External) as [Signal | Output].
  - inversion Signal as [s pid p st mem r after view configured Owner Found Live Imported Reply Exported]; subst.
    rewrite (Actual _ _ Found Live) in Reply.
    unfold request, syscall in Reply.
    inversion Reply; subst; simpl in Name; intuition discriminate.
  - inversion Output as [s pid reply' p st imported returned view effects Found Live Imported Reply Exported];
      subst s pid reply'.
    assert (p = process None ep (Running request)) as -> by (rewrite Present in Found; congruence).
    rewrite (Actual _ _ Found Live) in Imported, Reply.
    assert (Visible : visible_mapping (at_state run j) (Some (root_pid call)) = None).
    { unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Here). now destruct (uses_shared_view _ _). }
    rewrite Visible in Imported, Exported. cbn [import_shared state_mem] in Imported.
    change (Some m = Some imported) in Imported. injection Imported as <-.
    change (with_mem request m) with request in Reply.
    cbn [export_shared] in Exported. injection Exported as <-.
    exists j, reply, returned, effects.
    refine (conj Later (conj Event (conj Here (conj Ready' (conj Frame (conj Reply _)))))).
    symmetry. assumption.
Qed.

End OutputManagement.

Theorem fair_output_open_reply points program call run ep path k m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := ProductionOutputFile.open_request path k m in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep request (at_state run n) -> input_stream (libc (at_state run n)) = None ->
  output_handle (at_state run n) = None -> c_string_at m path (output_path call) ->
  exists j reply next effects,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    single_root call ep request (at_state run j) /\ single_root_resources (at_state run n) (at_state run j) /\
    ProductionOutputFile.output_reply program (at_state run j) (root_pid call) (process None ep (Running request))
      request reply next effects /\
    at_state run (S j) = ProductionOutputFile.publish_output (at_state run j) (root_pid call)
      (process None ep (Running request)) next None effects.
Proof.
  cbn zeta. intros Linked Exec Fair Root Closed Handle Text.
  set (P := fun s => output_handle s = None).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' Before (_ & _ & _ & _ & Handle' & _). unfold P in *. now rewrite Handle'. }
  assert (Possible : forall s, single_root call ep (ProductionOutputFile.open_request path k m) s -> P s ->
    exists reply next effects, ProductionOutputFile.output_reply program s (root_pid call)
      (process None ep (Running (ProductionOutputFile.open_request path k m)))
      (ProductionOutputFile.open_request path k m) reply next effects).
  { intros s Only Unopened.
    exists ExternalOK, (Returnstate (Vint Int.zero) k m), (ProductionOutputFile.acquire_output s (root_pid call) Int.zero).
    apply ProductionOutputFile.OutputOpenSuccess with (err := None).
    - exact Unopened.
    - now rewrite (root_invocation _ _ _ _ Only).
    - reflexivity.
    - now split. }
  destruct (fair_output_management_reply input_phase_ledger points program call run ep "open"%string
    (mksignature [AST.Xptr; AST.Xint] AST.Xint ProductionOutputFile.open_cc) open_types tint ProductionOutputFile.open_cc
    [path; Vint ProductionOutputFile.output_open_flags; int_arg 438] k m n P Linked Exec Fair
    (or_introl eq_refl) Preserve Possible Root Closed Handle)
    as (j & reply & next & effects & Later & Event & Here & _ & Frame & Reply & Returned).
  exists j, reply, next, effects. exact (conj Later (conj Event (conj Here (conj Frame (conj Reply Returned))))).
Qed.

Definition output_phase_ledger ledger := forall r, In r ledger -> ~ Observation.is_child_or_ipc r.
Notation output_root := (single_root_with output_phase_ledger).

Local Lemma published_output_keeps_root {prior_writer} prior ledger call ep request s next effects :
  single_root_with_writer prior prior_writer call ep request s ->
  ledger (acquired_resources s ++ ProductionOutputFile.output_acquisitions effects) ->
  single_root_with_writer ledger (ProductionOutputFile.changed_writer effects) call ep next
    (ProductionOutputFile.publish_output s (root_pid call) (process None ep (Running request)) next None effects).
Proof.
  intros Root Resources. unfold ProductionOutputFile.publish_output, merge_runtime.
  rewrite (root_not_detached _ _ _ _ Root). constructor.
  - exact (root_invocation _ _ _ _ Root).
  - change (PTree.set (root_pid call) (process None ep (Running next)) (processes (host_of s)) =
      PTree.set (root_pid call) (process None ep (Running next)) (PTree.empty _)).
    now rewrite (root_processes _ _ _ _ Root), PTree.set2.
  - reflexivity.
  - exact (root_no_timer _ _ _ _ Root).
  - reflexivity.
  - reflexivity.
  - exact Resources.
Qed.

Local Lemma open_publishes_descriptor call ep request s fd next :
  single_root call ep request s ->
  output_root call ep next (ProductionOutputFile.publish_output s (root_pid call)
    (process None ep (Running request)) next None (ProductionOutputFile.acquire_output s (root_pid call) fd)).
Proof.
  intros Root. apply (published_output_keeps_root input_phase_ledger output_phase_ledger call ep request s next
    (ProductionOutputFile.acquire_output s (root_pid call) fd) Root).
  intros r Member. apply in_app_or in Member as [Previous | [New | []]].
  - exact (input_phase_no_ipc _ (root_input_ledger _ _ _ _ Root) r Previous).
  - subst r. intros [Bad | [Bad | Bad]]; discriminate Bad.
Qed.

Local Definition minus_one := Eunop Oneg (Econst_int (Int.repr 1) tint) tint.
Local Definition failed_fd id := Ebinop Oeq (Etempvar id tint) minus_one tint.
Local Definition check_open := Sifthenelse (failed_fd _fd)
  (Ssequence
    (Scall None (Evar _perror (Tfunction [MainInput.path_type] tvoid cc_default)) [Etempvar _path MainInput.path_type])
    (Sreturn (Some minus_one))) Sskip.
Local Definition stat_types := [tint; tptr MainInput.t_stat].
Local Definition stat_call := Scall (Some _t'4)
  (Evar _fstat (Tfunction stat_types tint cc_default))
  [Etempvar _fd tint; Eaddrof (Evar _info MainInput.t_stat) (tptr MainInput.t_stat)].
Local Definition stat_error := Scall None (Evar _perror (Tfunction [MainInput.path_type] tvoid cc_default))
  [Evar (MainMmap.main_rename ___stringlit_7) (tarray tuchar 12)].
Local Definition check_stat := Sifthenelse (failed_fd _t'4) stat_error ProductionOutputGuard.stat_success.
Definition output_after_stat := Kseq ProductionOutputGuard.after_stat.
Definition output_stat_cont le te k := Kcall (Some _t'4) ProductionOutputGuard.output_code le te
  (Kseq check_stat (output_after_stat k)).

Local Lemma linked_output_stat_sites program : ProgramLink.linked = Some program ->
  after_open = Ssequence check_open (Ssequence (Ssequence stat_call check_stat) ProductionOutputGuard.after_stat) /\
  PTree.get _fstat (prog_defmap program) = Some (Gfun ProductionReadStat.stat_external).
Proof.
  intro Linked. destruct ProductionReadStat.generated_read_stat_sites as [_ Sites].
  rewrite Linked in Sites. split; [vm_compute; reflexivity | exact (proj1 (proj2 Sites))].
Qed.

Local Lemma eval_failed_fd ge le te m id fd :
  PTree.get id te = Some (Vint fd) ->
  eval_expr ge le te m (failed_fd id) (Val.of_bool (Int.eq fd Int.mone)).
Proof.
  intro Found. unfold failed_fd, minus_one.
  eapply eval_Ebinop with (v1 := Vint fd) (v2 := Vint Int.mone).
  - now apply eval_Etempvar.
  - eapply eval_Eunop with (v1 := Vint Int.one); [constructor|reflexivity].
  - reflexivity.
Qed.

Local Ltac advance proof := eapply next; [proof|].
Local Ltac sequence := advance ltac:(apply ClightLocal.step_seq).
Local Ltac skip_sequence := advance ltac:(apply ClightLocal.step_skip_seq).

Definition opened_output_regs te fd := PTree.set _fd (Vint fd) (PTree.set _t'1 (Vint fd) te).

Theorem open_success_requests_stat program le te k m slot fd :
  ProgramLink.linked = Some program ->
  PTree.get _info le = Some (slot, MainInput.t_stat) -> PTree.get _fstat le = None ->
  (0 <= Int.signed fd)%Z ->
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate (Vint fd) (open_cont le te k) m)
    (ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) (output_stat_cont le (opened_output_regs te fd) k) m).
Proof.
  intros Linked Slot Global Nonnegative.
  destruct (linked_output_stat_sites _ Linked) as [Site Binding].
  assert (Nonfailure : Int.eq fd Int.mone = false).
  { apply Int.eq_false. intro Equal. subst fd. change (0 <= -1) in Nonnegative. lia. }
  unfold open_cont. advance ltac:(apply ClightLocal.step_returnstate).
  skip_sequence. unfold save_open_fd.
  advance ltac:(eapply ClightLocal.step_set with (v := Vint fd); apply eval_Etempvar, PTree.gss).
  skip_sequence. rewrite Site. sequence. unfold check_open.
  advance ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq fd Int.mone)) (b := false);
    [apply eval_failed_fd, PTree.gss| now rewrite Nonfailure]).
  skip_sequence. do 2 sequence.
  destruct (ProductionMainSignal.linked_function_value program le (opened_output_regs te fd) m _fstat
    stat_types tint cc_default _ Global Binding) as (b & Function & Callee).
  eapply next; [|apply done].
  unfold stat_call, ProductionFileOpen.fstat_input, output_stat_cont, syscall.
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := stat_types) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Function.
  - eapply eval_Econs with (v1 := Vint fd); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := Vptr slot Ptrofs.zero); [apply eval_Eaddrof, eval_Evar_local; exact Slot|reflexivity|constructor].
  - exact Callee.
  - reflexivity.
Qed.

Definition outside_errno_bytes (ep : val) b pos :=
  forall ofs, ep = Vptr b ofs -> ~ (Ptrofs.unsigned ofs <= pos < Ptrofs.unsigned ofs + 4).

Definition errno_effect ep m after := Mem.mem_access after = Mem.mem_access m /\
  image_frame m after /\ Mem.unchanged_on (outside_errno_bytes ep) m after.

Definition stat_effect ep slot m after := Mem.mem_access after = Mem.mem_access m /\
  image_frame m after /\ Mem.unchanged_on (fun b pos => outside_errno_bytes ep b pos /\ b <> slot) m after.

Local Lemma errno_preserves_access pr m err after :
  ConfigReadReportIO.report_errno pr m err after -> errno_effect (errno_cell pr) m after.
Proof.
  destruct err; cbn [ConfigReadReportIO.report_errno]; intro E.
  - unfold set_errno in E. destruct (errno_cell pr) as [| | | | |b ofs]; cbn [Mem.storev] in E; try discriminate.
    split; [eapply Mem.store_access; exact E|]. split; [eapply image_scalar_store; [exact E|constructor]|].
    eapply Mem.store_unchanged_on; [exact E|].
    intros pos Range Outside. exact (Outside ofs eq_refl Range).
  - subst. split; [reflexivity|]. split; [now intros d b Before|apply Mem.unchanged_on_refl].
Qed.

Local Lemma stat_preserves_access program attr m ptr after :
  ProductionFileOpen.store_stat program attr m ptr after -> Mem.mem_access after = Mem.mem_access m /\ image_frame m after.
Proof.
  inversion 1 as [before cleared dev ino result b ofs size d i mode bytes Layout Length Clear Dev Ino Mode]; subst.
  split.
  - now rewrite (Mem.store_access _ _ _ _ _ _ Mode), (Mem.store_access _ _ _ _ _ _ Ino),
    (Mem.store_access _ _ _ _ _ _ Dev), (Mem.storebytes_access _ _ _ _ _ Clear).
  - eapply image_join.
    { eapply image_storebytes; [exact Clear|]. clear - bytes. induction bytes; constructor; [constructor|assumption]. }
    eapply image_join; [eapply image_scalar_store; [exact Dev|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact Ino|constructor]|eapply image_scalar_store; [exact Mode|constructor]].
Qed.

Theorem output_open_reply_shape program s pid ep path k m reply next effects :
  let request := ProductionOutputFile.open_request path k m in
  ProductionOutputFile.output_reply program s pid (process None ep (Running request)) request reply next effects ->
  exists fd m', next = Returnstate (Vint fd) k m' /\
    errno_effect ep m m' /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m m' /\
    ((reply = ExternalOK /\ 0 <= Int.signed fd /\ effects = ProductionOutputFile.acquire_output s pid fd) \/
     (reply = ExternalFailed /\ fd = Int.mone /\ effects = ProductionOutputFile.unchanged_effects s)).
Proof.
  cbn zeta. inversion 1; subst; try discriminate.
  - eexists _, _. split; [reflexivity|]. split.
    { match goal with Reply : ProductionFileOpen.errno_reply _ _ _ _ |- _ =>
        exact (errno_preserves_access _ _ _ _ (proj2 Reply)) end. }
    split; [|left; now repeat split].
    match goal with Reply : ProductionFileOpen.errno_reply ?p ?before ?error ?after |- _ =>
      exact (ProductionFileOpen.errno_reply_frames_memory p before after error (fun _ => False) (proj2 Reply))
    end.
  - eexists Int.mone, _. split; [reflexivity|]. split.
    { match goal with Store : set_errno _ _ ?error = _ |- _ =>
        exact (errno_preserves_access _ _ (Some error) _ Store) end. }
    split; [|right; now repeat split].
    match goal with Store : set_errno ?p ?before ?error = Some ?after |- _ =>
      exact (ProductionFileOpen.errno_reply_frames_memory p before after (Some error) (fun _ => False) Store)
    end.
Qed.

Theorem fair_open_success_requests_stat points program call run ep path k m slot le te n :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := ProductionOutputFile.open_request path (open_cont le te k) m in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.fault_free run ->
  single_root call ep request (at_state run n) -> input_stream (libc (at_state run n)) = None ->
  output_handle (at_state run n) = None -> c_string_at m path (output_path call) ->
  PTree.get _info le = Some (slot, MainInput.t_stat) -> PTree.get _fstat le = None ->
  exists j finish fd m',
    (n <= j)%nat /\ (j < finish)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    output_root call ep (ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero)
      (output_stat_cont le (opened_output_regs te fd) k) m') (at_state run finish) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    0 <= Int.signed fd /\ ProductionFileOpen.input_memory_frame ep (fun _ => False) m m' /\
    errno_effect ep m m' /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    libc (at_state run finish) = libc (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\
    acquired_resources (at_state run finish) = acquired_resources (at_state run n) ++
      [Observation.resource Observation.FileHandle (Z.to_nat (Int.unsigned fd))].
Proof.
  cbn zeta. intros Linked Exec Allowed Healthy Root Closed Handle Text Slot Global.
  destruct (fair_output_open_reply points program call run ep path (open_cont le te k) m n
    Linked Exec (proj1 Allowed) Root Closed Handle Text)
    as (j & code & next & effects & Later & Event & AtOpen & Keep & Reply & Took).
  destruct (output_open_reply_shape _ _ _ _ _ _ _ _ _ _ Reply) as (fd & m' & -> & Access & Memory & Outcome).
  destruct Outcome as [(-> & Nonnegative & ->) | (-> & -> & ->)].
  2: exfalso; apply Healthy; exists j, (ExternalEvent (root_pid call) ExternalFailed); now split.
  pose proof (open_publishes_descriptor _ _ _ _ fd (Returnstate (Vint fd) (open_cont le te k) m') AtOpen) as Opened.
  rewrite <- Took in Opened.
  pose proof (open_success_requests_stat program le te k m' slot fd Linked Slot Global Nonnegative) as Path.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec (proj1 Allowed) Path (S j) Opened)
    as (finish & AfterReply & AtStat & StatFrame).
  destruct StatFrame as (In & Out & Libc & Acq & Descriptor & Signal & Sem & Adjust).
  destruct Keep as (InitIn & _ & InitLibc & InitAcq & _ & InitSignal & _).
  rewrite Took in In, Libc, Acq, Descriptor, Signal.
  exists j, finish, fd, m'. split; [exact Later|]. split; [lia|].
  refine (conj Event (conj AtStat (conj Descriptor (conj Nonnegative (conj Memory _))))).
  split; [exact Access|].
  repeat split.
  - now rewrite In, <- InitIn.
  - now rewrite Libc, <- InitLibc.
  - now rewrite Signal, <- InitSignal.
  - rewrite Acq. cbn [ProductionOutputFile.publish_output ProductionOutputFile.acquire_output
      acquired_resources ProductionOutputFile.output_acquisitions]. now rewrite InitAcq.
Qed.

Theorem fair_output_stat_reply points program call run ep fd slot k m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) k m in
  let owned := fun s => output_handle s = Some (output_descriptor (root_pid call) fd) in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  output_root call ep request (at_state run n) -> input_stream (libc (at_state run n)) = None ->
  owned (at_state run n) -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists j reply next effects,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    output_root call ep request (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    ProductionOutputFile.output_reply program (at_state run j) (root_pid call) (process None ep (Running request))
      request reply next effects /\
    at_state run (S j) = ProductionOutputFile.publish_output (at_state run j) (root_pid call)
      (process None ep (Running request)) next None effects.
Proof.
  cbn zeta. intros Linked Exec Fair Root Closed Owned Writable.
  set (request := ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) k m) in *.
  set (P := fun s => output_handle s = Some (output_descriptor (root_pid call) fd)) in *.
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' Before (_ & _ & _ & _ & Handle & _). unfold P in *. now rewrite Handle. }
  destruct (ProductionReadStat.private_input_stat_store_exists _ (output_attributes call) m slot Linked Writable)
    as (info & Store).
  assert (Possible : forall s, output_root call ep request s -> P s ->
    exists reply next effects, ProductionOutputFile.output_reply program s (root_pid call)
      (process None ep (Running request)) request reply next effects).
  { intros s Here Handle.
    exists (ProductionOutputFile.target_report s), (Returnstate (int_arg 0) k info), (ProductionOutputFile.unchanged_effects s).
    apply ProductionOutputFile.OutputStatSuccess with (info := info) (err := None).
    - exact Handle.
    - now rewrite (root_invocation _ _ _ _ Here).
    - now split. }
  destruct (fair_output_management_reply output_phase_ledger points program call run ep "fstat"%string
    (mksignature [AST.Xint; AST.Xptr] AST.Xint cc_default) stat_types tint cc_default
    [Vint fd; Vptr slot Ptrofs.zero] k m n P Linked Exec Fair
    (or_intror (or_introl eq_refl)) Preserve Possible Root Closed Owned)
    as (j & reply & next & effects & Later & Event & Here & _ & Frame & Reply & Returned).
  exists j, reply, next, effects. exact (conj Later (conj Event (conj Here (conj Frame (conj Reply Returned))))).
Qed.

Local Lemma stat_loads_unchanged (P : block -> Z -> Prop) m m' b attributes :
  Mem.unchanged_on P m m' -> (forall ofs, P b ofs) ->
  ProductionOutputGuard.stat_loads m b attributes -> ProductionOutputGuard.stat_loads m' b attributes.
Proof.
  intros Frame Kept (Device & Inode & Mode). split; [|split].
  all: eapply Mem.load_unchanged_on; [exact Frame | intros; apply Kept | eassumption].
Qed.

Theorem output_stat_reply_shape program s pid ep fd slot k m reply next effects :
  let request := ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) k m in
  ProgramLink.linked = Some program ->
  ProductionFileOpen.outside_errno ep slot ->
  ProductionOutputFile.output_reply program s pid (process None ep (Running request)) request reply next effects ->
  exists code m', next = Returnstate (Vint code) k m' /\ effects = ProductionOutputFile.unchanged_effects s /\
    stat_effect ep slot m m' /\
    ProductionFileOpen.input_memory_frame ep (eq slot) m m' /\
    ((code = Int.zero /\ reply = ProductionOutputFile.target_report s /\
      ProductionOutputGuard.stat_loads m' slot (output_attributes (launch s))) \/
     (code = Int.mone /\ reply = ExternalFailed)).
Proof.
  cbn zeta. intros Linked Apart Reply.
  set (p := process None ep (Running (ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) k m))) in Reply.
  remember (ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) k m) as request eqn:Site in Reply.
  revert Site. destruct Reply; intro Site;
    unfold ProductionOutputFile.open_request, ProductionOutputFile.truncate_request, ProductionOutputFile.close_request,
      ProductionFileOpen.fstat_input, syscall in Site;
    try discriminate Site; injection Site; intros; subst.
  - eexists Int.zero, _. split; [reflexivity|]. split; [reflexivity|].
    match goal with
    | Store : ProductionFileOpen.store_stat _ _ _ _ ?info,
      Errno : ProductionFileOpen.errno_reply ?p ?info ?err ?after |- _ =>
        pose proof (errno_preserves_access _ _ _ _ (proj2 Errno)) as ErrEffect;
        pose proof (stat_preserves_access _ _ _ _ _ Store) as StatFacts;
        pose proof (eq_trans (proj1 ErrEffect) (proj1 StatFacts)) as Access;
        pose proof (ProductionFileOpen.errno_reply_frames_memory p info after err (fun _ => False) (proj2 Errno)) as ErrFrame;
        pose proof (ProductionFileOpen.store_stat_frames_memory _ _ _ _ _ _ ep Store) as StatFrame;
        pose proof (ProductionFileOpen.store_stat_frames_memory _ _ _ _ _ _ Vundef Store) as SlotFrame;
        destruct (ProductionFileOpen.store_stat_reads_identity _ _ _ _ _ Linked Store)
          as (b & ofs & Address & Dev & Ino & Mode)
    end.
    injection Address as <- <-. rewrite Ptrofs.unsigned_zero in Dev, Ino, Mode.
    split.
    { split; [exact Access|]. split; [exact (image_join _ _ _ (proj2 StatFacts) (proj1 (proj2 ErrEffect)))|].
      eapply Mem.unchanged_on_trans.
      - eapply Mem.unchanged_on_implies; [exact (proj1 SlotFrame)|].
        intros peer pos [_ Diff] _. split; [intros ?; discriminate|congruence].
      - eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 ErrEffect))|]. tauto. }
    split.
    + eapply ProductionFileOpen.input_memory_frame_trans; [exact StatFrame|].
      eapply ProductionFileOpen.input_memory_frame_weaken with (writes := fun _ => False);
        [intros _ []|exact ErrFrame].
    + left. split; [reflexivity|]. split; [reflexivity|].
      exact (stat_loads_unchanged _ _ _ _ _ (proj1 ErrFrame)
        (fun _ => conj Apart (fun Impossible => Impossible)) (conj Dev (conj Ino Mode))).
  - eexists Int.mone, _. split; [reflexivity|]. split; [reflexivity|]. split.
    { match goal with Store : set_errno _ _ ?error = _ |- _ =>
        pose proof (errno_preserves_access _ _ (Some error) _ Store) as ErrEffect end.
      split; [exact (proj1 ErrEffect)|]. split; [exact (proj1 (proj2 ErrEffect))|].
      eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 ErrEffect))|]. tauto. }
    split; [|right; now split].
    match goal with Store : set_errno ?p ?before ?error = Some ?after |- _ =>
      exact (ProductionFileOpen.errno_reply_frames_memory p before after (Some error) (eq slot) Store)
    end.
Qed.

Local Lemma output_preserves_root ledger call ep request s next :
  single_root_with ledger call ep request s ->
  single_root_with ledger call ep next (ProductionOutputFile.publish_output s (root_pid call)
    (process None ep (Running request)) next None (ProductionOutputFile.unchanged_effects s)).
Proof.
  intro Root.
  pose proof (published_output_keeps_root _ ledger _ _ _ _ next (ProductionOutputFile.unchanged_effects s) Root) as Published.
  cbn [ProductionOutputFile.unchanged_effects ProductionOutputFile.changed_writer ProductionOutputFile.output_acquisitions] in Published.
  rewrite (root_no_output _ _ _ _ Root), app_nil_r in Published. exact (Published (root_input_ledger _ _ _ _ Root)).
Qed.

Theorem stat_reply_reaches_guard program le te k m code :
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint code) (output_stat_cont le te k) m)
    (State ProductionOutputGuard.output_code
      (if Int.eq code Int.mone then stat_error else ProductionOutputGuard.stat_success)
      (output_after_stat k) le (PTree.set _t'4 (Vint code) te) m).
Proof.
  unfold output_stat_cont. advance ltac:(apply ClightLocal.step_returnstate).
  skip_sequence.
  unfold check_stat. eapply next; [|apply done].
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq code Int.mone)).
  - apply eval_failed_fd, PTree.gss.
  - now destruct (Int.eq code Int.mone).
Qed.

Theorem fair_output_stat_dispatch points program call run ep fd slot info le te k m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let request := ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) (output_stat_cont le te k) m in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  output_root call ep request (at_state run n) -> input_stream (libc (at_state run n)) = None ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  Mem.range_perm m slot 0 128 Cur Freeable -> ProductionFileOpen.outside_errno ep slot ->
  ProductionFileOpen.outside_errno ep info -> slot <> info ->
  PTree.get _info le = Some (slot, MainInput.t_stat) -> PTree.get _input_info te = Some (Vptr info Ptrofs.zero) ->
  PTree.get _fd te = Some (Vint fd) -> ProductionOutputGuard.stat_loads m info (input_attributes call) ->
  exists j finish reply m' temps target,
    (n <= j)%nat /\ (j < finish)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    output_root call ep (State ProductionOutputGuard.output_code target (output_after_stat k) le temps m') (at_state run finish) /\
    PTree.get _fd temps = Some (Vint fd) /\ single_root_resources (at_state run n) (at_state run finish) /\
    stat_effect ep slot m m' /\
    ProductionFileOpen.input_memory_frame ep (eq slot) m m' /\
    ((target = stat_error /\ reply = ExternalFailed) \/
     (target = ProductionOutputGuard.output_choice (output_attributes call) (input_attributes call) /\
      reply = ProductionOutputFile.target_report (at_state run j))).
Proof.
  cbn zeta. intros Linked Exec Fair Root Closed Handle Writable SlotOutside InfoOutside Apart Slot Input Fd Original.
  set (cont := output_stat_cont le te k) in *.
  set (request := ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero) cont m) in *.
  destruct (fair_output_stat_reply points program call run ep fd slot cont m n Linked Exec Fair Root Closed Handle Writable)
    as (j & reply & next_state & effects & Later & Action & AtStat & Before & Reply & Took).
  destruct (output_stat_reply_shape _ _ _ ep fd slot cont m reply next_state effects Linked SlotOutside Reply)
    as (code & m' & -> & -> & Access & Memory & Outcome).
  pose proof (output_preserves_root _ _ _ _ _ (Returnstate (Vint code) cont m') AtStat) as Returned.
  assert (Frame : single_root_resources (at_state run j) (at_state run (S j))).
  { rewrite Took. unfold single_root_resources, ProductionOutputFile.publish_output, ProductionOutputFile.unchanged_effects, merge_runtime.
    rewrite (root_not_detached _ _ _ _ AtStat). cbn [acquired_resources ProductionOutputFile.output_acquisitions].
    rewrite app_nil_r. repeat split. }
  rewrite <- Took in Returned.
  set (saved := PTree.set _t'4 (Vint code) te).
  assert (SavedFd : saved ! _fd = Some (Vint fd)).
  { unfold saved. now rewrite PTree.gso by discriminate. }
  pose proof (stat_reply_reaches_guard program le te k m' code) as Guard.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fair Guard (S j) Returned)
    as (branch & After & AtBranch & BranchFrame).
  assert (BeforeBranch : single_root_resources (at_state run n) (at_state run branch)).
  { eapply single_root_resources_trans; [exact Before|]. eapply single_root_resources_trans; eassumption. }
  destruct Outcome as [(Zero & Report & Loads) | (Failed & Report)].
  - subst code.
    change (output_root call ep (State ProductionOutputGuard.output_code ProductionOutputGuard.stat_success
      (output_after_stat k) le saved m') (at_state run branch)) in AtBranch.
    rewrite (root_invocation _ _ _ _ AtStat) in Loads.
    assert (Input' : saved ! _input_info = Some (Vptr info Ptrofs.zero)).
    { unfold saved. now rewrite PTree.gso by discriminate. }
    assert (Original' : ProductionOutputGuard.stat_loads m' info (input_attributes call)).
    { eapply stat_loads_unchanged; [exact (proj1 Memory)| |exact Original].
      intro ofs. split; [exact InfoOutside|intro Equal; exact (Apart Equal)]. }
    destruct (ProductionOutputGuard.linked_output_selects_by_file_identity _ _ _ _ k _ _ _ _
      Linked Slot Input' Loads Original') as (temps & Choose & StillFd).
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fair Choose branch AtBranch)
      as (finish & End & AtChoice & ChoiceFrame).
    exists j, finish, reply, m', temps, (ProductionOutputGuard.output_choice (output_attributes call) (input_attributes call)).
    split; [exact Later|]. split; [lia|].
    refine (conj Action (conj AtChoice (conj (eq_trans StillFd SavedFd) (conj _ (conj Access (conj Memory _)))))).
    + eapply single_root_resources_trans; eassumption.
    + right. exact (conj eq_refl Report).
  - subst code. exists j, branch, reply, m', saved, stat_error.
    split; [exact Later|]. split; [lia|].
    exact (conj Action (conj AtBranch (conj SavedFd (conj BeforeBranch (conj Access (conj Memory (or_introl (conj eq_refl Report)))))))).
Qed.

Local Lemma same_file_symmetric left right : same_file left right = same_file right left.
Proof.
  unfold same_file. now rewrite (Int64.eq_sym (device_number left) (device_number right)),
    (Int64.eq_sym (inode_number left) (inode_number right)).
Qed.

Theorem output_identity_allows_truncate call :
  ProductionOutputGuard.output_choice (output_attributes call) (input_attributes call) = ProductionOutputGuard.truncate_output ->
  ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true /\ aliased_paths call = false.
Proof.
  intro Choice.
  destruct (ProductionOutputGuard.truncate_branch_requires_distinct_regular_file _ _ Choice) as (Regular & Different).
  split; [exact Regular|]. unfold aliased_paths. now rewrite same_file_symmetric.
Qed.

Theorem fair_main_output_reaches_truncate points program call run ep le te table offset path ofs info m n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.fault_free run ->
  single_root call ep (ProductionMainSignal.main_after_signal le te m) (at_state run n) ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  ProductionMainRead.output_argument_at call te table offset path ofs m ->
  ProductionOutputGuard.stat_loads m info (input_attributes call) ->
  (forall block position, ep = Vptr block position -> Mem.valid_block m block) ->
  ProductionFileOpen.outside_errno ep info ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  exists finish fd slot temps m',
    let k := main_output_cont le (PTree.set _t'29 (Vptr path ofs) te) in
    (n < finish)%nat /\ output_root call ep
      (State ProductionOutputGuard.output_code ProductionOutputGuard.truncate_output
        (output_after_stat k) (output_env slot) temps m') (at_state run finish) /\
    PTree.get _fd temps = Some (Vint fd) /\ 0 <= Int.signed fd /\
    ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true /\ aliased_paths call = false /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    Mem.range_perm m' slot 0 128 Cur Freeable /\ ~ Mem.valid_block m slot /\
    (exists allocated, Mem.alloc m 0 128 = (allocated, slot) /\ Mem.mem_access m' = Mem.mem_access allocated) /\
    image_frame m m' /\ Mem.unchanged_on (fun b pos => outside_errno_bytes ep b pos /\ b <> slot) m m' /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    libc (at_state run finish) = libc (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Allowed Healthy Root Layout Info Argument Stat ErrBlock InfoOutside Closed Handle.
  pose proof (proj1 Allowed) as Fair.
  destruct (fair_main_calls_open_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Root Layout Info Argument)
    as (f & AfterMain & AtFunction & First).
  set (k := main_output_cont le (PTree.set _t'29 (Vptr path ofs) te)) in *.
  change (single_root call ep
    (Callstate (Internal ProductionOutputGuard.output_code) [Vptr path ofs; Vptr info Ptrofs.zero] k m) (at_state run f)) in AtFunction.
  destruct (fair_open_output_requests_open points program call run ep path ofs info k m f Linked Exec Fair AtFunction)
    as (o & slot & env & regs & ready & AfterEntry & AtOpen & Second & -> & InputInfo & Path & Alloc).
  pose proof (single_root_resources_trans _ _ _ First Second) as BeforeOpen.
  destruct BeforeOpen as (Input & _ & Libc & _ & Handle' & Signal & _).
  assert (Text : c_string_at ready (Vptr path ofs) (output_path call)).
  { eapply ProductionMainRead.output_argument_preserved in Argument; [exact (proj2 (proj2 Argument))|].
    exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Alloc). }
  assert (OpenClosed : input_stream (libc (at_state run o)) = None) by now rewrite Libc.
  assert (Unopened : output_handle (at_state run o) = None) by now rewrite Handle'.
  destruct (fair_open_success_requests_stat points program call run ep (Vptr path ofs) k ready slot (output_env slot)
    regs o Linked Exec Allowed Healthy AtOpen OpenClosed Unopened Text eq_refl eq_refl)
    as (open_at & stat_start & fd & stat_mem & AfterOpen & AfterDescriptor & _ & AtStat & Descriptor &
      Nonnegative & OpenFrame & OpenAccess & StatInput & StatLibc & StatSignal & _).
  pose proof (Mem.fresh_block_alloc _ _ _ _ _ Alloc) as Fresh.
  assert (SlotOutside : ProductionFileOpen.outside_errno ep slot).
  { intros position Err. exact (Fresh (ErrBlock _ _ Err)). }
  assert (DifferentSlots : slot <> info).
  { intro Same. subst slot. apply Fresh.
    pose proof (Mem.load_valid_access _ _ _ _ _ (proj1 Stat)) as Access.
    exact (Mem.perm_valid_block m info 0 Cur Readable (proj1 Access 0 ltac:(cbn; lia))). }
  assert (Protected : Mem.unchanged_on (fun b _ => ProductionFileOpen.outside_errno ep b /\ b <> slot) m stat_mem).
  { eapply Mem.unchanged_on_trans.
    - exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Alloc).
    - eapply Mem.unchanged_on_implies; [exact (proj1 OpenFrame)|]. tauto. }
  assert (StatInfo : ProductionOutputGuard.stat_loads stat_mem info (input_attributes call)).
  { exact (stat_loads_unchanged _ m stat_mem info (input_attributes call) Protected
      (fun _ => conj InfoOutside (fun Same => DifferentSlots (eq_sym Same))) Stat). }
  assert (Writable : Mem.range_perm stat_mem slot 0 128 Cur Freeable).
  { intros position Range. apply (proj1 (proj2 OpenFrame)). eapply Mem.perm_alloc_2; eassumption. }
  assert (StatClosed : input_stream (libc (at_state run stat_start)) = None)
    by now rewrite StatLibc.
  assert (InfoReg : (opened_output_regs regs fd) ! _input_info = Some (Vptr info Ptrofs.zero)).
  { unfold opened_output_regs. now repeat rewrite PTree.gso by discriminate. }
  destruct (fair_output_stat_dispatch points program call run ep fd slot info (output_env slot) (opened_output_regs regs fd)
    k stat_mem stat_start Linked Exec Fair AtStat StatClosed Descriptor Writable SlotOutside InfoOutside DifferentSlots
    eq_refl InfoReg (PTree.gss _ _ _) StatInfo)
    as (stat_at & finish & reply & m' & temps & target & AfterStat & AfterDispatch & Event & AtChoice & Fd & Frame & StatAccess & StatFrame & Choice).
  assert (NoFailure : reply <> ExternalFailed).
  { intros ->. apply Healthy. exists stat_at, (ExternalEvent (root_pid call) ExternalFailed). exact (conj Event I). }
  destruct Choice as [(_ & Failed) | (-> & Report)]; [contradiction|].
  pose proof (execution_reaches_states _ _ _ _ Exec stat_at) as Reach.
  destruct (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach) as (Launch & _).
  unfold ProductionOutputFile.target_report in Report. rewrite Launch in Report.
  destruct (ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) && negb (aliased_paths call))%bool
    eqn:Usable in Report; [|contradiction].
  apply andb_true_iff in Usable as (Regular & Distinct). apply negb_true_iff in Distinct.
  assert (Choose : ProductionOutputGuard.output_choice (output_attributes call) (input_attributes call) =
    ProductionOutputGuard.truncate_output).
  { unfold ProductionOutputGuard.output_choice, ProductionOutputGuard.same_inode.
    rewrite (same_file_symmetric (output_attributes call) (input_attributes call)).
    fold (aliased_paths call). now rewrite Regular, Distinct. }
  rewrite Choose in AtChoice.
  destruct Frame as (FinalInput & _ & FinalLibc & _ & FinalHandle & FinalSignal & _).
  exists finish, fd, slot, temps, m'. split; [lia|].
  refine (conj AtChoice (conj Fd (conj Nonnegative (conj Regular (conj Distinct (conj _ _)))))).
  - now rewrite FinalHandle.
  - split; [intros position Range; apply (proj1 (proj2 StatFrame)), Writable, Range|].
    split; [exact Fresh|].
    split; [exists ready; exact (conj Alloc (eq_trans (proj1 StatAccess) (proj1 OpenAccess)))|].
    split.
    { eapply image_join; [eapply image_allocate; exact Alloc|].
      exact (image_join _ _ _ (proj1 (proj2 OpenAccess)) (proj1 (proj2 StatAccess))). }
    split.
    + eapply Mem.unchanged_on_trans; [exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Alloc)|].
      eapply Mem.unchanged_on_trans; [|exact (proj2 (proj2 StatAccess))].
      eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 OpenAccess))|]. tauto.
    + repeat split.
      * now rewrite FinalInput, StatInput, Input.
      * now rewrite FinalLibc, StatLibc, Libc.
      * now rewrite FinalSignal, StatSignal, Signal.
Qed.

Local Definition main_output_check := Sifthenelse (failed_fd _output_fd) (Sgoto _cleanup) Sskip.

Theorem linked_main_output_check :
  after_output = Ssequence main_output_check
    (Ssequence (Ssequence MainMapRequest.map_call MainMmap.save_reply) (Ssequence MainMmap.check_mapping MainMmap.after_check)).
Proof. vm_compute. reflexivity. Qed.

Definition main_output_regs te fd := PTree.set _output_fd (Vint fd) (PTree.set _t'5 (Vint fd) te).

Theorem main_successful_output_requests_mmap program le te m fd :
  ProgramLink.linked = Some program -> PTree.get _mmap le = None -> 0 <= Int.signed fd ->
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate (Vint fd) (main_output_cont le te) m)
    (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le (main_output_regs te fd) m).
Proof.
  intros Linked Global Nonnegative.
  assert (Nonfailure : Int.eq fd Int.mone = false).
  { apply Int.eq_false. intro Equal. subst fd. change (0 <= -1) in Nonnegative. lia. }
  unfold main_output_cont. advance ltac:(apply ClightLocal.step_returnstate).
  skip_sequence. unfold save_fd.
  advance ltac:(eapply ClightLocal.step_set with (v := Vint fd); apply eval_Etempvar, PTree.gss).
  skip_sequence. rewrite linked_main_output_check. sequence. unfold main_output_check.
  advance ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq fd Int.mone)) (b := false);
    [apply eval_failed_fd, PTree.gss|now rewrite Nonfailure]).
  skip_sequence. do 2 sequence.
  eapply next; [|apply done]. exact (MainMapRequest.main_mmap_call_enters_kernel _ _ _ _ _ Linked Global).
Qed.

Local Definition truncate_types := [tint; tlong].
Local Definition truncate_decl := Tfunction truncate_types tint cc_default.
Local Definition truncate_external : Clight.fundef := External
  (EF_external "ftruncate"%string (mksignature [AST.Xint; AST.Xlong] AST.Xint cc_default)) truncate_types tint cc_default.
Local Definition truncate_call := Scall (Some _t'2) (Evar _ftruncate truncate_decl)
  [Etempvar _fd tint; Econst_int Int.zero tint].
Local Definition truncate_error := Scall None (Evar _perror (Tfunction [MainInput.path_type] tvoid cc_default))
  [Evar (MainMmap.main_rename ___stringlit_4) (tarray tuchar 18)].
Local Definition return_fd := Sreturn (Some (Etempvar _fd tint)).
Local Definition truncate_check := Sifthenelse (failed_fd _t'2) truncate_error return_fd.
Definition truncate_cont slot te k := Kcall (Some _t'2) ProductionOutputGuard.output_code (output_env slot) te
  (Kseq truncate_check (output_after_stat k)).

Theorem linked_output_truncate_site program : ProgramLink.linked = Some program ->
  ProductionOutputGuard.truncate_output = Ssequence truncate_call truncate_check /\
  PTree.get _ftruncate (prog_defmap program) = Some (Gfun truncate_external).
Proof.
  assert (Computed : match ProgramLink.linked with
    | Some p => ProductionOutputGuard.truncate_output = Ssequence truncate_call truncate_check /\
        PTree.get _ftruncate (prog_defmap p) = Some (Gfun truncate_external)
    | None => False end) by (vm_compute; split; reflexivity).
  now intros Linked; rewrite Linked in Computed.
Qed.

Theorem output_truncate_calls_ftruncate program slot te k m fd :
  ProgramLink.linked = Some program -> PTree.get _fd te = Some (Vint fd) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (State ProductionOutputGuard.output_code ProductionOutputGuard.truncate_output (output_after_stat k) (output_env slot) te m)
    (ProductionOutputFile.truncate_request fd (truncate_cont slot te k) m).
Proof.
  intros Linked Fd. destruct (linked_output_truncate_site _ Linked) as [Site Binding].
  assert (Global : (output_env slot) ! _ftruncate = None) by reflexivity.
  destruct (ProductionMainSignal.linked_function_value program (output_env slot) te m _ftruncate
    truncate_types tint cc_default truncate_external Global Binding) as (b & Function & Callee).
  rewrite Site. sequence. eapply next; [|apply done].
  unfold truncate_call, ProductionOutputFile.truncate_request, truncate_cont, syscall.
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := truncate_types) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Function.
  - eapply eval_Econs with (v1 := Vint fd); [now apply eval_Etempvar|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor].
  - exact Callee.
  - reflexivity.
Qed.

Theorem output_success_returns_descriptor program slot te k m fd :
  ProgramLink.linked = Some program -> PTree.get _fd te = Some (Vint fd) -> is_call_cont k ->
  Mem.range_perm m slot 0 128 Cur Freeable ->
  exists after,
    ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate (Vint Int.zero) (truncate_cont slot te k) m) (Returnstate (Vint fd) k after) /\
    Mem.free m slot 0 128 = Some after /\ Mem.unchanged_on (fun b _ => b <> slot) m after.
Proof.
  intros Linked Fd Call Writable.
  destruct (Mem.range_perm_free m slot 0 128 Writable) as (after & Freed).
  assert (Stack : blocks_of_env (globalenv program) (output_env slot) = [(slot, 0, 128)]).
  { change ([(slot, 0, @Ctypes.sizeof (globalenv program) MainInput.t_stat)] = [(slot, 0, 128)]).
    now rewrite (ProductionReadStat.private_input_stat_size _ Linked). }
  assert (Release : Mem.free_list m (blocks_of_env (globalenv program) (output_env slot)) = Some after).
  { rewrite Stack. cbn [Mem.free_list]. now rewrite Freed. }
  assert (Caller : call_cont (output_after_stat k) = k).
  { destruct k; try contradiction; reflexivity. }
  exists after. split.
  - unfold truncate_cont. advance ltac:(apply ClightLocal.step_returnstate).
    skip_sequence. unfold truncate_check.
    advance ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Vint Int.zero) (b := false);
      [exact (eval_failed_fd _ _ _ _ _ Int.zero (PTree.gss _ _ _))|reflexivity]).
    unfold return_fd.
    eapply next with (y := Returnstate (Vint fd) (call_cont (output_after_stat k)) after).
    + eapply ClightLocal.step_return_1 with (v := Vint fd).
      * apply eval_Etempvar. cbn [set_opttemp]. now rewrite PTree.gso by discriminate.
      * reflexivity.
      * exact Release.
    + rewrite Caller. apply done.
  - split; [exact Freed|]. eapply Mem.free_unchanged_on; [exact Freed|]. intros ofs Range Apart. exact (Apart eq_refl).
Qed.

Local Lemma truncate_reply_shape program s pid ep fd k m reply next effects :
  let request := ProductionOutputFile.truncate_request fd k m in
  ProductionOutputFile.output_reply program s pid (process None ep (Running request)) request reply next effects ->
  (exists m', reply = ExternalOK /\ next = Returnstate (Vint Int.zero) k m' /\
    effects = ProductionOutputFile.truncate_effects s pid fd /\
    errno_effect ep m m' /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m m') \/ reply = ExternalFailed.
Proof.
  cbn zeta. intro Reply.
  set (p := process None ep (Running (ProductionOutputFile.truncate_request fd k m))) in Reply.
  remember (ProductionOutputFile.truncate_request fd k m) as request eqn:Site in Reply.
  revert Site. destruct Reply; intro Site;
    unfold ProductionOutputFile.open_request, ProductionOutputFile.truncate_request, ProductionOutputFile.close_request,
      ProductionFileOpen.fstat_input, syscall in Site;
    try discriminate Site; injection Site; intros; subst.
  - left. eexists. do 3 (split; [reflexivity|]).
    split. { match goal with Reply : ProductionFileOpen.errno_reply _ _ _ _ |- _ =>
      exact (errno_preserves_access _ _ _ _ (proj2 Reply)) end. }
    match goal with Reply : ProductionFileOpen.errno_reply ?proc ?before ?error ?after |- _ =>
      exact (ProductionFileOpen.errno_reply_frames_memory proc before after error (fun _ => False) (proj2 Reply))
    end.
  - now right.
Qed.

Theorem fair_truncate_choice points program call run ep fd slot temps le te m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let k := main_output_cont le te in
  let writer := Some (ProcessWritev.output_file (root_pid call) fd []) in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  output_root call ep (State ProductionOutputGuard.output_code ProductionOutputGuard.truncate_output
    (output_after_stat k) (output_env slot) temps m) (at_state run n) ->
  PTree.get _fd temps = Some (Vint fd) -> 0 <= Int.signed fd -> PTree.get _mmap le = None ->
  ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true -> aliased_paths call = false ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  input_stream (libc (at_state run n)) = None -> Mem.range_perm m slot 0 128 Cur Freeable ->
  (exists j after, (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalFailed) /\
    output_root call ep (Returnstate (Vint Int.mone) (truncate_cont slot temps k) after) (at_state run (S j)) /\
    single_root_resources (at_state run n) (at_state run (S j)) /\ errno_effect ep m after /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m after) \/
  exists j finish after, (n <= j)%nat /\ (j < finish)%nat /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root_with_writer output_phase_ledger writer call ep
      (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le (main_output_regs te fd) after)
      (at_state run finish) /\
    image_frame m after /\ Mem.unchanged_on (fun b pos => outside_errno_bytes ep b pos /\ b <> slot) m after /\
    (exists last, Mem.mem_access last = Mem.mem_access m /\ Mem.free last slot 0 128 = Some after) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\ disk_output (at_state run finish) = Some [] /\
    libc (at_state run finish) = libc (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd).
Proof.
  cbn zeta. intros Linked Exec Allowed Root Fd Nonnegative MmapGlobal Regular Distinct Handle Closed Writable.
  pose proof (proj1 Allowed) as Fair.
  set (k := main_output_cont le te) in *.
  set (cont := truncate_cont slot temps k).
  set (request := ProductionOutputFile.truncate_request fd cont m).
  pose proof (output_truncate_calls_ftruncate program slot temps k m fd Linked Fd) as Call.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fair Call n Root)
    as (start & Later & AtCall & BeforeCall).
  change (output_root call ep request (at_state run start)) in AtCall.
  pose proof BeforeCall as ToCall. destruct BeforeCall as (In & _ & Libc & _ & Descriptor & Signal & _).
  assert (Stream : input_stream (libc (at_state run start)) = None) by now rewrite Libc.
  set (P := fun s => output_handle s = Some (output_descriptor (root_pid call) fd)).
  assert (Owned : P (at_state run start)) by (unfold P; now rewrite Descriptor).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' Present (_ & _ & _ & _ & Handles & _). unfold P in *. now rewrite Handles. }
  assert (Possible : forall s, output_root call ep request s -> P s ->
    exists reply returned effects, ProductionOutputFile.output_reply program s (root_pid call)
      (process None ep (Running request)) request reply returned effects).
  { intros s Here Present.
    exists ExternalOK, (Returnstate (Vint Int.zero) cont m), (ProductionOutputFile.truncate_effects s (root_pid call) fd).
    apply ProductionOutputFile.OutputTruncateSuccess with (err := None).
    - exact Present.
    - now rewrite (root_invocation _ _ _ _ Here).
    - now split. }
  destruct (fair_output_management_reply output_phase_ledger points program call run ep "ftruncate"%string
    (mksignature [AST.Xint; AST.Xlong] AST.Xint cc_default) truncate_types tint cc_default
    [Vint fd; Vlong Int64.zero] cont m start P Linked Exec Fair (or_intror (or_intror (or_introl eq_refl)))
    Preserve Possible AtCall Stream Owned)
    as (j & reply & next_state & effects & BeforeReply & Event & AtReply & OwnReply & Frame & Reply & Took).
  destruct (truncate_reply_shape _ _ _ _ _ _ _ _ _ _ Reply) as [(memory & -> & -> & -> & Access & Memory) | ->].
  2: { left. inversion Reply; subst.
    match goal with Store : set_errno ?p _ ?err = Some ?after |- _ =>
      exists j,after; split; [lia|]; split; [exact Event|]; rewrite Took; split;
      [exact (output_preserves_root _ _ _ _ _ _ AtReply)|]; split;
      [eapply single_root_resources_trans; [exact (single_root_resources_trans _ _ _ ToCall Frame)|]
      |exact (conj (errno_preserves_access p m (Some err) after Store)
        (ProductionFileOpen.errno_reply_frames_memory p m after (Some err) (fun _ => False) Store))]
    end.
    unfold single_root_resources, ProductionOutputFile.publish_output, ProductionOutputFile.unchanged_effects.
    rewrite merge_without_mapping by (exact (root_no_mapping _ _ _ _ AtReply) || reflexivity).
    cbn [acquired_resources ProductionOutputFile.output_acquisitions]. rewrite app_nil_r. repeat split. }
  right.
  set (writer := Some (ProcessWritev.output_file (root_pid call) fd [])).
  assert (Opened : single_root_with_writer output_phase_ledger writer call ep (Returnstate (Vint Int.zero) cont memory)
    (at_state run (S j))).
  { rewrite Took. apply (published_output_keeps_root output_phase_ledger output_phase_ledger call ep request (at_state run j)
      (Returnstate (Vint Int.zero) cont memory) (ProductionOutputFile.truncate_effects (at_state run j) (root_pid call) fd) AtReply).
    change (output_phase_ledger (acquired_resources (at_state run j) ++ [])).
    rewrite app_nil_r. exact (root_input_ledger _ _ _ _ AtReply). }
  assert (Writable' : Mem.range_perm memory slot 0 128 Cur Freeable).
  { intros i Range. exact (proj1 (proj2 Memory) slot i Freeable (Writable i Range)). }
  destruct (output_success_returns_descriptor program slot temps k memory fd Linked Fd I Writable')
    as (after & ReturnPath & Freed & PrivateStack).
  pose proof (main_successful_output_requests_mmap program le te after fd Linked MmapGlobal Nonnegative) as MainPath.
  assert (Path : ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint Int.zero) cont memory)
    (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le (main_output_regs te fd) after)).
  { apply Operators_Properties.clos_rt_rt1n. eapply Relation_Operators.rt_trans;
      apply Operators_Properties.clos_rt1n_rt; eassumption. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fair Path (S j) Opened)
    as (finish & End & AtMmap & FinalFrame).
  destruct Frame as (BeforeIn & _ & BeforeLibc & _ & _ & BeforeSignal & _).
  destruct FinalFrame as (AfterIn & AfterOut & AfterLibc & _ & AfterHandle & AfterSignal & _).
  rewrite Took in AfterIn, AfterOut, AfterLibc, AfterHandle, AfterSignal.
  unfold ProductionOutputFile.publish_output, ProductionOutputFile.truncate_effects, write_output_bytes in
    AfterIn, AfterOut, AfterLibc, AfterHandle, AfterSignal.
  rewrite (root_invocation _ _ _ _ AtReply), Distinct in AfterIn, AfterOut.
  exists j, finish, after. split; [lia|]. split; [lia|].
  refine (conj Event (conj AtMmap _)).
  split; [eapply image_join; [exact (proj1 (proj2 Access))|eapply image_free; exact Freed]|].
  split.
  - eapply Mem.unchanged_on_trans with (m2 := memory).
    + eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 Access))|]. tauto.
    + eapply Mem.unchanged_on_implies; [exact PrivateStack|]. tauto.
  - split; [exists memory; exact (conj (proj1 Access) Freed)|].
    split; [now rewrite AfterIn, BeforeIn, In|]. split; [exact AfterOut|].
    split; [now rewrite AfterLibc, BeforeLibc, Libc|]. split; [now rewrite AfterSignal, BeforeSignal, Signal|].
    exact (eq_trans AfterHandle OwnReply).
Qed.

Theorem fair_truncate_returns_and_requests_mmap points program call run ep fd slot temps le te m n :
  let ext := ProductionDiagnostics.linux_integration points in
  let k := main_output_cont le te in
  let writer := Some (ProcessWritev.output_file (root_pid call) fd []) in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.fault_free run ->
  output_root call ep (State ProductionOutputGuard.output_code ProductionOutputGuard.truncate_output
    (output_after_stat k) (output_env slot) temps m) (at_state run n) ->
  PTree.get _fd temps = Some (Vint fd) -> 0 <= Int.signed fd -> PTree.get _mmap le = None ->
  ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true -> aliased_paths call = false ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  input_stream (libc (at_state run n)) = None -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists j finish after, (n <= j)%nat /\ (j < finish)%nat /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root_with_writer output_phase_ledger writer call ep
      (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le (main_output_regs te fd) after)
      (at_state run finish) /\
    image_frame m after /\ Mem.unchanged_on (fun b pos => outside_errno_bytes ep b pos /\ b <> slot) m after /\
    (exists last, Mem.mem_access last = Mem.mem_access m /\ Mem.free last slot 0 128 = Some after) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\ disk_output (at_state run finish) = Some [] /\
    libc (at_state run finish) = libc (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd).
Proof.
  cbn zeta. intros Linked Exec Allowed Healthy Root Fd Nonnegative MmapGlobal Regular Distinct Handle Closed Writable.
  destruct (fair_truncate_choice points program call run ep fd slot temps le te m n Linked Exec Allowed Root Fd
    Nonnegative MmapGlobal Regular Distinct Handle Closed Writable) as [(j & after & _ & Event & _)|Success].
  - exfalso. apply Healthy. exists j, (ExternalEvent (root_pid call) ExternalFailed). exact (conj Event I).
  - exact Success.
Qed.
