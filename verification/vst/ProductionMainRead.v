From Coq Require Import Lia List ZArith Relation_Operators.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Globalenvs Integers Maps Memdata Memory Values.
From VST.veric Require Import val_lemmas.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit MainInput MainMmap MainReadParser MmapGuard ProductionStartup ProgramLink ScalarImage.

Import ListNotations.
Local Open Scope Z_scope.

Definition main_code := MainMmap.linked_main.
Definition main_types := ClightStackInit.stack_layout (fn_vars main_code).
Definition argc_check := Ebinop One (Etempvar _argc tint) (Econst_int (Int.repr 3) tint) tint.
Definition main_parts :=
  match fn_body main_code with
  | Ssequence (Ssequence (Sifthenelse _ rejected Sskip) init) rest => (rejected, init, rest)
  | _ => (Sskip, Sskip, Sskip)
  end.
Definition usage_error := let '(rejected, _, _) := main_parts in rejected.
Definition main_init := let '(_, init, _) := main_parts in init.
Definition main_tail := let '(_, _, rest) := main_parts in rest.

Definition arg_type := tptr tuchar.
Definition argv_type := tptr arg_type.

Definition output_argument_at call te table offset path ofs m :=
  PTree.get _argv te = Some (Vptr table offset) /\
  Mem.load Mptr m table (argv_slot offset 2) = Some (Vptr path ofs) /\
  c_string_at m (Vptr path ofs) (output_path call).

Definition loader_channel before ep stream :=
  exists b, stream = Vptr b Ptrofs.zero /\ Mem.valid_block before b /\
    (forall ofs, ep <> Vptr b ofs).

Definition loader_output_argument call te before globals ep m stream :=
  loader_channel before ep stream /\
  exists table offset path ofs, output_argument_at call te table offset path ofs m /\
    forall peer, peer = table \/ peer = path -> Mem.valid_block before peer /\
      ~ Mem.valid_block globals peer /\ (forall index, ep <> Vptr peer index).

Theorem output_argument_preserved call te table offset path ofs m m' :
  output_argument_at call te table offset path ofs m ->
  Mem.unchanged_on (fun peer _ => peer = table \/ peer = path) m m' ->
  output_argument_at call te table offset path ofs m'.
Proof.
  intros (Register & Entry & NoNul & b & byte_ofs & Ptr & Bytes) Frame.
  injection Ptr as <- <-. split; [exact Register|]. split.
  - eapply Mem.load_unchanged_on; [exact Frame|intros; now left|exact Entry].
  - split; [exact NoNul|]. exists path, ofs. split; [reflexivity|].
    eapply Mem.loadbytes_unchanged_on; [exact Frame|intros; now right|exact Bytes].
Qed.

Definition path_expr := Ederef (Ebinop Oadd (Etempvar _argv argv_type)
  (Econst_int Int.one tint) argv_type) arg_type.
Definition path_load := Sset _t'30 path_expr.
Definition read_symbol := MainMmap.main_rename _read_input.
Definition read_args := [arg_type; tptr MainInput.t_config; tptr MainInput.t_stat].
Definition read_call := Scall (Some _t'1) (Evar read_symbol (Tfunction read_args tint cc_default))
  [Etempvar _t'30 arg_type;
   Eaddrof (Evar _config MainInput.t_config) (tptr MainInput.t_config);
   Eaddrof (Evar _input_info MainInput.t_stat) (tptr MainInput.t_stat)].
Definition read_guard := Sifthenelse (Ebinop Oeq (Etempvar _t'1 tint)
    (Eunop Oneg (Econst_int Int.one tint) tint) tint) (Sgoto _cleanup) Sskip.
Fixpoint remaining_main s :=
  match s with
  | Ssequence (Ssequence (Ssequence (Sset _ _) (Scall _ _ _)) _) rest => rest
  | Ssequence _ rest => remaining_main rest
  | _ => Sskip
  end.
Definition after_read := remaining_main main_init.
Definition read_site := Ssequence (Ssequence (Ssequence path_load read_call) read_guard) after_read.

(* These are the Config fields that the parser reads before writing them.
   Their offsets are checked against the linked initializer below. *)
Definition config_initial_loads : list (ClightStackInit.stack_scalar * val) :=
  [((_config, 0, Mint32), Vint Int.zero);
   ((_config, 24, Mint64), Vlong Int64.zero);
   ((_config, 32, Mint64), Vlong Int64.zero)] ++
  flat_map (fun i =>
    [((_config, 52 + 20 * Z.of_nat i, Mint32), Vint Int.zero);
     ((_config, 56 + 20 * Z.of_nat i, Mint32), Vint Int.zero)]) (seq 0 32).

Definition stack_initial_loads le m :=
  forall cell v, In (cell, v) config_initial_loads -> ClightStackInit.scalar_load le m cell (Some v).

Definition cleanup_initial_loads : list (ClightStackInit.stack_scalar * val) :=
  [((_run, 0, Mptr), MmapGuard.map_failed_value);
   ((_run, 8, Mint32), Vint Int.mone);
   ((_all_reaped, 0, Mbool), Vint Int.zero)].

Record main_cleanup_initialized le te m : Prop := {
  main_cleanup_layout : forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id main_types;
  main_cleanup_output_fd : PTree.get _output_fd te = Some (Vint Int.mone);
  main_cleanup_result : PTree.get _result te = Some (Vint Int.one);
  main_cleanup_initial_load : forall cell v,
    In (cell, v) cleanup_initial_loads -> ClightStackInit.scalar_load le m cell (Some v)
}.

Lemma main_cleanup_preserved_by_unchanged_memory le te m m' protected :
  main_cleanup_initialized le te m -> Mem.unchanged_on protected m m' ->
  (forall id b ty, id = _run \/ id = _all_reaped -> PTree.get id le = Some (b, ty) ->
    forall ofs, protected b ofs) ->
  main_cleanup_initialized le te m'.
Proof.
  intros [Layout Output Result Loads] Keep Private. constructor; try assumption.
  intros [[id ofs] chunk] value Listed b ty Found.
  eapply Mem.load_unchanged_on; [exact Keep | |exact (Loads _ _ Listed _ _ Found)].
  intros i Range. eapply Private; [|exact Found].
  cbn [cleanup_initial_loads List.In] in Listed.
  destruct Listed as [Equal | [Equal | [Equal | []]]]; inversion Equal; auto.
Qed.

Theorem generated_main_read_prefix :
  fn_body main_code = Ssequence (Ssequence (Sifthenelse argc_check usage_error Sskip) main_init) main_tail /\
  PTree.get _config main_types = Some MainInput.t_config /\
  PTree.get _input_info main_types = Some MainInput.t_stat /\
  PTree.get read_symbol main_types = None /\
  match ProgramLink.linked with
  | Some program =>
      ClightStackInit.initialization_tail (globalenv program) main_types main_init = read_site /\
      ClightStackInit.initialization_keeps_temp (globalenv program) main_types main_init _argv = true
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma generated_main_initial_loads :
  match ProgramLink.linked with Some program =>
    map (fun '(cell, _) => ClightStackInit.initialization_load (globalenv program) main_types main_init cell None)
      config_initial_loads = map (fun '(_, v) => Some v) config_initial_loads
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma generated_main_cleanup_values :
  match ProgramLink.linked with Some program =>
    (forall old, ClightStackInit.initialization_temp (globalenv program) main_types main_init _output_fd old =
      Some (Vint Int.mone)) /\
    (forall old, ClightStackInit.initialization_temp (globalenv program) main_types main_init _result old =
      Some (Vint Int.one)) /\
    map (fun '(cell, _) => ClightStackInit.initialization_load (globalenv program) main_types main_init cell None)
      cleanup_initial_loads = map (fun '(_, v) => Some v) cleanup_initial_loads
  | None => False end.
Proof.
  vm_compute. split; [reflexivity | split; [reflexivity|]].
  f_equal. f_equal. f_equal. apply Int64.same_if_eq. reflexivity.
Qed.

Local Lemma loaded_main program b fn :
  ProgramLink.linked = Some program ->
  Genv.find_symbol (globalenv program) (Ctypes.prog_main program) = Some b ->
  Genv.find_funct_ptr (globalenv program) b = Some (Internal fn) -> fn = main_code.
Proof.
  assert (MainSymbol : option_map (fun p : Clight.program => Ctypes.prog_main p) ProgramLink.linked = Some _main)
    by (vm_compute; reflexivity).
  intros Linked Symbol Func. rewrite Linked in MainSymbol. injection MainSymbol as MainSymbol.
  pose proof MainMmap.linked_main_mmap_sites as Sites. rewrite Linked in Sites. destruct Sites as [Found _].
  apply MainReadParser.defmap_callable in Found as [b' [Symbol' Func']].
  rewrite MainSymbol, Symbol' in Symbol. injection Symbol as <-. rewrite Func' in Func. now injection Func.
Qed.

Local Lemma main_parameters ge args m le te after argv :
  function_entry2 ge main_code args m le te after -> args = [ProcessCore.int_arg 3; argv] ->
  PTree.get _argc te = Some (ProcessCore.int_arg 3) /\ PTree.get _argv te = Some argv.
Proof.
  inversion 1 as [Vars Params Disjoint Alloc Bind]. intros ->.
  cbn [main_code MainMmap.linked_main ProgramLink.rename_func f_main fn_params bind_parameter_temps] in Bind.
  injection Bind as <-. split; reflexivity.
Qed.

Local Lemma eval_argc_check (ge : genv) le te m :
  PTree.get _argc te = Some (ProcessCore.int_arg 3) -> eval_expr ge le te m argc_check (Vint Int.zero).
Proof.
  intro Argc. unfold argc_check.
  eapply eval_Ebinop with (v1 := ProcessCore.int_arg 3) (v2 := Vint (Int.repr 3));
    [apply eval_Etempvar; exact Argc | constructor | reflexivity].
Qed.

Local Lemma eval_input_path (ge : genv) le te m argv name input output :
  PTree.get _argv te = Some argv -> argv_at m [name; input; output] argv ->
  exists path, c_string_at m path input /\ eval_expr ge le te m path_expr path /\
    (exists table ofs, argv = Vptr table ofs /\ Mem.load Mptr m table (argv_slot ofs 1) = Some path).
Proof.
  intros Temp [b [ofs [-> [Args _]]]].
  destruct (Args 1%nat input eq_refl) as [path [Load CString]].
  exists path. split; [exact CString|]. split.
  2: exists b, ofs; now split.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := Vint Int.one);
      [apply eval_Etempvar; exact Temp | constructor | reflexivity].
  - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact Load].
Qed.

Local Lemma argv_survives_old_blocks m m' args argv :
  argv_at m args argv -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m' -> argv_at m' args argv.
Proof.
  intros [table [offset [Argv [Words Sentinel]]]] Keep.
  assert (Word : forall slot v, Mem.load Mptr m table slot = Some v -> Mem.load Mptr m' table slot = Some v).
  { intros slot v Load. eapply Mem.load_unchanged_on; [exact Keep | | exact Load].
    intros z Range. eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) z Range). }
  exists table, offset. split; [exact Argv|]. split; [|now apply Word].
  intros n text Present. destruct (Words _ _ Present) as (path & Load & NoNul & b & ofs & Ptr & Bytes).
  exists path. split; [now apply Word|]. split; [exact NoNul|].
  exists b, ofs. split; [exact Ptr|].
  eapply Mem.loadbytes_unchanged_on; [exact Keep | | exact Bytes].
  intros z Range. eapply Mem.perm_valid_block. exact (Mem.loadbytes_range_perm _ _ _ _ _ Bytes z Range).
Qed.

Local Lemma ordinary_steps_trans ge a b c :
  ClightStackInit.ordinary_steps ge a b -> ClightStackInit.ordinary_steps ge b c ->
  ClightStackInit.ordinary_steps ge a c.
Proof.
  induction 1 as [ | here next last Step Rest IH]; intro Tail.
  - exact Tail.
  - eapply rt1n_trans; [exact Step | exact (IH Tail)].
Qed.

Definition main_read_cont le te := Kcall (Some _t'1) main_code le te (Kseq read_guard (Kseq after_read (Kseq main_tail Kstop))).
Definition main_read_request le te path cfg info m :=
  Callstate (Internal MainReadParser.linked_reader_caller) [path; cfg; info] (main_read_cont le te) m.

Local Lemma main_calls_read program le te m path cfg info :
  ProgramLink.linked = Some program ->
  PTree.get read_symbol le = None -> PTree.get _t'30 te = Some path ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  (exists b ofs, path = Vptr b ofs) ->
  ClightLocal.ordinary_step (globalenv program)
    (State main_code read_call (Kseq read_guard (Kseq after_read (Kseq main_tail Kstop))) le te m)
    (main_read_request le te path (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero) m).
Proof.
  intros Linked Global Path Config Info (path_block & path_offset & ->).
  pose proof MainReadParser.linked_read_parser_sites as Sites. rewrite Linked in Sites.
  destruct Sites as [Reader _]. change (PTree.get read_symbol (prog_defmap program) = Some (Gfun (Internal MainReadParser.linked_reader_caller))) in Reader.
  apply MainReadParser.defmap_callable in Reader as [b [Symbol Function]].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := read_args) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vptr path_block path_offset).
    + now apply eval_Etempvar.
    + reflexivity.
    + eapply eval_Econs with (v1 := Vptr cfg Ptrofs.zero).
      * apply eval_Eaddrof, eval_Evar_local. exact Config.
      * reflexivity.
      * eapply eval_Econs with (v1 := Vptr info Ptrofs.zero).
        -- apply eval_Eaddrof, eval_Evar_local. exact Info.
        -- reflexivity.
        -- constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Function | congruence].
  - reflexivity.
Qed.

Theorem main_entry_reaches_read_input program b fn argv m le te m' name input output :
  ProgramLink.linked = Some program ->
  Genv.find_symbol (globalenv program) (Ctypes.prog_main program) = Some b ->
  Genv.find_funct_ptr (globalenv program) b = Some (Internal fn) ->
  function_entry2 (globalenv program) fn [ProcessCore.int_arg 3; argv] m le te m' ->
  argv_at m [name; input; output] argv ->
  exists path cfg info te' after,
    ClightStackInit.ordinary_steps (globalenv program) (State fn (fn_body fn) Kstop le te m')
      (main_read_request le te' path (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero) after) /\
    c_string_at after path input /\ argv_at after [name; input; output] argv /\
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    ClightStackInit.stack_frame (globalenv program) main_types le m after /\
    ScalarImage.scalar_image after cfg /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m after /\
    ClightStackInit.stack_blocks_disjoint le /\ stack_initial_loads le after /\
    (exists table ofs, argv = Vptr table ofs /\ Mem.load Mptr after table (argv_slot ofs 1) = Some path) /\
    main_cleanup_initialized le te' after /\ PTree.get _argv te' = Some argv.
Proof.
  intros Linked Symbol Function Entry Args. pose proof (loaded_main _ _ _ Linked Symbol Function) as ->.
  destruct (main_parameters _ _ _ _ _ _ _ Entry eq_refl) as [Argc Argv].
  destruct generated_main_read_prefix as (Body & Config & Info & NotLocal & Computed).
  rewrite Linked in Computed. destruct Computed as [Tail KeepsArgv].
  destruct (ProductionStartup.function_entry_classifies_private_stack _ _ _ _ _ _ _ Entry) as [Growth Fresh].
  pose proof (ClightStackInit.function_entry_has_stack_layout _ _ _ _ _ _ _ Entry) as Located.
  change (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id main_types) in Located.
  assert (Frame : ClightStackInit.stack_frame (globalenv program) main_types le m m').
  { intros id ty Found. specialize (Located id). change (PTree.get id main_types = Some ty) in Found.
    rewrite Found in Located. destruct (PTree.get id le) as [[p actual]|] eqn:At; [|discriminate].
    cbn in Located. injection Located as ->. destruct (Fresh _ _ At) as [New [_ Perm]].
    exists p. split; [reflexivity | split; [exact New | exact Perm]]. }
  destruct (Frame _ _ Config) as [cfg [ConfigAt _]]. destruct (Frame _ _ Info) as [info [InfoAt _]].
  assert (GlobalRead : PTree.get read_symbol le = None).
  { specialize (Located read_symbol). change (PTree.get read_symbol main_types = None) in NotLocal.
    rewrite NotLocal in Located. destruct (PTree.get read_symbol le) as [[p ty]|]; [discriminate|reflexivity]. }
  destruct (ClightStackInit.checked_initialization_prefix _ _ main_code le te m m'
    (Kseq main_tail Kstop) main_init Frame) as (te' & after & Steps & _ & Images & _ & EndFrame & Kept & Temps & TempValues & Initialized).
  assert (Image : ScalarImage.scalar_image after cfg).
  { destruct (Fresh _ _ ConfigAt) as (New & Live & _).
    apply Images. exact (ClightStackInit.entry_scalar_image _ _ _ _ _ _ _ Entry cfg New Live). }
  rewrite Tail in Steps. specialize (Temps _ KeepsArgv). rewrite Argv in Temps.
  assert (WholeKeep : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m after).
  { eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Growth | intros; exact I].
    - eapply Mem.unchanged_on_implies; [exact Kept|].
      intros b' ofs Old Valid id ty Ty Slot _.
      exact (ClightStackInit.old_block_outside_stack _ _ _ _ _ _ Frame Old id ty Ty Slot). }
  pose proof (argv_survives_old_blocks _ _ _ _ Args WholeKeep) as ArgsAfter.
  destruct (eval_input_path (globalenv program) le te' after _ _ _ _ Temps ArgsAfter) as (path & Text & Eval & PathWord).
  assert (IsPtr : exists b ofs, path = Vptr b ofs) by (destruct Text as [_ [block [ofs [-> _]]]]; eauto).
  pose proof (ClightStackInit.function_entry_has_disjoint_stack _ _ _ _ _ _ _ Entry) as Disjoint.
  assert (InitLoads : forall checks,
    map (fun '(cell, _) => ClightStackInit.initialization_load (globalenv program) main_types main_init cell None) checks =
    map (fun '(_, v) => Some v) checks ->
    forall cell v, In (cell, v) checks -> ClightStackInit.scalar_load le after cell (Some v)).
  { intros checks Checks cell v InList.
    apply In_nth_error in InList as (i & At).
    pose proof (f_equal (fun xs => nth_error xs i) Checks) as Result.
    cbn beta iota in Result.
    rewrite !nth_error_map, At in Result.
    pose proof (f_equal (fun x => match x with Some value => value | None => None end) Result) as Computed.
    cbn [option_map] in Computed.
    pose proof (Initialized Disjoint cell None I) as Load. now rewrite Computed in Load. }
  assert (InitialLoads : stack_initial_loads le after).
  { unfold stack_initial_loads. apply InitLoads.
    pose proof generated_main_initial_loads as Checks. now rewrite Linked in Checks. }
  pose proof generated_main_cleanup_values as Clean. rewrite Linked in Clean.
  destruct Clean as (FdValue & ResultValue & Loads).
  assert (Cleanup : main_cleanup_initialized le (PTree.set _t'30 path te') after).
  { constructor; [exact Located | | | now apply InitLoads].
    - rewrite PTree.gso by discriminate. rewrite TempValues. apply FdValue.
    - rewrite PTree.gso by discriminate. rewrite TempValues. apply ResultValue. }
  exists path, cfg, info, (PTree.set _t'30 path te'), after. split.
  2: { refine (conj Text (conj ArgsAfter (conj ConfigAt (conj InfoAt
       (conj EndFrame (conj Image (conj WholeKeep (conj Disjoint (conj InitialLoads (conj PathWord (conj Cleanup _))))))))))).
       now rewrite PTree.gso by discriminate. }
  rewrite Body. eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [eapply ClightLocal.step_ifthenelse with (b := false);
                     [now apply eval_argc_check|reflexivity]|].
  eapply rt1n_trans; [apply ClightLocal.step_skip_seq|].
  eapply ordinary_steps_trans; [exact Steps|].
  unfold read_site. eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [apply ClightLocal.step_seq|].
  eapply rt1n_trans; [eapply ClightLocal.step_set; exact Eval|].
  eapply rt1n_trans; [apply ClightLocal.step_skip_seq|].
  eapply rt1n_trans; [eapply main_calls_read; try eassumption; apply PTree.gss | apply rt1n_refl].
Qed.

Theorem fair_execution_requests_read_input program ext call run :
  execution program ext call run -> fairly_scheduled program ext call run ->
  exists n ep globals m le te argv path cfg info after stderr_cell,
    single_root call ep (main_read_request le te path (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero) after)
      (at_state run n) /\
    c_string_at after path (input_path call) /\
    argv_at after [program_name call; input_path call; output_path call] argv /\
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    ClightStackInit.stack_frame (globalenv program) main_types le m after /\
    ScalarImage.scalar_image after cfg /\
    (forall target ofs, ep = Vptr target ofs -> target <> info) /\
    (forall b ofs eo, path = Vptr b ofs -> ep <> Vptr b eo) /\
    Genv.init_mem (loader_program program) = Some globals /\
    Genv.find_symbol (globalenv program) _stderr = Some stderr_cell /\
    Mem.unchanged_on (fun b _ => b <> stderr_cell /\ Mem.valid_block globals b) globals after /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    acquired_resources (at_state run n) = [] /\ output_handle (at_state run n) = None /\
    semaphore_set (host_of (at_state run n)) = None /\ sigchld_configured (at_state run n) = false /\
    exists stream text, libc (at_state run n) = initial_libc (root_pid call) stream text /\
      isptr stream /\ Mem.load Mptr after stderr_cell 0 = Some stream /\
      (exists eb ofs, ep = Vptr eb ofs /\ Mem.valid_block m eb /\ ~ Mem.valid_block globals eb /\
         Mem.valid_access after Mint32 eb (Ptrofs.unsigned ofs) Writable /\
         Mem.loadv Mint32 after ep = Some (Vint Int.zero)) /\
      (forall b, Mem.valid_block globals b -> Mem.valid_block m b) /\
      Mem.unchanged_on (fun b _ => Mem.valid_block m b) m after /\
      ClightStackInit.stack_blocks_disjoint le /\ stack_initial_loads le after /\ main_cleanup_initialized le te after /\
      loader_output_argument call te m globals ep after stream.
Proof.
  intros Exec Fairly. destruct (ProductionStartup.fair_execution_enters_main _ _ _ _ Exec Fairly)
    as (start & Initial & Action & Entered).
  destruct Initial as [_ (globals & m & main & fn & argv & ep & cell & Linked & Loaded & StdSymbol & Global & Symbol & Func &
    Argv & Pid & Err & Processes & NoView & NoSem & NoAdj & NoSleeps & Launch & NoOutput & Input & Output &
    Acquired & NoHandle & Timeline & Unconfigured & NoKills & Attached & Diagnostics)].
  destruct Entered as (fn' & argv' & ep' & memory & frame & tmps & m' & Found & EntryTable & Entry & Growth & Ownership).
  unfold current_process in Found. rewrite Processes, PTree.gss in Found. injection Found as <- <- <- <-.
  assert (Root : single_root call ep (Callstate (Internal fn) [ProcessCore.int_arg 3; argv] Kstop m) (at_state run start)).
  { constructor; try assumption. rewrite Acquired. apply input_phase_empty_ledger. }
  assert (Enter : ClightLocal.ordinary_step (globalenv program)
    (Callstate (Internal fn) [ProcessCore.int_arg 3; argv] Kstop m) (State fn (fn_body fn) Kstop frame tmps m')).
  { now apply ClightLocal.step_internal_function. }
  pose proof (proj2 Exec start) as Schedule. rewrite Action in Schedule. destruct Schedule as [_ Scheduled].
  destruct (single_root_local_schedule _ _ _ _ _ _ _ _ _ Linked Root Enter Scheduled) as [Frame1 [[Bad _] | [_ EnteredRoot]]];
    [discriminate Bad|].
  destruct (main_entry_reaches_read_input _ _ _ _ _ _ _ _ _ _ _ Linked Symbol Func Entry Argv)
    as (path & cfg & info & te' & after & Path & Text & ArgsAfter & Config & Info & EndFrame & Image & Kept & Disjoint & InitialLoads &
      PathWord & Cleanup & ArgRegister).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ EnteredRoot)
    as (finish & Later & At & Frame2).
  assert (Globals : Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals after).
  { eapply Mem.unchanged_on_trans; [exact Global|].
    eapply Mem.unchanged_on_implies; [exact Kept|]. intros b ofs [_ Valid] _.
    eapply Mem.valid_block_unchanged_on; [exact Global|exact Valid]. }
  assert (ErrnoApart : forall target ofs, ep = Vptr target ofs -> target <> info).
  { intros target ofs AtErr Same. subst target.
    destruct generated_main_read_prefix as (_ & _ & InfoType & _).
    destruct (EndFrame _ _ InfoType) as (b & AtInfo & Fresh & _).
    rewrite Info in AtInfo. injection AtInfo as ->.
    destruct Err as (err & offset & Ptr & _ & _ & Writable).
    rewrite AtErr in Ptr. injection Ptr as <- <-.
    apply Fresh. eapply Mem.perm_valid_block. exact (proj1 Writable (Ptrofs.unsigned ofs) ltac:(change (Ptrofs.unsigned ofs <= Ptrofs.unsigned ofs < Ptrofs.unsigned ofs + 4)%Z; lia)). }
  destruct Frame1 as (In1 & Out1 & Lib1 & Acq1 & Handle1 & Sig1 & Sem1 & Adj1).
  destruct Frame2 as (In2 & Out2 & Lib2 & Acq2 & Handle2 & Sig2 & Sem2 & Adj2).
  destruct Diagnostics as (stream & text & StreamLoad & ValidStream & Lib & ArgOwnership).
  assert (PathApart : forall b ofs eo, path = Vptr b ofs -> ep <> Vptr b eo).
  { destruct ArgOwnership as (eb & offset & ErrAt & _ & table & slot & ArgAt & _ & Words).
    destruct PathWord as (table' & slot' & ArgAt' & PathLoad).
    rewrite ArgAt in ArgAt'. injection ArgAt' as <- <-.
    destruct (Words 1%nat (input_path call) eq_refl) as (b & ofs & Load & Outside).
    assert (Saved : Mem.load Mptr after table (argv_slot slot 1) = Some (Vptr b ofs)).
    { eapply Mem.load_unchanged_on; [exact Kept| |exact Load].
      intros i Range. eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) i Range). }
    rewrite Saved in PathLoad. injection PathLoad as <-.
    intros block pos err_pos Same AtErrno. injection Same as <- <-.
    rewrite ErrAt in AtErrno. injection AtErrno as <- _.
    apply Outside. now right; left. }
  assert (OutputArgument : loader_output_argument call te' m globals ep after (Vptr stream Ptrofs.zero)).
  { destruct ArgOwnership as (eb & err_ofs & ErrAt & Outside & table & offset & ArgAt & TablePrivate & Entries).
    split.
    { exists stream. split; [reflexivity|]. split.
      - apply Mem.valid_pointer_nonempty_perm in ValidStream. eapply Mem.perm_valid_block. exact ValidStream.
      - intros ofs Eq. rewrite ErrAt in Eq. injection Eq as E _. contradiction. }
    destruct (Entries 2%nat (output_path call) eq_refl) as (target & ofs & Word & StringPrivate).
    destruct Argv as (table' & offset' & At' & Contents & _). rewrite ArgAt in At'. injection At' as <- <-.
    destruct (Contents 2%nat (output_path call) eq_refl) as (pointer & LoadedWord & TextBytes).
    rewrite Word in LoadedWord. injection LoadedWord as <-.
    assert (TableLive : Mem.valid_block m table).
    { eapply Mem.perm_valid_block.
      exact (proj1 (Mem.load_valid_access _ _ _ _ _ Word) (argv_slot offset 2) ltac:(cbn; lia)). }
    assert (StringLive : Mem.valid_block m target).
    { destruct TextBytes as (_ & b & pos & Ptr & Bytes). injection Ptr as <- <-.
      apply Mem.perm_valid_block with (ofs := Ptrofs.unsigned ofs) (k := Cur) (p := Readable).
      eapply Mem.loadbytes_range_perm; [exact Bytes|]. lia. }
    exists table, offset, target, ofs.
    assert (Live : forall peer, peer = table \/ peer = target -> Mem.valid_block m peer).
    { intros peer [-> | ->]; assumption. }
    split.
    - eapply output_argument_preserved; [exact (conj (eq_trans ArgRegister (f_equal Some ArgAt)) (conj Word TextBytes))|].
      eapply Mem.unchanged_on_implies; [exact Kept|]. intros peer i Named _. now apply Live.
    - intros peer Named. split; [now apply Live|].
      assert (Private : ~ (Mem.valid_block globals peer \/ peer = eb \/ peer = cell \/ peer = stream)).
      { destruct Named as [-> | ->]; assumption. }
      split; [tauto|]. intros i Ptr. rewrite ErrAt in Ptr. injection Ptr as <- _. tauto. }
  exists finish, ep, globals, m, frame, te', argv, path, cfg, info, after, cell.
  split; [exact At|]. split; [exact Text|]. split; [exact ArgsAfter|].
  split; [exact Config|]. split; [exact Info|]. split; [exact EndFrame|]. split; [exact Image|]. split; [exact ErrnoApart|].
  split; [exact PathApart|].
  split; [exact Loaded|]. split; [exact StdSymbol|]. split; [exact Globals|].
  repeat split; try congruence.
  exists (Vptr stream Ptrofs.zero), text. split; [congruence|]. split; [exact I|].
  split.
  - eapply Mem.load_unchanged_on; [exact Kept| |exact StreamLoad].
    intros ofs Bounds. eapply Mem.valid_block_unchanged_on; [exact Global|].
    exact (Genv.find_symbol_not_fresh _ _ Loaded
      (eq_trans (ProductionStartup.loader_preserves_identifiers program _stderr) StdSymbol)).
  - split.
    2: split; [intros b Valid; eapply Mem.valid_block_unchanged_on; eassumption|
      exact (conj Kept (conj Disjoint (conj InitialLoads (conj Cleanup OutputArgument))))].
    destruct Err as (eb & ofs & Ptr & New & Read & [Writable Aligned]).
    assert (Live : Mem.valid_block m eb).
    { eapply Mem.perm_valid_block. apply Writable with (ofs := Ptrofs.unsigned ofs). cbn; lia. }
    exists eb, ofs. split; [exact Ptr|]. split; [exact Live|]. split; [exact New|]. split.
    + split; [|exact Aligned].
      intros i Range. eapply Mem.perm_unchanged_on; [exact Kept|exact Live|apply Writable; exact Range].
    + rewrite Ptr in Read |- *. cbn [Mem.loadv] in Read |- *.
      eapply Mem.load_unchanged_on; [exact Kept|intros; exact Live|exact Read].
Qed.
