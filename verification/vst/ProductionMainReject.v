From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigActors ConfigHeapCalls ConfigOwned ConfigReadCaller
  ConfigReadPrefix ConfigReadState ConfigTask ConfigWords InitialMemoryFrame MainCleanupEntry MainCleanupTrace MainClose MainInput
  MainIpcReturn MainMmap MainReadParser MmapGuard ProductionComposition ProductionConfigDestroy ProductionConfigStorage ProductionDiagnostics
  ProductionMainRead ProductionReadOpen ProductionReaderBindings ProductionReaderClose ProductionReaderEnd ProductionReaderLine
  ProductionReaderStart ProgramLink WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic_derives.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Local Definition minus_one := Eunop Oneg (Econst_int Int.one tint) tint.
Local Definition not_minus_one tmp := Ebinop One (Etempvar tmp tint) minus_one tint.
Local Definition reset_flag tmp := Sset tmp (Econst_int Int.zero tint).
Local Definition cleanup_warning flag warn := Sifthenelse (Etempvar flag tint) warn Sskip.
Local Definition optional_cleanup test action flag warn :=
  Ssequence (Sifthenelse test action (reset_flag flag)) (cleanup_warning flag warn).
Local Definition loaded_cleanup tmp load test action flag warn :=
  Ssequence (Ssequence (Sset tmp load) (Sifthenelse test action (reset_flag flag))) (cleanup_warning flag warn).

Local Definition skip_remove action warn :=
  loaded_cleanup _t'21 MainIpcReturn.semid_expr (not_minus_one _t'21) action _t'9 warn.
Local Definition skip_trace action warn :=
  loaded_cleanup _t'19 (Evar _all_reaped tbool) (Etempvar _t'19 tbool) action _t'11 warn.
Local Definition skip_unmap action warn :=
  loaded_cleanup _t'17 MainMmap.run_shared (MmapGuard.guard_expr false _t'17 MainClose.t_shared) action _t'13 warn.
Local Definition skip_close action warn :=
  optional_cleanup (not_minus_one _output_fd) action _t'15 warn.

Local Definition destroy_args := [tptr MainInput.t_config].
Local Definition destroy_call := Scall None
  (Evar ProductionConfigDestroy.destroy_symbol (Tfunction destroy_args tvoid cc_default))
  [Eaddrof (Evar _config MainInput.t_config) (tptr MainInput.t_config)].
Local Definition return_result := Sreturn (Some (Etempvar _result tint)).

Definition main_destroy_cont le te :=
  Kcall None ProductionMainRead.main_code le te (Kseq return_result (Kseq ProductionMainRead.main_tail Kstop)).
Definition main_destroy_request le te cfg m :=
  Callstate (Internal ProductionConfigDestroy.linked_destroy) [Vptr cfg Ptrofs.zero] (main_destroy_cont le te) m.

Theorem generated_main_reject_cleanup :
  exists remove remove_warn trace trace_warn unmap unmap_warn close close_warn,
    find_label _cleanup (fn_body ProductionMainRead.main_code) Kstop =
      Some (skip_remove remove remove_warn, Kseq MainCleanupEntry.after_remove_cleanup (Kseq ProductionMainRead.main_tail Kstop)) /\
    MainCleanupEntry.after_remove_cleanup =
      Ssequence (skip_trace trace trace_warn)
        (Ssequence (skip_unmap unmap unmap_warn)
          (Ssequence (skip_close close close_warn) (Ssequence destroy_call return_result))).
Proof. vm_compute. do 8 eexists. split; reflexivity. Qed.

Local Lemma disabled_cleanup_steps ge fn le te k m test action flag warn :
  ClightLocal.ordinary_step ge (State fn (Sifthenelse test action (reset_flag flag))
    (Kseq (cleanup_warning flag warn) k) le te m)
    (State fn (reset_flag flag) (Kseq (cleanup_warning flag warn) k) le te m) ->
  ClightStackInit.ordinary_steps ge
    (State fn (Sifthenelse test action (reset_flag flag)) (Kseq (cleanup_warning flag warn) k) le te m)
    (State fn Sskip k le (PTree.set flag (Vint Int.zero) te) m).
Proof.
  intro Branch. eapply next; [exact Branch |].
  unfold reset_flag. eapply next; [apply ClightLocal.step_set; constructor |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done].
  unfold cleanup_warning. eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity].
Qed.

Lemma linked_main_cleanup_sizes program :
  ProgramLink.linked = Some program ->
  @Ctypes.sizeof (globalenv program) MainInput.t_config = 3080 /\
  @Ctypes.sizeof (globalenv program) MainClose.t_run = 16 /\
  @Ctypes.sizeof (globalenv program) tbool = 1.
Proof.
  assert (Sizes : match ProgramLink.linked with Some p =>
    @Ctypes.sizeof (globalenv p) MainInput.t_config = 3080 /\
    @Ctypes.sizeof (globalenv p) MainClose.t_run = 16 /\
    @Ctypes.sizeof (globalenv p) tbool = 1 | None => False end)
    by (vm_compute; auto).
  intro Linked. now rewrite Linked in Sizes.
Qed.

Lemma main_cleanup_layout :
  PTree.get _run ProductionMainRead.main_types = Some MainClose.t_run /\
  PTree.get _all_reaped ProductionMainRead.main_types = Some tbool /\
  PTree.get ProductionConfigDestroy.destroy_symbol ProductionMainRead.main_types = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma main_cleanup_registers program le te before m :
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before m ->
  ProductionMainRead.main_cleanup_initialized le te m ->
  exists run reaped,
    PTree.get _run le = Some (run, MainClose.t_run) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    PTree.get ProductionConfigDestroy.destroy_symbol le = None /\
    Mem.load Mint32 m run 8 = Some (Vint Int.mone) /\
    Mem.load Mptr m run 0 = Some MmapGuard.map_failed_value /\
    Mem.load Mbool m reaped 0 = Some (Vint Int.zero).
Proof.
  intros Stack Cleanup. destruct main_cleanup_layout as (Run & Reaped & Global).
  destruct (Stack _ _ Run) as (run & RunAt & _ & _).
  destruct (Stack _ _ Reaped) as (reaped & ReapedAt & _ & _).
  destruct Cleanup as [Layout _ _ Loads].
  assert (DestroySymbol : PTree.get ProductionConfigDestroy.destroy_symbol le = None).
  { specialize (Layout ProductionConfigDestroy.destroy_symbol). rewrite Global in Layout.
    destruct (PTree.get ProductionConfigDestroy.destroy_symbol le) as [[b ty]|]; [discriminate|reflexivity]. }
  exists run, reaped. refine (conj RunAt (conj ReapedAt (conj DestroySymbol (conj _ (conj _ _))))).
  - exact (Loads (_run, 8, Mint32) _ ltac:(simpl; auto) _ _ RunAt).
  - exact (Loads (_run, 0, Mptr) _ ltac:(simpl; auto) _ _ RunAt).
  - exact (Loads (_all_reaped, 0, Mbool) _ ltac:(simpl; auto) _ _ ReapedAt).
Qed.

Local Lemma minus_one_guard_false ge fn le te k m tmp yes no :
  PTree.get tmp te = Some (Vint Int.mone) ->
  ClightLocal.ordinary_step ge (State fn (Sifthenelse (not_minus_one tmp) yes no) k le te m)
    (State fn no k le te m).
Proof.
  intro Value. eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [|reflexivity].
  eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone).
  - now apply eval_Etempvar.
  - eapply eval_Eunop; [constructor | reflexivity].
  - reflexivity.
Qed.

Local Ltac control step := eapply next; [step |].
Local Ltac sequence := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac disabled step :=
  eapply ProductionMainRead.ordinary_steps_trans; [apply disabled_cleanup_steps; step |].

Local Lemma main_empty_cleanup_calls_destroy program le te m cfg run reaped k :
  call_cont k = Kstop -> ProgramLink.linked = Some program ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get _all_reaped le = Some (reaped, tbool) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None ->
  PTree.get _output_fd te = Some (Vint Int.mone) -> PTree.get _result te = Some (Vint Int.one) ->
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) ->
  Mem.load Mptr m run 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool m reaped 0 = Some (Vint Int.zero) ->
  exists regs, PTree.get _result regs = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv program)
      (State ProductionMainRead.main_code (Sgoto _cleanup) k le te m)
      (main_destroy_request le regs cfg m).
Proof.
  intros K Linked Config Run Reaped DestroyGlobal Output Result Semid Shared AllReaped.
  pose proof ProductionConfigDestroy.generated_config_destroy_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as [At _].
  destruct (MainReadParser.defmap_callable _ _ _ At) as (fn & Symbol & Function).
  destruct generated_main_reject_cleanup as
    (remove & remove_warn & trace & trace_warn & unmap & unmap_warn & close & close_warn & Label & Cleanup).
  eexists. split; [shelve |].
  control ltac:(eapply ClightLocal.step_goto; rewrite K; exact Label).
  unfold skip_remove, loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.repr 8) (bf := Full);
    [now apply MainIpcReturn.eval_semid_lhs | apply deref_loc_value with (chunk := Mint32); [reflexivity | exact Semid]]).
  skip. disabled ltac:(apply minus_one_guard_false, PTree.gss). skip.
  rewrite Cleanup. sequence. unfold skip_trace, loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Elvalue with (loc := reaped) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_local | apply deref_loc_value with (chunk := Mbool); [reflexivity | exact AllReaped]]).
  skip. disabled ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  sequence. unfold skip_unmap, loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := MmapGuard.map_failed_value);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full);
    [now apply MainMmap.eval_run_shared | apply deref_loc_value with (chunk := Mptr); [reflexivity | exact Shared]]).
  skip. disabled ltac:(apply MmapGuard.failed_guard_uses_stock_step, PTree.gss). skip.
  sequence. unfold skip_close, optional_cleanup at 1. sequence.
  disabled ltac:(apply minus_one_guard_false; cbn [set_opttemp]; repeat rewrite PTree.gso by discriminate; exact Output). skip.
  sequence. unfold main_destroy_request, main_destroy_cont, destroy_call.
  eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := destroy_args) (tyres := tvoid) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vptr cfg Ptrofs.zero).
    + now apply eval_Eaddrof, eval_Evar_local.
    + reflexivity.
    + constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Function | congruence].
  - reflexivity.
  Unshelve. cbn [set_opttemp]. repeat rewrite PTree.gso by discriminate. exact Result.
Qed.

Theorem main_read_failure_calls_destroy program le te m cfg run reaped :
  ProgramLink.linked = Some program ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get _all_reaped le = Some (reaped, tbool) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None ->
  PTree.get _output_fd te = Some (Vint Int.mone) -> PTree.get _result te = Some (Vint Int.one) ->
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) ->
  Mem.load Mptr m run 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool m reaped 0 = Some (Vint Int.zero) ->
  exists regs, PTree.get _result regs = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate (Vint Int.mone) (ProductionMainRead.main_read_cont le te) m)
      (main_destroy_request le regs cfg m).
Proof.
  intros Linked Config Run Reaped DestroyGlobal Output Result Semid Shared AllReaped.
  destruct (main_empty_cleanup_calls_destroy program le (PTree.set _t'1 (Vint Int.mone) te) m cfg run reaped
    (Kseq ProductionMainRead.after_read (Kseq ProductionMainRead.main_tail Kstop)) eq_refl Linked Config Run Reaped DestroyGlobal
    ltac:(rewrite PTree.gso by discriminate; exact Output) ltac:(rewrite PTree.gso by discriminate; exact Result)
    Semid Shared AllReaped) as (regs & Status & Path).
  exists regs. split; [exact Status|].
  unfold ProductionMainRead.main_read_cont, ProductionMainRead.read_guard.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
     [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity] | reflexivity]).
  exact Path.
Qed.

Theorem main_returns_result_after_destroy program le te m status after :
  PTree.get _result te = Some (Vint status) ->
  Mem.free_list m (blocks_of_env (globalenv program) le) = Some after ->
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate Vundef (main_destroy_cont le te) m)
    (Returnstate (Vint status) Kstop after).
Proof.
  intros Status Stack. unfold main_destroy_cont. control ltac:(apply ClightLocal.step_returnstate). skip.
  eapply next; [|apply done]. eapply ClightLocal.step_return_1 with (v := Vint status);
    [now apply eval_Etempvar | reflexivity | exact Stack].
Qed.

Local Lemma fair_failure_destroys_config {detached ledger_ok} points program call run ep le st cfg
    gv phase reply jm (R : mpred) n :
  let ext := ProductionDiagnostics.linux_integration points in
  let config := Vptr cfg Ptrofs.zero in
  let ids := ConfigReadState.phase_ids phase in
  let tasks := map ConfigTask.slot (ConfigReadState.phase_tasks phase) in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root_at detached ledger_ok None call ep st
    (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = ids -> ConfigHeapCalls.heap_matches ids jm ->
  (exists accepted, ConfigReadPrefix.prefix_matches accepted phase) ->
  (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells config gv phase reply) * R))%logic
    (m_phi jm) ->
  (exists regs, PTree.get _result regs = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv program) st (main_destroy_request le regs cfg (m_dry jm))) ->
  exists j regs final cap counts actors,
    let rest := (ConfigTask.table_unused (ConfigReadState.phase_tasks phase) config *
      ProductionReaderClose.other_config_cells config gv cap counts actors)%logic in
    (n <= j)%nat /\ PTree.get _result regs = Some (Vint Int.one) /\
    single_root_at detached ledger_ok None call ep (Returnstate Vundef (main_destroy_cont le regs) (m_dry final)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\ ConfigHeapCalls.heap_matches [] final /\
    (ConfigOwned.heap_ids [] * (ConfigOwned.task_count Tsh (Zlength tasks) config *
      (ConfigOwned.task_array Tsh tasks config * (rest * R))))%logic (m_phi final) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fairly Root Closed NoOutput Ledger Heap Prefix Own (regs & Status & Path).
  set (config := Vptr cfg Ptrofs.zero) in *.
  set (tasks := map ConfigTask.slot (ConfigReadState.phase_tasks phase)) in *.
  assert (Ids : ConfigReadState.phase_ids phase = map ConfigOwned.id_storage tasks).
  { unfold ConfigReadState.phase_ids, ConfigTask.known_allocations, ConfigTask.entry_location, tasks.
    now rewrite map_map. }
  destruct (ProductionReaderClose.read_input_return_destroy_frame config gv phase reply R Prefix) as (cap & counts & actors & Frame).
  set (rest := (ConfigTask.table_unused (ConfigReadState.phase_tasks phase) config *
    ProductionReaderClose.other_config_cells config gv cap counts actors)%logic) in *.
  fold tasks in Frame.
  pose proof (WritevMemory.use_derives jm _ _ Frame Own) as Ready.
  destruct Ready as (cells & kept & Joined & [Bounds Owned] & Kept).
  change (0 <= Zlength tasks <= 100 /\ Forall (fun t => 0 < ConfigOwned.id_size (ConfigOwned.id_storage t)) tasks)
    in Bounds. destruct Bounds as [Bound Positive].
  assert (Framed : ((ConfigOwned.task_count Tsh (Zlength tasks) config * ConfigOwned.task_array Tsh tasks config *
    ConfigOwned.heap_ids (map ConfigOwned.id_storage tasks) * ConfigOwned.owned (map ConfigOwned.id_storage tasks)) *
    (rest * R))%logic (m_phi jm)).
  { exists cells, kept. exact (conj Joined (conj Owned Kept)). }
  assert (OwnedAt : (ConfigOwned.heap_ids (map ConfigOwned.id_storage tasks) *
    (ConfigOwned.owned (map ConfigOwned.id_storage tasks) * (ConfigOwned.task_count Tsh (Zlength tasks) config *
      (ConfigOwned.task_array Tsh tasks config * (rest * R)))))%logic (m_phi jm)).
  {
    eapply WritevMemory.use_derives; [|exact Framed].
    cancel; apply VST.msl.seplog.derives_refl. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ Root)
    as (started & Later & AtCall & (In & Out' & Libc & Acq & Handle & _)).
  destruct (ProductionConfigDestroy.fair_config_destroy_returns ProductionConfigDestroy.oracle_release points program call run ep (main_destroy_cont le regs)
    cfg Ptrofs.zero tasks (rest * R)%logic
    Linked Exec Fairly I Bound Positive jm started AtCall
    ltac:(now rewrite Libc) ltac:(now rewrite Handle) ltac:(now rewrite Libc, Ledger, Ids)
    ltac:(now rewrite <- Ids) OwnedAt)
    as (j & final & End & Returned & FinalClosed & FinalHandle & Empty & FinalHeap & Final & FinalIn & FinalOut & Acquired & _).
  exists j, regs, final, cap, counts, actors. split; [lia|]. rewrite FinalIn, FinalOut, Acquired, In, Out', Acq.
  exact (conj Status (conj Returned (conj FinalClosed (conj FinalHandle (conj Empty (conj FinalHeap
    (conj Final (conj eq_refl (conj eq_refl eq_refl))))))))).
Qed.

Theorem fair_failed_read_destroys_config points program call run ep le te cfg runtime_block reaped
    gv phase reply jm (R : mpred) n :
  let ext := ProductionDiagnostics.linux_integration points in
  let config := Vptr cfg Ptrofs.zero in
  let ids := ConfigReadState.phase_ids phase in
  let tasks := map ConfigTask.slot (ConfigReadState.phase_tasks phase) in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root call ep (Returnstate (Vint Int.mone) (ProductionMainRead.main_read_cont le te) (m_dry jm))
    (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = ids -> ConfigHeapCalls.heap_matches ids jm ->
  (exists accepted, ConfigReadPrefix.prefix_matches accepted phase) ->
  (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells config gv phase reply) * R))%logic
    (m_phi jm) ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _run le = Some (runtime_block, MainClose.t_run) ->
  PTree.get _all_reaped le = Some (reaped, tbool) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None ->
  PTree.get _output_fd te = Some (Vint Int.mone) -> PTree.get _result te = Some (Vint Int.one) ->
  Mem.load Mint32 (m_dry jm) runtime_block 8 = Some (Vint Int.mone) ->
  Mem.load Mptr (m_dry jm) runtime_block 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool (m_dry jm) reaped 0 = Some (Vint Int.zero) ->
  exists j regs final cap counts actors,
    let rest := (ConfigTask.table_unused (ConfigReadState.phase_tasks phase) config *
      ProductionReaderClose.other_config_cells config gv cap counts actors)%logic in
    (n <= j)%nat /\ PTree.get _result regs = Some (Vint Int.one) /\
    single_root call ep (Returnstate Vundef (main_destroy_cont le regs) (m_dry final)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\ ConfigHeapCalls.heap_matches [] final /\
    (ConfigOwned.heap_ids [] * (ConfigOwned.task_count Tsh (Zlength tasks) config *
      (ConfigOwned.task_array Tsh tasks config * (rest * R))))%logic (m_phi final) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fairly Root Closed NoOutput Ledger Heap Prefix Own Config Run Reaped Global
    Out Result Semid Shared AllReaped.
  exact (fair_failure_destroys_config points program call run ep le _ cfg gv phase reply jm R n
    Linked Exec Fairly Root Closed NoOutput Ledger Heap Prefix Own
    (main_read_failure_calls_destroy _ _ _ _ _ _ _ Linked Config Run Reaped Global Out Result Semid Shared AllReaped)).
Qed.

Local Lemma fair_main_releases_stack {detached ledger_ok} points program call run ep le te m before n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root_at detached ledger_ok None call ep (Returnstate Vundef (main_destroy_cont le te) m) (at_state run n) ->
  PTree.get _result te = Some (Vint Int.one) ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  ClightStackInit.stack_blocks_disjoint le ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before m ->
  exists j, (n <= j)%nat /\ main_return call (at_state run j) Int.one /\
    single_root_resources (at_state run n) (at_state run j) /\
    exists after, single_root_at detached ledger_ok None call ep (Returnstate (Vint Int.one) Kstop after) (at_state run j).
Proof.
  cbn zeta. intros Linked Exec Fairly Root Result Layout Distinct Stack.
  destruct (ClightStackInit.free_stack_frame _ _ _ _ _ Layout Distinct Stack) as (after & Freed).
  pose proof (main_returns_result_after_destroy _ _ _ _ _ _ Result Freed) as Path.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ Root)
    as (j & Later & Done & Frame).
  exists j. split; [exact Later|]. split.
  - exists (process None ep (Running (Returnstate (Vint Int.one) Kstop after))), after.
    unfold current_process. rewrite (root_processes _ _ _ _ Done). split; [apply PTree.gss|]. auto.
  - split; [exact Frame|now exists after].
Qed.

Local Lemma main_stack_after_destroy program le before original jm cfg (R : mpred) :
  ProgramLink.linked = Some program ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original ->
  (memory_block Tsh 3080 (Vptr cfg Ptrofs.zero) *
    (ProductionReaderStart.main_caller_storage (globalenv program) le original * R))%logic (m_phi jm) ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before (m_dry jm).
Proof.
  intros Linked Config Stack (cells & remaining & Joined & Cells & Remaining) id ty Local.
  destruct (Stack _ _ Local) as (b & At & Fresh & Perm).
  exists b. split; [exact At|]. split; [exact Fresh|].
  destruct (Pos.eq_dec id _config) as [-> | Other].
  - rewrite Config in At. injection At as <- <-.
    destruct (linked_main_cleanup_sizes _ Linked) as (Size & _). rewrite Size.
    exact (InitialMemoryFrame.full_memory_block_range_perm jm cells cfg Ptrofs.zero 3080
      (ex_intro _ remaining Joined) ltac:(lia) Cells).
  - assert (Storage : (ProductionReaderStart.main_caller_storage (globalenv program) le original *
        (R * memory_block Tsh 3080 (Vptr cfg Ptrofs.zero)))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives.
      - cancel; apply VST.msl.seplog.derives_refl.
      - exists remaining, cells. exact (conj (join_comm Joined) (conj Remaining Cells)). }
    destruct (ProductionReaderStart.main_caller_slice_owned _ _ _ _ _ _ _ _ At Other Storage) as (w & Sub & Slice).
    exact (proj1 (InitialMemoryFrame.full_dry_slice_agrees _ _ _ _ _ _ Sub Slice)).
Qed.

From SemFlow Require ProductionMainAccept.
Definition rejected_read call run :=
  exists n ep m, main_return call (at_state run n) Int.one /\
    single_root call ep (Returnstate (Vint Int.one) Kstop m) (at_state run n) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    input_stream (libc (at_state run n)) = None /\ output_handle (at_state run n) = None /\
    allocations (libc (at_state run n)) = [] /\
    (file_handle_count (acquired_resources (at_state run n)) = O \/ ProductionReadOpen.input_open_observed call run).

Theorem fair_read_outcome points program call run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> fairly_scheduled program ext call run ->
  rejected_read call run \/ exists conf records, ProductionComposition.valid_invocation call conf records /\
    ProductionMainAccept.startup_entry program call conf records run.
Proof.
  cbn zeta. intros Exec Fairly.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & mem & block & fn & argv & errno & cell & Link & _)]; exact Link. }
  destruct (ProductionReaderStart.fair_execution_returns_from_initialized_parser _ _ _ _ Exec Fairly) as
    [(n & report & j & ep & m & after & le & te & cfg & info & path & tmps & _ & _ & _ & Root &
      In & Out & Closed & NoOutput & Empty & Config & _ & (before & Stack) & Distinct & Cleanup & Zero & _ & NoAcquisitions) |
     (j & ep & le & te & cfg & info & result & close & phase & reply & file & log & err & jm &
      wb & label & fmt & close_label & before & original & Config & Info & Stack & Distinct & Cleanup &
      Root & In & Out & Closed & NoOutput & Ledger & Classified & Parsed & Heap & Own & _ & InputOpened & CallerMemory)]; cbn zeta in *.
  - left. destruct (main_cleanup_registers _ _ _ _ _ Stack Cleanup) as (run_b & reaped & Run & Reaped & Global & Semid & Shared & All).
    destruct Cleanup as [Layout Output Status _].
    destruct (main_read_failure_calls_destroy _ _ _ _ _ _ _ Linked Config Run Reaped Global Output Status Semid Shared All)
      as (regs & Status' & Path).
    assert (Destroy : ClightStackInit.ordinary_steps (globalenv program)
      (main_destroy_request le regs cfg after) (Returnstate Vundef (main_destroy_cont le regs) after)).
    { apply ProductionConfigDestroy.empty_config_destroy_returns; [exact Linked|exact I|exact Zero]. }
    pose proof (ProductionMainRead.ordinary_steps_trans _ _ _ _ Path Destroy) as CleanupPath.
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly CleanupPath _ Root)
      as (done & _ & Destroyed & (In' & Out' & Lib' & Acq' & Handle' & _)).
    destruct (fair_main_releases_stack _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly Destroyed Status' Layout Distinct Stack)
      as (finish & _ & Returned & (FinalIn & FinalOut & FinalLib & FinalAcq & FinalHandle & _) & final & Final).
    exists finish, ep, final. rewrite FinalIn, In', FinalOut, Out', FinalLib, Lib', FinalHandle, Handle', FinalAcq, Acq', NoAcquisitions.
    exact (conj Returned (conj Final (conj In (conj Out (conj Closed (conj NoOutput (conj Empty (or_introl eq_refl)))))))).
  - set (status := ProductionReaderClose.read_input_final_result result close) in *.
    set (gv := ProductionReaderBindings.parser_globals program) in *.
    set (config := Vptr cfg Ptrofs.zero) in *.
    set (ids := ConfigReadState.phase_ids phase) in *.
    set (entries := ConfigReadState.phase_tasks phase) in *.
    set (extra := ProductionReaderStart.main_caller_storage (globalenv program) le original) in *.
    set (frame := ((ProductionTraceStorage.trace_storage ep * ProductionConfigStorage.initial_config_padding cfg) * (extra * TT))%logic) in *.
    assert (Room : (extra * (TT * TT))%logic = (extra * TT)%logic).
    { f_equal. apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). }
    pose proof (ProductionReaderEnd.reader_finished_prefix _ _ _ _ Classified) as Prefix.
    destruct Classified as [(Zero & conf & records & actors & tasks & Shape & Valid & Exact)|(Failed & _)].
    { right. exists conf,records. split; [exact Valid|].
      subst phase. specialize (Parsed Zero). subst reply. rewrite Zero in Root.
      destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
        (ProductionMainAccept.main_good_read_enters_startup program le te (m_dry jm)) j Root)
        as (n & _ & AtStartup & In' & Out' & Libc & _ & Handle & _).
      exists n, ep, le, te, cfg, info, before, original, jm, file, log, err, actors, tasks, wb, label, fmt, close_label.
      cbn zeta. rewrite In', Out', Libc, Handle.
      refine (conj Config (conj Info (conj Stack (conj Distinct (conj Cleanup (conj AtStartup _)))))).
      refine (conj In (conj Out (conj Closed (conj NoOutput (conj Ledger (conj Heap _)))))).
      destruct (CallerMemory Zero) as (Image & Stats & Argument & Err & Channel).
      exact (conj Exact (conj Own (conj Image (conj Stats (conj Argument (conj Err (conj InputOpened Channel))))))). }
    left.
    rewrite Failed in Root.
    assert (Framed : (ConfigOwned.heap_ids ids *
      (fold_right_sepcon (ProductionReaderLine.reader_result_cells config gv phase reply) * frame))%logic (m_phi jm)).
    { unfold frame. rewrite <- Room.
      eapply WritevMemory.use_derives; [|exact Own].
      unfold ProductionReaderClose.caller_after_close_resources, ProductionReaderClose.caller_config_frame, frame.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    destruct (main_cleanup_registers _ _ _ _ _ Stack Cleanup) as (run_b & reaped & Run & Reaped & Global & Semid & Shared & All).
    destruct Cleanup as [Layout Output Status _].
    assert (SliceStorage : (extra * TT)%logic (m_phi jm)).
    { rewrite <- Room. eapply WritevMemory.use_derives; [|exact Framed]. unfold frame.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    destruct (ProductionReaderStart.main_caller_slice_owned _ _ _ _ _ _ _ _ Run ltac:(discriminate) SliceStorage)
      as (wrun & SubRun & RunSlice).
    destruct (ProductionReaderStart.main_caller_slice_owned _ _ _ _ _ _ _ _ Reaped ltac:(discriminate) SliceStorage)
      as (wreap & SubReap & ReapedSlice).
    destruct (linked_main_cleanup_sizes _ Linked) as (_ & RunSize & ReapedSize).
    rewrite RunSize in RunSlice. rewrite ReapedSize in ReapedSlice.
    pose proof (InitialMemoryFrame.full_dry_slice_load _ _ _ _ _ _ Mint32 8 _
      SubRun RunSlice ltac:(lia) ltac:(cbn; lia) Semid) as Semid'.
    pose proof (InitialMemoryFrame.full_dry_slice_load _ _ _ _ _ _ Mptr 0 _
      SubRun RunSlice ltac:(lia) ltac:(cbn; lia) Shared) as Shared'.
    pose proof (InitialMemoryFrame.full_dry_slice_load _ _ _ _ _ _ Mbool 0 _
      SubReap ReapedSlice ltac:(lia) ltac:(cbn; lia) All) as All'.
    destruct (fair_failed_read_destroys_config points program call run ep le te cfg run_b reaped gv phase reply jm frame j
      Linked Exec Fairly Root Closed NoOutput Ledger Heap Prefix Framed Config Run Reaped Global Output Status Semid' Shared' All')
      as (done & regs & destroyed & cap & counts & actors & _ & Result & Destroyed & Closed' & Handle' & Empty & _
        & Kept & In' & Out' & _).
    cbn zeta in Kept. rewrite Zlength_map in Kept.
    assert (StackCells : (memory_block Tsh 3080 config * (extra * TT))%logic (m_phi destroyed)).
    { rewrite <- Room. eapply WritevMemory.use_derives; [|exact Kept].
      eapply VST.msl.seplog.derives_trans;
        [|exact (ProductionConfigStorage.config_fields_own_stack cfg cap counts actors entries (extra * (TT * TT))%logic)].
      unfold ProductionReaderClose.other_config_cells, ConfigActors.actor_table, ConfigTask.table_used, entries, frame.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    pose proof (main_stack_after_destroy _ _ _ _ _ _ _ Linked Config Stack StackCells) as FinalStack.
    destruct (fair_main_releases_stack _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly Destroyed Result Layout Distinct FinalStack)
      as (finish & _ & Returned & (FinalIn & FinalOut & FinalLib & _ & FinalHandle & _) & final & Final).
    exists finish, ep, final. rewrite FinalIn, In', FinalOut, Out', FinalLib, FinalHandle.
    exact (conj Returned (conj Final (conj In (conj Out (conj Closed' (conj Handle' (conj Empty (or_intror InputOpened)))))))).
Qed.

Theorem fair_execution_rejects_invalid_input points program call run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.invalid_invocation call ->
  exists n ep m, main_return call (at_state run n) Int.one /\
    single_root call ep (Returnstate (Vint Int.one) Kstop m) (at_state run n) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    input_stream (libc (at_state run n)) = None /\ output_handle (at_state run n) = None /\
    allocations (libc (at_state run n)) = [] /\
    (file_handle_count (acquired_resources (at_state run n)) = O \/ ProductionReadOpen.input_open_observed call run).
Proof.
  cbn zeta. intros Exec Fairly Invalid.
  destruct (fair_read_outcome _ _ _ _ Exec Fairly) as [Done|(conf & records & Valid & _)]; [exact Done|].
  exact (False_rect _ (Invalid conf records Valid)).
Qed.
