From Coq Require Import Lia List Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ConfigClight ConfigHeap ConfigHeapCalls ConfigOwned
  ProcessCore ProductionExecution ProductionSingleRoot.
From SemFlow Require ProcessLinuxFile ClightLocal ClightStackInit ConfigReadEndStep MainReadParser Observation ProcessSleep ProductionDiagnostics
  ProductionLibc ProductionReadRequests ProductionReaderTaskControl ProductionReaderTaskSearch ProgramLink ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigOwned.task_default.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Local Lemma free_kernel_unsupported ge ptr k m : kernel_unsupported ge (free_request ptr k m).
Proof.
  unfold kernel_unsupported, free_request, free_external, syscall. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Definition linked_destroy := ProgramLink.rename_func ConfigReadEndStep.config_global f_config_destroy.
Definition destroy_symbol := ConfigReadEndStep.config_global _config_destroy.
Local Definition destroy_initialize := Sset _i (Ecast (Econst_int Int.zero tint) tulong).
Local Definition destroy_guard := Sifthenelse (Ebinop Cop.Olt (Etempvar _i tulong) (Etempvar _t'2 tulong) tint) Sskip Sbreak.
Local Definition destroy_check := Ssequence (Sset _t'2 ProductionReaderTaskControl.task_count_expr) destroy_guard.
Local Definition destroy_free := Scall None (Evar _free (Tfunction [tptr tvoid] tvoid cc_default))
  [Ecast (Etempvar _t'1 (tptr tuchar)) (tptr tvoid)].
Local Definition destroy_release := Ssequence (Sset _t'1 ProductionReaderTaskSearch.task_id_member) destroy_free.
Local Definition destroy_body := Ssequence destroy_check destroy_release.
Local Definition destroy_increment := Sset _i (Ebinop Cop.Oadd (Etempvar _i tulong) (Econst_int Int.one tint) tulong).
Local Definition destroy_loop_statement := Sloop destroy_body destroy_increment.
Local Definition destroy_env : Clight.env := PTree.empty _.
Local Definition destroy_temps cfg := PTree.set _config cfg (create_undef_temps (fn_temps linked_destroy)).
Local Definition destroy_loop_head k te m := Clight.State linked_destroy destroy_loop_statement k destroy_env te m.
Local Definition destroy_body_cont k := Kloop1 destroy_body destroy_increment k.
Local Definition destroy_read_temps te count := PTree.set _t'2 (size_word count) te.
Local Definition destroy_free_cont k te ptr := Kcall None linked_destroy destroy_env (PTree.set _t'1 ptr te) (destroy_body_cont k).

Theorem generated_config_destroy_sites :
  fn_body linked_destroy = Ssequence destroy_initialize destroy_loop_statement /\
  match ProgramLink.linked with Some program =>
    PTree.get destroy_symbol (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_destroy)) /\
    PTree.get _free (prog_defmap program) = Some (Gfun free_external)
  | None => False end.
Proof. vm_compute. now split. Qed.

Local Lemma destroy_enters_loop ge cfg k m :
  ProcessLinuxFile.unchanged_c_steps ge (Clight.Callstate (Ctypes.Internal linked_destroy) [cfg] k m)
    (destroy_loop_head k (PTree.set _i (size_word 0) (destroy_temps cfg)) m).
Proof.
  eapply next with (y := Clight.State linked_destroy (Ssequence destroy_initialize destroy_loop_statement)
    k destroy_env (destroy_temps cfg) m).
  { split; [|reflexivity]. apply ClightLocal.step_internal_function, function_entry2_intro.
    - apply Coqlib.list_norepet_nil.
    - vm_compute. repeat (apply Coqlib.list_norepet_cons; [cbn; intuition discriminate |]). apply Coqlib.list_norepet_nil.
    - vm_compute. intros x y X Y Same. subst y. intuition congruence.
    - constructor.
    - reflexivity. }
  eapply next; [split; [apply ClightLocal.step_seq|reflexivity]|].
  eapply next; [|eapply next; [split; [apply ClightLocal.step_skip_seq|reflexivity]|apply done]].
  split; [|reflexivity]. eapply ClightLocal.step_set with (v := size_word 0). econstructor; [constructor|reflexivity].
Qed.

Local Lemma destroy_guard_steps program k te m b ofs i count :
  ProgramLink.linked = Some program -> 0 <= i <= count -> count <= 100 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word count) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (destroy_loop_head k te m)
    (Clight.State linked_destroy (if Z.ltb i count then destroy_release else Sbreak)
      (destroy_body_cont k) destroy_env (destroy_read_temps te count) m).
Proof.
  intros Linked Index Bound Config Idx Load.
  unfold destroy_loop_head, destroy_loop_statement at 1. eapply next; [split; [apply ClightLocal.step_loop|reflexivity]|].
  unfold destroy_body at 1. eapply next; [split; [apply ClightLocal.step_seq|reflexivity]|].
  unfold destroy_check at 1. eapply next; [split; [apply ClightLocal.step_seq|reflexivity]|].
  eapply next; [split; [eapply ClightLocal.step_set with (v := size_word count)|reflexivity]|].
  { eapply ProductionReaderTaskControl.task_eval_count; eassumption. }
  eapply next; [split; [apply ClightLocal.step_skip_seq|reflexivity]|]. fold (destroy_read_temps te count).
  unfold destroy_guard at 1. destruct (Z.ltb i count) eqn:Test.
  all: eapply next;
    [split; [eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Z.ltb i count));
      [eapply eval_Ebinop with (v1 := size_word i) (v2 := size_word count);
        [apply eval_Etempvar; unfold destroy_read_temps; now rewrite PTree.gso by discriminate
        |apply eval_Etempvar, PTree.gss|]
      |rewrite Test; reflexivity] |reflexivity]
    |].
  1,3: change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr count))) = Some (Val.of_bool (Z.ltb i count)));
    unfold Int64.ltu; rewrite !Int64.unsigned_repr by rep_lia;
    destruct (zlt i count); rewrite Test;
    first [reflexivity | apply Z.ltb_lt in Test; lia | apply Z.ltb_ge in Test; lia].
  - eapply next; [split; [apply ClightLocal.step_skip_seq|reflexivity]|apply done].
  - eapply next; [split; [apply ClightLocal.step_break_seq|reflexivity]|apply done].
Qed.

Local Lemma destroy_requests_free program k te m b ofs i a :
  ProgramLink.linked = Some program -> 0 <= i < 100 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  Mem.loadv Mptr m (Vptr b (ProductionReaderTaskSearch.task_search_offset ofs i)) = Some (id_pointer a) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (Clight.State linked_destroy destroy_release (destroy_body_cont k) destroy_env te m)
    (free_request (id_pointer a) (destroy_free_cont k te (id_pointer a)) m).
Proof.
  intros Linked Index Config Idx Load.
  destruct generated_config_destroy_sites as [_ Sites]. rewrite Linked in Sites.
  destruct Sites as [_ FreeSite].
  destruct (MainReadParser.defmap_callable _ _ _ FreeSite) as (fn & Symbol & Found).
  unfold destroy_release. eapply next; [split; [apply ClightLocal.step_seq|reflexivity]|].
  eapply next; [split; [eapply ClightLocal.step_set with (v := id_pointer a)|reflexivity]|].
  { eapply ProductionReaderTaskSearch.task_search_evaluates_id; eassumption. }
  eapply next; [split; [apply ClightLocal.step_skip_seq|reflexivity]|]. eapply next; [|apply done].
  unfold destroy_free, free_request, destroy_free_cont.
  split; [|reflexivity]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tptr tvoid]) (tyres := tvoid) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [apply PTree.gempty|exact Symbol].
    + apply deref_loc_reference. reflexivity.
  - eapply eval_Econs with (v1 := id_pointer a).
    + eapply eval_Ecast with (v1 := id_pointer a); [apply eval_Etempvar, PTree.gss|reflexivity].
    + reflexivity.
    + constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found|congruence].
  - reflexivity.
Qed.

Local Lemma destroy_next_iteration ge k te m a i :
  0 <= i < 100 -> PTree.get _i te = Some (size_word i) ->
  ProcessLinuxFile.unchanged_c_steps ge (Clight.Returnstate Vundef (destroy_free_cont k te (id_pointer a)) m)
    (destroy_loop_head k (PTree.set _i (size_word (i + 1)) (PTree.set _t'1 (id_pointer a) te)) m).
Proof.
  intros Index Idx. unfold destroy_free_cont, destroy_loop_head.
  eapply next; [split; [apply ClightLocal.step_returnstate|reflexivity]|].
  unfold destroy_body_cont. eapply next; [split; [apply ClightLocal.step_skip_or_continue_loop1; now left|reflexivity]|].
  eapply next; [split; [eapply ClightLocal.step_set with (v := size_word (i + 1))|reflexivity]|].
  { unfold destroy_increment. eapply eval_Ebinop with (v1 := size_word i) (v2 := Vint Int.one).
    - apply eval_Etempvar. cbn [Clight.set_opttemp]. now rewrite PTree.gso by discriminate.
    - constructor.
    - change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (size_word (i + 1))).
      unfold Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
  eapply next; [split; [apply ClightLocal.step_skip_loop2|reflexivity]|apply done].
Qed.

Local Lemma destroy_return_steps ge k te m :
  is_call_cont k ->
  ProcessLinuxFile.unchanged_c_steps ge (Clight.State linked_destroy Sbreak (destroy_body_cont k) destroy_env te m)
    (Clight.Returnstate Vundef k m).
Proof.
  intro Call. eapply next; [split; [apply ClightLocal.step_break_loop1|reflexivity]|].
  eapply next; [split; [apply ClightLocal.step_skip_call; [exact Call|reflexivity]|reflexivity]|apply done].
Qed.

Local Lemma destroy_loads_owned_id jm b ofs tasks i R :
  0 <= i < Zlength tasks ->
  (task_array Tsh tasks (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) (Vptr b (ProductionReaderTaskSearch.task_search_offset ofs i)) =
    Some (id_pointer (id_storage (Znth i tasks))).
Proof.
  intros Index Own. set (cfg := Vptr b ofs) in *.
  rewrite (expose_task Tsh tasks cfg i Index) in Own.
  apply (ProductionReaderTaskSearch.task_search_loads_owned_id jm b ofs i (Znth i tasks) TT).
  fold cfg. eapply WritevMemory.use_derives; [|exact Own].
  cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Section ClosedHeap.
Context {detached : bool} {ledger_ok : list Observation.Resource -> Prop}.

Local Lemma closed_free_enabled points program call ep ptr k m s rest m' :
  single_root_at detached ledger_ok None call ep (free_request ptr k m) s -> input_stream (libc s) = None ->
  free_call (allocations (libc s)) (free_request ptr k m) rest (Clight.Returnstate Vundef k m') ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Root Closed Free.
  set (request := free_request ptr k m).
  set (pid := root_pid call).
  set (p := process None ep (Running request)).
  set (updated := libc_state None (diagnostics (libc s)) rest).
  set (after := ProductionLibc.update_libc s pid p (Clight.Returnstate Vundef k m') None updated).
  assert (Present : current_process s pid = Some p).
  { unfold current_process, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Invisible : visible_mapping s (Some pid) = None).
  { unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Root). now destruct (uses_shared_view s (Some pid)). }
  exists (ExternalEvent pid ExternalOK), after. split; [reflexivity|].
  eapply ProductionExternal; [exact Present|reflexivity| | |].
  - unfold pid. rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - unfold after, ProductionLibc.update_libc. reflexivity.
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc external_call].
    do 4 right. left. split; [reflexivity|]. unfold after.
    eapply ProductionLibc.ScheduledLibc with (before := request) (imported := m).
    + exact Present.
    + reflexivity.
    + now rewrite Invisible.
    + apply ProductionLibc.ReleaseAfterRead; assumption.
    + now rewrite Invisible.
Qed.

(* Both callers run the same destructor. The parser still tracks its external
   oracle. After fork the physical ownership and the actual libc ledger suffice
   to identify every free, without requiring the ghost head of the whole rmap. *)
Record ReleaseContract := {
  token : list IdAllocation -> mpred;
  matches : list IdAllocation -> juicy_mem -> Prop;
  distinct : forall ids jm, matches ids jm -> NoDup (map id_block ids);
  release : forall jm a ids (R : mpred) k,
    0 < id_size a -> matches (a :: ids) jm ->
    (allocation_at a * (token (a :: ids) * R))%logic (m_phi jm) ->
    exists m' jm', free_call (a :: ids) (free_request (id_pointer a) k (m_dry jm))
      ids (Clight.Returnstate Vundef k m') /\ m_dry jm' = m' /\ matches ids jm' /\ (token ids * R)%logic (m_phi jm')
}.
Definition oracle_release : ReleaseContract :=
  {| token := heap_ids; matches := heap_matches; distinct := fun _ _ H => proj2 (proj2 H);
     release := free_call_realizes_contract |}.
Definition physical_release : ReleaseContract.
Proof.
  refine {| token := fun _ => TT; matches := fun ids _ => NoDup (map id_block ids);
    distinct := fun _ _ H => H; release := _ |}.
  intros jm a ids R k Size Unique Own.
  destruct (free_call_preserves_frame jm a ids _ k Size Own) as (m & Freed & Call & Frame).
  exists m, (free_juicy_mem jm m _ _ _ Freed). refine (conj Call (conj eq_refl (conj _ Frame))).
  inversion Unique. assumption.
Defined.

Context (contract : ReleaseContract).
Local Notation ledger := (matches contract).
Local Notation receipt := (token contract).

Theorem fair_closed_free_reply points program call run ep a rest k jm (R : mpred) n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  0 < id_size a -> ledger (a :: rest) jm ->
  (allocation_at a * (receipt (a :: rest) * R))%logic (m_phi jm) ->
  single_root_at detached ledger_ok None call ep (free_request (id_pointer a) k (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = a :: rest ->
  exists j after, (n < j)%nat /\
    single_root_at detached ledger_ok None call ep (Clight.Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = rest /\ ledger rest after /\
    (receipt rest * R)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  intros Linked Exec Fairly Size Heap Own Root Closed NoOutput Ledger.
  destruct (release contract jm a rest R k Size Heap Own) as (m' & after & Free & Dry & AfterHeap & Frame).
  set (request := free_request (id_pointer a) k (m_dry jm)).
  set (P := fun s => input_stream (libc s) = None /\ output_handle s = None /\ allocations (libc s) = a :: rest).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' (In & Out & Ids) (_ & _ & Libc & _ & Handle & _ & Sem & _). unfold P.
    exact (conj (eq_trans (f_equal input_stream Libc) In)
      (conj (eq_trans Handle Out) (eq_trans (f_equal allocations Libc) Ids))). }
  assert (Enabled : forall s, single_root_at detached ledger_ok None call ep request s -> P s ->
    pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here (In & _ & Ids).
    exact (closed_free_enabled points program call ep (id_pointer a) k (m_dry jm) s rest m'
      Here In (eq_rect_r (fun ids => free_call ids request rest (Clight.Returnstate Vundef k m')) Free Ids)). }
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Fairly
    (free_kernel_unsupported _ _ _ _) Preserve Enabled Root (conj Closed (conj NoOutput Ledger)))
    as (j & reply & Later & Before & (In & Out & Ids) & (DiskIn & DiskOut & _ & Acquired & _ & _ & Sem & _) & _ & External).
  set (p := process None ep (Running request)).
  assert (Present : current_process (at_state run j) (root_pid call) = Some p).
  { unfold current_process. rewrite (root_processes _ _ _ _ Before). apply PTree.gss. }
  destruct (ProductionReadRequests.linux_external_returns_closed_free _ _ _ _ _ _ _ _ _ _ Present eq_refl
    (root_no_mapping _ _ _ _ Before) Out In External) as (remaining & actual & _ & Released & Updated).
  rewrite Ids in Released.
  destruct (free_head_effect _ _ _ _ _ (distinct contract _ _ Heap) Released) as (-> & Actual).
  inversion Free as [old new continuation before after' ptr Release]; subst.
  destruct (free_head_effect _ _ _ _ _ (distinct contract _ _ Heap) Release) as (_ & Expected).
  assert (actual = m_dry after) as -> by congruence.
  exists (S j), after. split; [lia|]. rewrite Updated. split.
  - unfold ProductionLibc.update_libc. rewrite merge_without_mapping by (exact (root_no_mapping _ _ _ _ Before) || reflexivity).
    rewrite (root_not_detached _ _ _ _ Before).
    constructor; cbn [host_of runtime ProcessSleep.timed_process_host update_life replace_processes processes parent_pid errno_cell].
    + exact (root_invocation _ _ _ _ Before).
    + change (PTree.set (root_pid call) (process None ep (Running (Clight.Returnstate Vundef k (m_dry after))))
        (processes (host_of (at_state run j))) =
        PTree.set (root_pid call) (process None ep (Running (Clight.Returnstate Vundef k (m_dry after)))) (PTree.empty _)).
      now rewrite (root_processes _ _ _ _ Before), PTree.set2.
    + reflexivity.
    + exact (root_no_timer _ _ _ _ Before).
    + exact (root_no_output _ _ _ _ Before).
    + reflexivity.
    + exact (root_input_ledger _ _ _ _ Before).
  - unfold ProductionLibc.update_libc. exact (conj eq_refl (conj Out (conj eq_refl
      (conj AfterHeap (conj Frame (conj DiskIn (conj DiskOut (conj Acquired Sem)))))))).
Qed.

Section ScheduledDestroy.
Context (program : Clight.program) (run : ConcreteRun) (k : Clight.cont)
  (b : block) (ofs : ptrofs) (tasks : list TaskFields) (R : mpred).

Let cfg := Vptr b ofs.
Let count := Zlength tasks.
Let cells := (task_count Tsh count cfg * (task_array Tsh tasks cfg * R))%logic.
Let owned_at ids := (receipt ids * (owned ids * cells))%logic.
Hypothesis Linked : ProgramLink.linked = Some program.
(* This interface separates the read-only Clight loop from its scheduling
   and free rules, including the case where munmap left a live view. *)
Variable position : Clight.state -> ProductionState -> Prop.
Hypothesis advance : forall source target, ProcessLinuxFile.unchanged_c_steps (globalenv program) source target ->
  forall n, position source (at_state run n) -> exists j, (n <= j)%nat /\ position target (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Hypothesis release_head : forall a rest k jm (R : mpred) n,
  0 < id_size a -> ledger (a :: rest) jm ->
  (allocation_at a * (receipt (a :: rest) * R))%logic (m_phi jm) ->
  position (free_request (id_pointer a) k (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = a :: rest ->
  exists j after, (n < j)%nat /\
    position (Clight.Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = rest /\ ledger rest after /\
    (receipt rest * R)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Hypothesis Caller : is_call_cont k.
Hypothesis Bound : 0 <= count <= 100.
Hypothesis Positive : Forall (fun t => 0 < id_size (id_storage t)) tasks.

Local Lemma fair_config_destroy_loop remaining i n te jm :
  (remaining = Z.to_nat (count - i)) -> 0 <= i <= count ->
  PTree.get _config te = Some cfg -> PTree.get _i te = Some (size_word i) ->
  position (destroy_loop_head k te (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = pending tasks i -> ledger (pending tasks i) jm ->
  owned_at (pending tasks i) (m_phi jm) ->
  exists j after, (n <= j)%nat /\ position (Clight.Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\ ledger [] after /\ (receipt [] * cells)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  revert i n te jm. induction remaining as [|remaining IH]; intros i n te jm Rank Index Config Idx Root Closed NoOutput Ledger Heap Own.
  all: assert (LoadCount : Mem.loadv Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word count))
    by (eapply ProductionReaderTaskControl.task_load_owned_count; eapply WritevMemory.use_derives; [|exact Own];
      unfold owned_at, cells, cfg; cancel; try apply VST.msl.seplog.derives_refl).
  all: pose proof (destroy_guard_steps program k te (m_dry jm) b ofs i count Linked Index (proj2 Bound) Config Idx LoadCount) as Guard.
  - assert (i = count) as -> by lia. rewrite Z.ltb_irrefl in Guard.
    assert (Empty : pending tasks count = []).
    { unfold pending, count. now rewrite sublist_nil_gen by lia. }
    rewrite Empty in Ledger, Heap, Own.
    destruct (advance _ _ Guard _ Root)
      as (checked & Later & AtBreak & GuardFrame).
    destruct (advance _ _
      (destroy_return_steps _ _ _ _ Caller) _ AtBreak)
      as (finish & End & Returned & ReturnFrame).
    destruct GuardFrame as (In & Out & Libc & Acq & Handle & _ & Sem & _).
    destruct ReturnFrame as (In' & Out' & Libc' & Acq' & Handle' & _ & Sem' & _).
    exists finish, jm. split; [lia|]. rewrite Libc', Libc, Handle', Handle, In', Out', Acq', In, Out, Acq, Sem', Sem.
    refine (conj Returned (conj Closed (conj NoOutput (conj Ledger (conj Heap (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
    unfold owned_at in Own. cbn [owned map fold_right_sepcon] in Own.
    now rewrite VST.msl.log_normalize.emp_sepcon in Own.
  - assert (More : i < count) by lia. assert (IndexBound : 0 <= i < 100) by lia.
    rewrite (proj2 (Z.ltb_lt _ _) More) in Guard.
    set (a := id_storage (Znth i tasks)).
    assert (Size : 0 < id_size a).
    { unfold a. rewrite Forall_forall in Positive. apply Positive. apply Znth_In. lia. }
    assert (Load : Mem.loadv Mptr (m_dry jm) (Vptr b (ProductionReaderTaskSearch.task_search_offset ofs i)) = Some (id_pointer a)).
    { apply (destroy_loads_owned_id jm b ofs tasks i (receipt (pending tasks i) *
        (owned (pending tasks i) * (task_count Tsh count cfg * R)))%logic); [lia|].
      eapply WritevMemory.use_derives; [|exact Own]. unfold owned_at, cells, cfg. cancel; apply VST.msl.seplog.derives_refl. }
    set (read := destroy_read_temps te count) in *.
    assert (ConfigRead : PTree.get _config read = Some cfg) by (unfold read, destroy_read_temps; now rewrite PTree.gso by discriminate).
    assert (IndexRead : PTree.get _i read = Some (size_word i)) by (unfold read, destroy_read_temps; now rewrite PTree.gso by discriminate).
    pose proof (destroy_requests_free program k read (m_dry jm) b ofs i a Linked IndexBound ConfigRead IndexRead Load) as Release.
    assert (Path : ProcessLinuxFile.unchanged_c_steps (globalenv program) (destroy_loop_head k te (m_dry jm))
      (free_request (id_pointer a) (destroy_free_cont k read (id_pointer a)) (m_dry jm))).
    { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Guard|exact Release]. }
    destruct (advance _ _ Path _ Root)
      as (free_at & Later & AtFree & (In & Out & Libc & Acq & Handle & _ & Sem & _)).
    set (rest := pending tasks (i + 1)).
    rewrite (pending_head tasks i ltac:(lia)) in Ledger, Heap, Own. fold a rest in Ledger, Heap, Own.
    assert (FreeFrame : (allocation_at a * (receipt (a :: rest) * (owned rest * cells)))%logic (m_phi jm)).
    { unfold owned_at in Own. cbn [owned map fold_right_sepcon] in Own.
      eapply WritevMemory.use_derives; [|exact Own]. cancel; apply VST.msl.seplog.derives_refl. }
    destruct (release_head a rest (destroy_free_cont k read (id_pointer a)) jm
      (owned rest * cells)%logic free_at Size Heap FreeFrame AtFree
      ltac:(now rewrite Libc) ltac:(now rewrite Handle) ltac:(now rewrite Libc))
      as (j & after_free & Freed & AtReply & Closed' & Handle' & Ledger' & Heap' & Own' & In' & Out' & Acq' & FreedSem).
    destruct (advance _ _
      (destroy_next_iteration _ k read (m_dry after_free) a i IndexBound IndexRead) _ AtReply)
      as (again & Advances & AtHead & (In'' & Out'' & Libc' & Acq'' & Handle'' & _ & Sem'' & _)).
    assert (Remaining : remaining = Z.to_nat (count - (i + 1))) by lia.
    set (regs := PTree.set _i (size_word (i + 1)) (PTree.set _t'1 (id_pointer a) read)) in AtHead.
    assert (NextConfig : PTree.get _config regs = Some cfg).
    { unfold regs. now do 2 rewrite PTree.gso by discriminate. }
    destruct (IH (i + 1) again regs after_free Remaining ltac:(lia)
      NextConfig (PTree.gss _ _ _) AtHead
      ltac:(now rewrite Libc') ltac:(now rewrite Handle'') ltac:(now rewrite Libc') Heap' Own')
      as (finish & after & End & Returned & FinalClosed & FinalHandle & Empty & FinalHeap & Final & FinalIn & FinalOut & Acquired & FinalSem).
    exists finish, after. split; [lia|]. rewrite FinalSem, Sem'', FreedSem, Sem, FinalIn, FinalOut, Acquired, In'', Out'', Acq'', In', Out', Acq', In, Out, Acq.
    exact (conj Returned (conj FinalClosed (conj FinalHandle (conj Empty (conj FinalHeap (conj Final
      (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
Qed.

Theorem scheduled_destroy_returns jm n :
  position (Clight.Callstate (Ctypes.Internal linked_destroy) [cfg] k (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = map id_storage tasks -> ledger (map id_storage tasks) jm ->
  owned_at (map id_storage tasks) (m_phi jm) ->
  exists j after, (n <= j)%nat /\ position (Clight.Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\ ledger [] after /\ (receipt [] * cells)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  intros Root Closed NoOutput Ledger Heap Own.
  destruct (advance _ _
    (destroy_enters_loop _ cfg k (m_dry jm)) _ Root) as (entered & Later & AtLoop & (In & Out & Libc & Acq & Handle & _ & Sem & _)).
  assert (Start : pending tasks 0 = map id_storage tasks) by (unfold pending; now rewrite sublist_same by lia).
  set (regs := PTree.set _i (size_word 0) (destroy_temps cfg)) in AtLoop.
  assert (Config : PTree.get _config regs = Some cfg).
  { unfold regs, destroy_temps. rewrite PTree.gso by discriminate. apply PTree.gss. }
  destruct (fair_config_destroy_loop (Z.to_nat (count - 0)) 0 entered regs jm eq_refl ltac:(lia)
    Config (PTree.gss _ _ _) AtLoop
    ltac:(now rewrite Libc) ltac:(now rewrite Handle) ltac:(now rewrite Libc, Start)
    ltac:(now rewrite Start) ltac:(now rewrite Start))
    as (finish & after & End & Returned & FinalClosed & FinalHandle & Empty & FinalHeap & Final & FinalIn & FinalOut & Acquired & FinalSem).
  exists finish, after. split; [lia|]. rewrite FinalSem, Sem, FinalIn, FinalOut, Acquired, In, Out, Acq.
  exact (conj Returned (conj FinalClosed (conj FinalHandle (conj Empty (conj FinalHeap (conj Final
    (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
Qed.
End ScheduledDestroy.

Local Lemma destroy_ordinary ge source target : ProcessLinuxFile.unchanged_c_steps ge source target ->
  ClightStackInit.ordinary_steps ge source target.
Proof. induction 1 as [|s t u [Move _] Rest IH]; [constructor|eapply next; eassumption]. Qed.

Section DestroyLoop.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point)
  (program : Clight.program) (call : Invocation) (run : ConcreteRun) (ep : val) (k : Clight.cont)
  (b : block) (ofs : ptrofs) (tasks : list TaskFields) (R : mpred).

Let cfg := Vptr b ofs.
Let ext := ProductionDiagnostics.linux_integration points.
Let count := Zlength tasks.
Let cells := (task_count Tsh count cfg * (task_array Tsh tasks cfg * R))%logic.
Let owned_at ids := (receipt ids * (owned ids * cells))%logic.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program ext call run.
Hypothesis Fairly : fairly_scheduled program ext call run.
Hypothesis Caller : is_call_cont k.
Hypothesis Bound : 0 <= count <= 100.
Hypothesis Positive : Forall (fun t => 0 < id_size (id_storage t)) tasks.

Theorem fair_config_destroy_returns jm n :
  single_root_at detached ledger_ok None call ep (Clight.Callstate (Ctypes.Internal linked_destroy) [cfg] k (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = map id_storage tasks -> ledger (map id_storage tasks) jm ->
  owned_at (map id_storage tasks) (m_phi jm) ->
  exists j after, (n <= j)%nat /\ single_root_at detached ledger_ok None call ep (Clight.Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\ ledger [] after /\ (receipt [] * cells)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  eapply (scheduled_destroy_returns program run k b ofs tasks R Linked (single_root_at detached ledger_ok None call ep));
    [| |exact Caller|exact Bound|exact Positive].
  - intros source target Path. exact (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
      (destroy_ordinary _ _ _ Path)).
  - intros a rest cont start frame i. exact (fair_closed_free_reply points program call run ep a rest cont start frame i
      Linked Exec Fairly).
Qed.
End DestroyLoop.
End ClosedHeap.

Theorem empty_config_destroy_returns program b k m :
  ProgramLink.linked = Some program -> is_call_cont k ->
  Mem.load Mint64 m b 32 = Some (size_word 0) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (Clight.Callstate (Ctypes.Internal linked_destroy) [Vptr b Ptrofs.zero] k m)
    (Clight.Returnstate Vundef k m).
Proof.
  intros Linked Caller Count. apply destroy_ordinary.
  eapply clos_rt_rt1n. eapply rt_trans; [apply clos_rt1n_rt, destroy_enters_loop|].
  apply clos_rt1n_rt.
  set (cfg := Vptr b Ptrofs.zero).
  set (te := PTree.set _i (size_word 0) (destroy_temps cfg)).
  assert (Config : PTree.get _config te = Some cfg).
  { unfold te, destroy_temps. rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Load : Mem.loadv Mint64 m (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr 32))) = Some (size_word 0))
    by exact Count.
  pose proof (destroy_guard_steps program k te m b Ptrofs.zero 0 0 Linked ltac:(lia) ltac:(lia)
    Config (PTree.gss _ _ _) Load) as Guard.
  eapply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Guard|].
  exact (destroy_return_steps _ _ _ _ Caller).
Qed.
