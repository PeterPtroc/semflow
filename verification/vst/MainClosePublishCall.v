From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ClightControl MainClight MainClose MainCloseFlag MainWait.
From SemFlow Require ClightLocal Ipc IpcClight IpcCreateInit MainChildCounts MainCloseEntry MainReapProducer
  ProcessLinuxFile ProgramLink Protocol ScalarArray TraceCall TraceEvent TraceRecordProof TraceRecordWrite WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition code := MainReapProducer.close_fun.
Definition lane (typ : bool) := if typ then Protocol.B else Protocol.A.
Definition close_publish_func := ProgramLink.rename_func IpcCreateInit.ipc_global IpcClight.f_ipc_publish.
Local Definition publish_types := [tint; tint; tuint].
Local Definition group_index := Ebinop Oadd (Econst_int (Int.repr 2) tint) (Etempvar _type tint) tint.
Local Definition groups := Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _group_count (tarray tuint 4).
Local Definition count_expr := Ederef (Ebinop Oadd groups group_index (tptr tuint)) tuint.
Local Definition publish_temps run cfg typ sid b n := PTree.set _t'4 (vint n)
  (PTree.set _t'3 (Vint sid) (MainCloseFlag.with_shared run cfg typ sid b)).
Definition close_publish_cont k run cfg typ sid b n := Kcall (Some _t'2) code empty_env
  (publish_temps run cfg typ sid b n) (Kseq (Sreturn (Some (Etempvar _t'2 tint))) k).
Definition at_ipc_publish k sid typ n m :=
  Callstate (Internal close_publish_func) [Vint sid; vint (Ipc.lane_number (lane typ)); vint n] k m.

Local Lemma linked_publish_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) _ipc_publish = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Internal close_publish_func)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma load_consumer_count jm cfg typ pa pb ca cb F :
  app_pred (counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb * F)%logic (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) cfg (4 + 4 * (2 + Ipc.lane_number (lane typ))) =
    Some (vint (consumer_count (lane typ) ca cb)).
Proof.
  intro Owned. unfold counts_at in Owned.
  set (base := Vptr cfg Ptrofs.zero) in *.
  set (values := map vint [pa; pb; ca; cb]) in *.
  set (path := [StructField _group_count]) in *.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_config path values base) Owned) as Facts.
  destruct Facts as (part & rest & _ & [Field _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Field.
  change (app_pred (data_at Tsh (tarray tuint 4) values (Vptr cfg (Ptrofs.repr 4)) * F)%logic (m_phi jm)) in Owned.
  set (i := 2 + Ipc.lane_number (lane typ)).
  assert (Range : 0 <= i < 4) by (unfold i; destruct typ; cbn; lia).
  exact (@ScalarArray.load_owned_array_cell MainWait.CompSpecs jm tuint Mint32 4 values cfg (Ptrofs.repr 4) i
    (vint (consumer_count (lane typ) ca cb)) F (conj eq_refl I) Range eq_refl eq_refl eq_refl eq_refl
    ltac:(destruct typ; apply JMeq_refl) ltac:(discriminate) Owned).
Qed.

Local Lemma linked_group_layout :
  match ProgramLink.linked with Some program =>
    TraceRecordWrite.member_at (globalenv program) _Config _group_count 4
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma eval_consumer_count program te m cfg typ n :
  ProgramLink.linked = Some program -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _type = Some (vint (Ipc.lane_number (lane typ))) ->
  Mem.load Mint32 m cfg (4 + 4 * (2 + Ipc.lane_number (lane typ))) = Some (vint n) ->
  @Clight.eval_expr (globalenv program) empty_env te m count_expr (vint n).
Proof.
  intros Linked Cfg Kind Load. pose proof linked_group_layout as Layout. rewrite Linked in Layout.
  set (i := 2 + Ipc.lane_number (lane typ)).
  unfold count_expr. eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr (4 + 4*i)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr cfg (Ptrofs.repr 4)) (v2 := vint i).
    + unfold groups. eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr 4) (bf := Full).
      * change (Ptrofs.repr 4) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4)).
        eapply TraceRecordWrite.eval_member; [exact Layout | exact Cfg].
      * apply deref_loc_reference. reflexivity.
    + unfold group_index. eapply eval_Ebinop with (v1 := vint 2) (v2 := vint (Ipc.lane_number (lane typ)));
       [constructor | now apply eval_Etempvar | now destruct typ].
    + now destruct typ.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
    cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (unfold i; destruct typ; cbn; rep_lia). exact Load.
Qed.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_close_calls_publish program k jm run cfg typ sid b pa pb ca cb F :
  let run_ptr := Vptr run Ptrofs.zero in
  let cfg_ptr := Vptr cfg Ptrofs.zero in
  let n := consumer_count (lane typ) ca cb in
  ProgramLink.linked = Some program ->
  app_pred (TraceEvent.semid_cell sid run_ptr * (counts_at Tsh cfg_ptr pa pb ca cb * F))%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (after_close_flag k run_ptr cfg_ptr typ sid b (m_dry jm))
    (at_ipc_publish (close_publish_cont k run_ptr cfg_ptr typ sid b n) sid typ n (m_dry jm)).
Proof.
  cbn zeta. intros Linked Owned.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (cfg_ptr := Vptr cfg Ptrofs.zero) in *.
  set (n := consumer_count (lane typ) ca cb) in *.
  set (regs := MainCloseFlag.with_shared run_ptr cfg_ptr typ sid b).
  set (with_sid := PTree.set _t'3 (Vint sid) regs).
  pose proof TraceCall.trace_linked_layout as Layout. rewrite Linked in Layout.
  pose proof linked_publish_symbol as Symbols. rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  assert (Run : regs ! _run = Some run_ptr).
  { unfold regs, MainCloseFlag.with_shared, MainCloseFlag.locked_regs, MainCloseEntry.close_temps.
    do 5 rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Cfg : with_sid ! _config = Some cfg_ptr).
  { unfold with_sid, regs, MainCloseFlag.with_shared, MainCloseFlag.locked_regs, MainCloseEntry.close_temps.
    do 5 rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Kind : with_sid ! _type = Some (vint (Ipc.lane_number (lane typ)))).
  { unfold with_sid, regs, MainCloseFlag.with_shared, MainCloseFlag.locked_regs, MainCloseEntry.close_temps.
    do 4 rewrite PTree.gso by discriminate. rewrite PTree.gss. now destruct typ. }
  assert (CfgOwn : app_pred (counts_at Tsh cfg_ptr pa pb ca cb * (TraceEvent.semid_cell sid run_ptr * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  pose proof (TraceCall.eval_trace_semid _ regs jm run sid Layout Run
    (TraceCall.load_owned_trace_semid jm run sid _ Owned)) as Semid.
  pose proof (eval_consumer_count program with_sid (m_dry jm) cfg typ n Linked Cfg Kind
    (load_consumer_count jm cfg typ pa pb ca cb _ CfgOwn)) as Count.
  unfold after_close_flag. fold regs. skip. do 2 seq.
  control ltac:(eapply ClightLocal.step_set; exact Semid). skip. seq.
  control ltac:(eapply ClightLocal.step_set; exact Count). skip.
  unfold at_ipc_publish, close_publish_cont, publish_temps. fold regs with_sid.
  eapply Relation_Operators.rt1n_trans; [split |].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := publish_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity].
    + unfold publish_types. eapply eval_Econs with (v1 := Vint sid);
        [apply eval_Etempvar; unfold with_sid; rewrite PTree.gso by discriminate; apply PTree.gss | reflexivity |].
      eapply eval_Econs with (v1 := vint (Ipc.lane_number (lane typ)));
        [apply eval_Etempvar; now rewrite PTree.gso by discriminate | reflexivity |].
      eapply eval_Econs with (v1 := vint n); [apply eval_Etempvar, PTree.gss | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - reflexivity.
  - apply rt1n_refl.
Qed.

Theorem close_publish_result_path ge k run cfg typ sid b n r :
  control_path ge
    (Returnstate (Vint r) (close_publish_cont k run cfg typ sid b n))
    (Returnstate (Vint r) (call_cont k)).
Proof.
  unfold close_publish_cont. next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint r); [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]).
  apply rt1n_refl.
Qed.

Theorem linked_close_returns_publish_result ge k run cfg typ sid b n r m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint r) (close_publish_cont k run cfg typ sid b n) m)
    (Returnstate (Vint r) (call_cont k) m).
Proof. exact (control_path_at _ _ _ m (close_publish_result_path ge k run cfg typ sid b n r)). Qed.
