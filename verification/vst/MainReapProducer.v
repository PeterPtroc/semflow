From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import MainClight MainReapStart MainReapTraceReturn ProcessCore ProcessSequential ProcessSleep ProcessWritev TraceRecordProof WaitStatus.
From SemFlow Require ClightControl ClightLocal ClightPrivateArray IpcMutexComposition MainChildCounts MainChildEntry MainClose MainIpcReturn MainMmap
  MainForkEntry MainReapEntry MainReapReport MainReapSearch MainWait ProcessLinuxFile ProgramLink ScalarArray TraceRecordWrite WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Local Definition code := MainIpcReturn.linked_run_children.
Local Definition after_status := MainReapTraceReturn.checked_code_success.
Local Definition producer_branch := match after_status with
  | Ssequence (Ssequence (Ssequence _ (Sifthenelse _ body _)) _) _ => body
  | _ => Sskip end.
Local Definition nonproducer_branch := match after_status with
  | Ssequence (Ssequence (Ssequence _ (Sifthenelse _ _ body)) _) _ => body
  | _ => Sskip end.
Local Definition close_guard := match after_status with
  | Ssequence (Ssequence _ guard) _ => guard | _ => Sskip end.
Local Definition check_close_error := match after_status with
  | Ssequence _ check => check | _ => Sskip end.
Local Definition producer_cont k := Kseq close_guard (Kseq check_close_error k).
Local Definition actor_field member ty := Efield (Ederef (Etempvar _actor (tptr t_actor)) t_actor) member ty.
Local Definition reap_temps te cfg i raw why :=
  PTree.set _t'8 (vint 0) (MainReapReport.decoded_temps te cfg i raw why).

Definition parent_at_producer_branch k ve te m (produces : bool) :=
  State code (if produces then producer_branch else nonproducer_branch) (producer_cont k) ve
    (PTree.set _t'15 (bool2val produces) te) m.

Definition role_cell actor produces := field_at Tsh t_actor [StructField _produces] (bool2val produces) actor.

Local Lemma linked_actor_fields :
  match ProgramLink.linked with Some program =>
    TraceRecordWrite.member_at (globalenv program) _Actor _produces 8 /\
    TraceRecordWrite.member_at (globalenv program) _Actor _type 4
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma eval_actor_field ge ve te m b ofs member ty ch z v :
  TraceRecordWrite.member_at ge _Actor member z -> te ! _actor = Some (Vptr b ofs) ->
  access_mode ty = By_value ch ->
  Mem.loadv ch m (Vptr b (Ptrofs.add ofs (Ptrofs.repr z))) = Some v ->
  @Clight.eval_expr ge ve te m (actor_field member ty) v.
Proof.
  unfold TraceRecordWrite.member_at. destruct (PTree.get _Actor (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  intros Layout Reg Mode Load. unfold actor_field.
  eapply eval_Elvalue with (bf := Full).
  - eapply eval_Efield_struct with (co := co) (delta := z); try eassumption; [|reflexivity].
    eapply eval_Elvalue with (bf := Full).
    + apply eval_Ederef, eval_Etempvar. exact Reg.
    + apply deref_loc_copy. reflexivity.
  - eapply deref_loc_value; eassumption.
Qed.

Local Lemma role_eval program ve te jm b ofs produces F :
  ProgramLink.linked = Some program -> te ! _actor = Some (Vptr b ofs) ->
  (role_cell (Vptr b ofs) produces * F)%logic (m_phi jm) ->
  @Clight.eval_expr (globalenv program) ve te (m_dry jm) (actor_field _produces tbool) (bool2val produces).
Proof.
  intros Linked Reg Own. pose proof linked_actor_fields as Layout. rewrite Linked in Layout.
  unfold role_cell in Own.
  pose proof (TraceRecordWrite.owned_field_compatible _ _ _ _ _ _ _ Own) as Fit.
  eapply eval_actor_field with (z := 8) (ch := Mbool); try eassumption; [exact (proj1 Layout) | reflexivity |].
  eapply TraceRecordWrite.field_load; [exact Own | | reflexivity | reflexivity | apply JMeq_refl | destruct produces; discriminate].
  assert (Offset : nested_field_offset t_actor [StructField _produces] = 8) by reflexivity.
  rewrite field_compatible_field_address, Offset by exact Fit.
  cbn [offset_val]. exact (eq_refl (Vptr b (Ptrofs.add ofs (Ptrofs.repr 8)))).
Qed.

Definition reap_memory (P : mpred) m := exists jm, m = m_dry jm /\ P (m_phi jm).
Local Ltac control step := ClightControl.next_control step.
Local Ltac guarded step := ClightControl.next_guarded step.
Local Ltac gseq := guarded ltac:(apply ClightLocal.step_seq).
Local Ltac gskip := guarded ltac:(apply ClightLocal.step_skip_seq).
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem reap_role_guarded program k ve te cfg i raw why produces F :
  ProgramLink.linked = Some program -> Int.eq (report_code why) Int.zero = true ->
  ClightControl.guarded_path (globalenv program)
    (reap_memory (role_cell (Vptr cfg (Ptrofs.repr (40 + 20 * i))) produces * F)%logic)
    (reap_checked k ve te cfg i raw why)
    (fun m => parent_at_producer_branch k ve (reap_temps te cfg i raw why) m produces).
Proof.
  intros Linked Success. unfold reap_checked. rewrite Success.
  unfold parent_at_producer_branch.
  assert (Reg : (reap_temps te cfg i raw why) ! _actor = Some (Vptr cfg (Ptrofs.repr (40 + 20 * i)))).
  { unfold reap_temps, MainReapReport.decoded_temps. do 4 rewrite PTree.gso by discriminate. apply PTree.gss. }

  do 3 gseq. guarded ltac:(eapply ClightLocal.step_set; match goal with H : reap_memory _ _ |- _ => destruct H as (jm & -> & Own); exact (role_eval program ve _ jm _ _ produces F Linked Reg Own) end). gskip.
  destruct produces.
  - guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := bool2val true);
      [apply eval_Etempvar, PTree.gss | reflexivity]). apply rt1n_refl.
  - guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := bool2val false);
      [apply eval_Etempvar, PTree.gss | reflexivity]). apply rt1n_refl.
Qed.

Theorem linked_reap_reads_producer_role program k ve te jm cfg i raw why produces F :
  ProgramLink.linked = Some program -> Int.eq (report_code why) Int.zero = true ->
  (role_cell (Vptr cfg (Ptrofs.repr (40 + 20 * i))) produces * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (reap_checked k ve te cfg i raw why (m_dry jm))
    (parent_at_producer_branch k ve (reap_temps te cfg i raw why) (m_dry jm) produces).
Proof.
  intros Linked Success Own. exact (ClightControl.guarded_path_at _ _ _ _ (m_dry jm)
    (reap_role_guarded program k ve te cfg i raw why produces F Linked Success) (ex_intro _ jm (conj eq_refl Own))).
Qed.

Local Definition kind_cell actor typ := field_at Tsh t_actor [StructField _type] (vint (kind_code typ)) actor.

Local Lemma kind_eval program ve te jm b ofs typ F :
  ProgramLink.linked = Some program -> te ! _actor = Some (Vptr b ofs) ->
  (kind_cell (Vptr b ofs) typ * F)%logic (m_phi jm) ->
  @Clight.eval_expr (globalenv program) ve te (m_dry jm) (actor_field _type tint) (vint (kind_code typ)).
Proof.
  intros Linked Reg Own. pose proof linked_actor_fields as Layout. rewrite Linked in Layout.
  unfold kind_cell in Own.
  pose proof (TraceRecordWrite.owned_field_compatible _ _ _ _ _ _ _ Own) as Fit.
  eapply eval_actor_field with (z := 4) (ch := Mint32); try eassumption; [exact (proj2 Layout) | reflexivity |].
  eapply TraceRecordWrite.field_load; [exact Own | | reflexivity | reflexivity | apply JMeq_refl | discriminate].
  assert (Offset : nested_field_offset t_actor [StructField _type] = 4) by reflexivity.
  rewrite field_compatible_field_address, Offset by exact Fit.
  cbn [offset_val]. exact (eq_refl (Vptr b (Ptrofs.add ofs (Ptrofs.repr 4)))).
Qed.

Local Definition producer_index tmp := ClightPrivateArray.indexed_element tuint 2 _producers (Etempvar tmp tint).
Local Definition producer_rhs := Etempvar _t'10 tuint.
Local Definition save_last := Sset _t'9
  (Ecast (Ebinop Oeq producer_rhs (Econst_int Int.zero tint) tint) tbool).
Local Definition after_store_cont k := Kseq save_last (producer_cont k).
Local Definition decremented_temps te typ count :=
  PTree.set _t'16 (vint (kind_code typ)) (PTree.set _t'10 (vint (count-1))
    (PTree.set _t'18 (vint count) (PTree.set _t'17 (vint (kind_code typ))
      (PTree.set _t'15 (bool2val true) te)))).
Local Definition before_decrement_store k ve te typ count m :=
  State code (Sassign (producer_index _t'16) producer_rhs) (after_store_cont k) ve
    (decremented_temps te typ count) m.
Definition after_decrement_store k ve te typ count m :=
  State code Sskip (after_store_cont k) ve (decremented_temps te typ count) m.

Local Lemma indexed_producer_lvalue ge ve te m producers tmp typ :
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) ->
  te ! tmp = Some (vint (kind_code typ)) ->
  @Clight.eval_lvalue ge ve te m (producer_index tmp) producers (Ptrofs.repr (4 * kind_code typ)) Full.
Proof.
  intros Bound Index. unfold producer_index, ClightPrivateArray.indexed_element, MainChildEntry.producer_counts_type in *.
  apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr producers Ptrofs.zero) (v2 := vint (kind_code typ)).
  - eapply eval_Elvalue with (loc := producers) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_local.
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - now destruct typ.
Qed.

Theorem reap_producer_guarded program k ve te b ofs typ producers xs count F :
  ProgramLink.linked = Some program -> te ! _actor = Some (Vptr b ofs) ->
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) ->
  Zlength xs = 2 -> Znth (kind_code typ) xs = vint count ->
  ClightControl.guarded_path (globalenv program)
    (reap_memory (kind_cell (Vptr b ofs) typ * (MainChildCounts.producers_at producers xs * F))%logic)
    (fun m => parent_at_producer_branch k ve te m true)
    (before_decrement_store k ve te typ count).
Proof.
  intros Linked Actor Bound Len Entry.
  set (regs := PTree.set _t'15 (bool2val true) te) in *.
  set (ty := vint (kind_code typ)) in *.
  set (with_type := PTree.set _t'17 ty regs).
  set (with_count := PTree.set _t'18 (vint count) with_type).
  set (with_sub := PTree.set _t'10 (vint (count-1)) with_count).
  assert (Index : 0 <= kind_code typ < 2) by (destruct typ; cbn [kind_code]; lia).
  assert (TypeReg : regs ! _actor = Some (Vptr b ofs)) by (unfold regs; now rewrite PTree.gso by discriminate).
  assert (TypeReg' : with_sub ! _actor = Some (Vptr b ofs)).
  { unfold with_sub, with_count, with_type. do 3 rewrite PTree.gso by discriminate. exact TypeReg. }
  assert (ReadEval : forall jm, (kind_cell (Vptr b ofs) typ * (MainChildCounts.producers_at producers xs * F))%logic (m_phi jm) ->
    @Clight.eval_expr (globalenv program) ve with_type (m_dry jm) (producer_index _t'17) (vint count)).
  { intros jm Owned.
    assert (Array : (MainChildCounts.producers_at producers xs * (kind_cell (Vptr b ofs) typ * F))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
    assert (Read : Mem.load Mint32 (m_dry jm) producers (4 * kind_code typ) = Some (vint count)).
    { unfold MainChildCounts.producers_at, MainChildEntry.producer_counts_type in Array.
      exact (@ScalarArray.load_owned_array_cell MainWait.CompSpecs jm tuint Mint32 2 xs producers Ptrofs.zero
        (kind_code typ) (vint count) _ (conj eq_refl I) Index Len eq_refl eq_refl eq_refl
        ltac:(change (JMeq (vint count) (Znth (kind_code typ) xs)); rewrite Entry; apply JMeq_refl)
        ltac:(discriminate) Array). }
    eapply eval_Elvalue with (loc := producers) (ofs := Ptrofs.repr (4 * kind_code typ)) (bf := Full).
    - apply indexed_producer_lvalue; [exact Bound | apply PTree.gss].
    - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
      cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (destruct typ; cbn [kind_code]; rep_lia). exact Read. }
  assert (SubEval : forall m, @Clight.eval_expr (globalenv program) ve with_count m
    (Ecast (Ebinop Osub (Etempvar _t'18 tuint) (Econst_int Int.one tint) tuint) tuint) (vint (count-1))).
  { intro m. eapply eval_Ecast with (v1 := Vint (Int.sub (Int.repr count) Int.one)).
    - eapply eval_Ebinop with (v1 := vint count) (v2 := Vint Int.one);
        [apply eval_Etempvar, PTree.gss | constructor | reflexivity].
    - change (Some (Vint (Int.sub (Int.repr count) (Int.repr 1))) = Some (vint (count-1))).
      unfold vint. now rewrite sub_repr. }
  unfold parent_at_producer_branch, before_decrement_store. cbn beta iota.
  do 3 gseq. guarded ltac:(eapply ClightLocal.step_set; match goal with H : reap_memory _ _ |- _ => destruct H as (jm & -> & Own); exact (kind_eval program ve regs jm b ofs typ _ Linked TypeReg Own) end). gskip.
  gseq. guarded ltac:(eapply ClightLocal.step_set; match goal with H : reap_memory _ _ |- _ => destruct H as (jm & -> & Own); exact (ReadEval jm Own) end). gskip.
  guarded ltac:(eapply ClightLocal.step_set; apply SubEval). gskip.
  gseq. guarded ltac:(eapply ClightLocal.step_set; match goal with H : reap_memory _ _ |- _ => destruct H as (jm & -> & Own); exact (kind_eval program ve with_sub jm b ofs typ _ Linked TypeReg' Own) end). gskip.
  apply rt1n_refl.
Qed.

Local Lemma producer_read_and_subtract program k ve te jm b ofs typ producers xs count F :
  ProgramLink.linked = Some program -> te ! _actor = Some (Vptr b ofs) ->
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) ->
  Zlength xs = 2 -> Znth (kind_code typ) xs = vint count ->
  (kind_cell (Vptr b ofs) typ * (MainChildCounts.producers_at producers xs * F))%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (parent_at_producer_branch k ve te (m_dry jm) true)
    (before_decrement_store k ve te typ count (m_dry jm)).
Proof.
  intros Linked Actor Bound Len Entry Own. exact (ClightControl.guarded_path_at _ _ _ _ (m_dry jm)
    (reap_producer_guarded program k ve te b ofs typ producers xs count F Linked Actor Bound Len Entry) (ex_intro _ jm (conj eq_refl Own))).
Qed.

Theorem reap_decrement_store program k ve te jm view typ producers xs count F :
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) -> producers <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (MainChildCounts.producers_at producers xs * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step (globalenv program)
      (before_decrement_store k ve te typ count (m_dry jm), Some view) E0
      (after_decrement_store k ve te typ count (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (MainChildCounts.producers_at producers (upd_Znth (kind_code typ) xs (vint (count-1))) * F)%logic (m_phi after).
Proof.
  intros Stack Private Import Array.
  set (regs := decremented_temps te typ count).
  assert (Index : 0 <= kind_code typ < 2) by (destruct typ; cbn [kind_code]; lia).
  assert (TypeReg : regs ! _t'16 = Some (vint (kind_code typ))) by apply PTree.gss.
  assert (Rhs : @ClightPrivateArray.assignment_value I32 Unsigned Mint32 (globalenv program) ve regs
    producer_rhs (vint (count-1))).
  { split; [exact I |]. split; [exact (decode_encode_val_general (vint (count-1)) Mint32 Mint32) |].
    intro m. exists (vint (count-1)). split; [|reflexivity].
    apply eval_Etempvar. unfold regs, decremented_temps. rewrite PTree.gso by discriminate. apply PTree.gss. }
  destruct (@ClightPrivateArray.private_store_lvalue MainWait.CompSpecs I32 Unsigned 2 producers view
    Mint32 (globalenv program) code ve regs Private eq_refl (kind_code typ) jm xs (producer_index _t'16)
    producer_rhs (vint (count-1)) (after_store_cont k) F Index eq_refl
    (indexed_producer_lvalue _ _ _ _ _ _ _ Stack TypeReg) Rhs Import Array)
    as (after & Store & Current & Ghost & _ & _ & _ & Updated).
  exists after. exact (conj Store (conj Current (conj Ghost Updated))).
Qed.

Theorem linked_reap_decrements_owned_producer_count program k ve te jm view b ofs typ producers xs count F :
  ProgramLink.linked = Some program -> te ! _actor = Some (Vptr b ofs) ->
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) ->
  producers <> shared_block view -> Zlength xs = 2 -> Znth (kind_code typ) xs = vint count ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (kind_cell (Vptr b ofs) typ * (MainChildCounts.producers_at producers xs * F))%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (parent_at_producer_branch k ve te (m_dry jm) true, Some view) E0
      (after_decrement_store k ve te typ count (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (MainChildCounts.producers_at producers (upd_Znth (kind_code typ) xs (vint (count-1))) *
      (kind_cell (Vptr b ofs) typ * F))%logic (m_phi after).
Proof.
  intros Linked Actor Stack Private Len Entry Import Owned.
  pose proof (producer_read_and_subtract program k ve te jm b ofs typ producers xs count F
    Linked Actor Stack Len Entry Owned) as Before.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Before Import) as Prefix.
  set (frame := (kind_cell (Vptr b ofs) typ * F)%logic).
  assert (Array : (MainChildCounts.producers_at producers xs * frame)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold frame. cancel. }
  destruct (reap_decrement_store program k ve te jm view typ producers xs count frame Stack Private Import Array)
    as (after & Store & Current & Ghost & Updated).
  exists after. split; [|exact (conj Current (conj Ghost Updated))].
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Prefix | apply Smallstep.star_one, Store | reflexivity].
Qed.

Definition after_successful_close_dispatch k ve te m := State code Sskip k ve te m.
Local Definition when_last := match close_guard with
  | Sifthenelse _ body _ => body | _ => Sskip end.
Local Definition save_close_error := match when_last with
  | Ssequence _ save => save | _ => Sskip end.
Local Definition before_close_dispatch k ve te m := State code close_guard (Kseq check_close_error k) ve te m.

Theorem reap_sets_last_producer_control program k ve te typ count :
  1 <= count <= Int.max_unsigned ->
  ClightControl.control_path (globalenv program)
    (after_decrement_store k ve te typ count)
    (before_close_dispatch k ve (PTree.set _t'9 (bool2val (Z.eqb count 1)) (decremented_temps te typ count))).
Proof.
  intro Range.
  assert (Last : Int.eq (Int.repr (count-1)) Int.zero = Z.eqb count 1).
  { unfold Int.eq. rewrite Int.unsigned_repr by lia. change (Int.unsigned Int.zero) with 0.
    destruct (Z.eq_dec count 1) as [-> | Other]; [reflexivity |].
    destruct (zeq (count - 1) 0); [lia |].
    symmetry. now apply Z.eqb_neq. }
  unfold after_decrement_store, after_store_cont, producer_cont, before_close_dispatch. skip.
  assert (Cmp : forall m, @Clight.eval_expr (globalenv program) ve (decremented_temps te typ count) m
    (Ebinop Oeq producer_rhs (Econst_int Int.zero tint) tint) (Val.of_bool (Z.eqb count 1))).
  { intro m. eapply eval_Ebinop with (v1 := vint (count-1)) (v2 := Vint Int.zero).
    - apply eval_Etempvar. unfold decremented_temps. rewrite PTree.gso by discriminate. apply PTree.gss.
    - constructor.
    - change (Some (Val.of_bool (Int.eq (Int.repr (count-1)) Int.zero)) = Some (Val.of_bool (Z.eqb count 1))).
      now rewrite Last. }
  unfold save_last.
  control ltac:(eapply ClightLocal.step_set with (v := bool2val (Z.eqb count 1));
    eapply eval_Ecast with (v1 := Val.of_bool (Z.eqb count 1));
    [apply Cmp | destruct (Z.eqb count 1); reflexivity]). skip. apply rt1n_refl.
Qed.

Theorem linked_reap_sets_last_producer program k ve te m typ count :
  1 <= count <= Int.max_unsigned ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (after_decrement_store k ve te typ count m)
    (before_close_dispatch k ve (PTree.set _t'9 (bool2val (Z.eqb count 1)) (decremented_temps te typ count)) m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_sets_last_producer_control. Qed.

Theorem reap_nonproducer_skips_close_control ge k ve te :
  let regs := PTree.set _t'15 (bool2val false) te in
  ClightControl.control_path ge (fun m => parent_at_producer_branch k ve te m false)
    (before_close_dispatch k ve (PTree.set _t'9 (vint 0) regs)).
Proof.
  cbn zeta. unfold parent_at_producer_branch, nonproducer_branch, producer_cont, before_close_dispatch.
  control ltac:(eapply ClightLocal.step_set; constructor). skip. apply rt1n_refl.
Qed.

Theorem linked_reap_nonproducer_skips_close ge k ve te m :
  let regs := PTree.set _t'15 (bool2val false) te in
  ProcessLinuxFile.unchanged_c_steps ge (parent_at_producer_branch k ve te m false)
    (before_close_dispatch k ve (PTree.set _t'9 (vint 0) regs) m).
Proof. exact (ClightControl.control_path_at _ _ _ m (reap_nonproducer_skips_close_control ge k ve te)). Qed.

Theorem reap_dispatch_without_close_control ge k ve te :
  te ! _t'9 = Some (vint 0) ->
  ClightControl.control_path ge (before_close_dispatch k ve te)
    (after_successful_close_dispatch k ve (PTree.set _t'11 (vint 0) te)).
Proof.
  intro SkipClose. unfold before_close_dispatch, after_successful_close_dispatch, close_guard.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := vint 0);
    [now apply eval_Etempvar | reflexivity]).
  control ltac:(eapply ClightLocal.step_set; constructor). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := vint 0);
    [apply eval_Etempvar, PTree.gss | reflexivity]). apply rt1n_refl.
Qed.

Theorem linked_reap_dispatch_without_close ge k ve te m :
  te ! _t'9 = Some (vint 0) ->
  ProcessLinuxFile.unchanged_c_steps ge (before_close_dispatch k ve te m)
    (after_successful_close_dispatch k ve (PTree.set _t'11 (vint 0) te) m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_dispatch_without_close_control. Qed.

Local Definition close_fun := ProgramLink.rename_func MainMmap.main_rename f_close_type.
Local Definition close_symbol := MainMmap.main_rename _close_type.
Local Definition close_cont k ve te := Kcall (Some _t'12) code ve te
  (Kseq save_close_error (Kseq check_close_error k)).
Definition at_reap_close k ve te run cfg typ m :=
  Callstate (Internal close_fun) [Vptr run Ptrofs.zero; Vptr cfg Ptrofs.zero; vint (kind_code typ)]
    (close_cont k ve (PTree.set _t'14 (vint (kind_code typ)) te)) m.

Local Lemma linked_close_symbol :
  match ProgramLink.linked with Some program => exists b,
    Genv.find_symbol (globalenv program) close_symbol = Some b /\
    Genv.find_funct_ptr (globalenv program) b = Some (Internal close_fun)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Theorem reap_close_guarded program k ve te run cfg b ofs typ F :
  ProgramLink.linked = Some program -> ve ! close_symbol = None -> te ! _t'9 = Some (vint 1) ->
  te ! _actor = Some (Vptr b ofs) -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  ClightControl.guarded_path (globalenv program)
    (reap_memory (kind_cell (Vptr b ofs) typ * F)%logic) (before_close_dispatch k ve te)
    (at_reap_close k ve te run cfg typ).
Proof.
  intros Linked Global Last Actor Run Cfg.

  pose proof linked_close_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Symbol & Function).
  unfold before_close_dispatch, at_reap_close, close_cont, close_guard.
  guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := vint 1);
    [now apply eval_Etempvar | reflexivity]). do 2 gseq.
  guarded ltac:(eapply ClightLocal.step_set; match goal with H : reap_memory _ _ |- _ => destruct H as (jm & -> & Own); exact (kind_eval program ve te jm b ofs typ F Linked Actor Own) end). gskip.
  eapply Relation_Operators.rt1n_trans; [split; [intros m _ |] |].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := [tptr MainClose.t_run; tptr MainClose.t_config; tint]) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + change (@Clight.eval_expr (globalenv program) ve (PTree.set _t'14 (vint (kind_code typ)) te) m
        (Evar close_symbol (Tfunction [tptr MainClose.t_run; tptr MainClose.t_config; tint] tint cc_default)) (Vptr fn Ptrofs.zero)).
      eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; assumption | apply deref_loc_reference; reflexivity].
    + eapply eval_Econs with (v1 := Vptr run Ptrofs.zero);
        [apply eval_Etempvar; now rewrite PTree.gso by discriminate | reflexivity |].
      eapply eval_Econs with (v1 := Vptr cfg Ptrofs.zero);
        [apply eval_Etempvar; now rewrite PTree.gso by discriminate | reflexivity |].
      eapply eval_Econs with (v1 := vint (kind_code typ)); [apply eval_Etempvar, PTree.gss | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - split; intro; split; reflexivity.
  - apply rt1n_refl.
Qed.

Theorem linked_reap_dispatch_calls_close program k ve te jm run cfg b ofs typ F :
  ProgramLink.linked = Some program -> ve ! close_symbol = None -> te ! _t'9 = Some (vint 1) ->
  te ! _actor = Some (Vptr b ofs) -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  (kind_cell (Vptr b ofs) typ * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (before_close_dispatch k ve te (m_dry jm))
    (at_reap_close k ve te run cfg typ (m_dry jm)).
Proof.
  intros Linked Global Last Actor Run Cfg Own. exact (ClightControl.guarded_path_at _ _ _ _ (m_dry jm)
    (reap_close_guarded program k ve te run cfg b ofs typ F Linked Global Last Actor Run Cfg) (ex_intro _ jm (conj eq_refl Own))).
Qed.

Local Definition close_error_arm := match check_close_error with
  | Sifthenelse _ fail _ => fail | _ => Sskip end.
Definition after_reap_close k ve te result m :=
  let failed := Int.eq result Int.mone in
  let regs := PTree.set _t'11 (bool2val failed) (PTree.set _t'12 (Vint result) te) in
  State code (if failed then close_error_arm else Sskip) k ve regs m.

Theorem reap_close_return_routes_control ge k ve te result :
  ClightControl.control_path ge (Returnstate (Vint result) (close_cont k ve te))
    (after_reap_close k ve te result).
Proof.
  unfold close_cont, after_reap_close. cbn zeta.
  set (failed := Int.eq result Int.mone).
  control ltac:(apply ClightLocal.step_returnstate). skip.
  change save_close_error with (Sset _t'11
    (Ecast (Ebinop Oeq (Etempvar _t'12 tint) (Eunop Oneg (Econst_int Int.one tint) tint) tint) tbool)).
  control ltac:(eapply ClightLocal.step_set with (v := bool2val failed);
    eapply eval_Ecast with (v1 := Val.of_bool failed);
    [eapply eval_Ebinop with (v1 := Vint result) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | destruct failed; reflexivity]). skip.
  destruct failed.
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := bool2val true);
      [apply eval_Etempvar, PTree.gss | reflexivity]). apply rt1n_refl.
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := bool2val false);
      [apply eval_Etempvar, PTree.gss | reflexivity]). apply rt1n_refl.
Qed.

Theorem linked_reap_close_return_routes ge k ve te result m :
  ProcessLinuxFile.unchanged_c_steps ge (Returnstate (Vint result) (close_cont k ve te) m)
    (after_reap_close k ve te result m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_close_return_routes_control. Qed.

Definition reap_loop_after_decrement k ve te count m :=
  State code MainReapStart.collect_loop (Kseq MainReapStart.collect_finish k) ve
    (MainReapStart.collect_temps te (count-1)) m.

Theorem reap_decrements_remaining_control ge k ve te count :
  te ! _remaining = Some (MainForkEntry.counter count) ->
  ClightControl.control_path ge
    (after_successful_close_dispatch (MainReapSearch.after_wait_cont k) ve te)
    (reap_loop_after_decrement k ve te count).
Proof.
  intro Remaining. unfold after_successful_close_dispatch, MainReapSearch.after_wait_cont, reap_loop_after_decrement.
  control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  control ltac:(eapply ClightLocal.step_set with (v := MainForkEntry.counter (count-1));
    eapply eval_Ebinop with (v1 := MainForkEntry.counter count) (v2 := Vint Int.one);
    [now apply eval_Etempvar | constructor |]).
  - change (Some (Vlong (Int64.sub (Int64.repr count) (Int64.repr 1))) = Some (MainForkEntry.counter (count-1))).
    unfold MainForkEntry.counter. now rewrite sub64_repr.
  - control ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.

Theorem linked_reap_decrements_remaining ge k ve te count m :
  te ! _remaining = Some (MainForkEntry.counter count) ->
  ProcessLinuxFile.unchanged_c_steps ge
    (after_successful_close_dispatch (MainReapSearch.after_wait_cont k) ve te m)
    (reap_loop_after_decrement k ve te count m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_decrements_remaining_control. Qed.

(* This continuation re-enters the real loop with the decremented count.
   At zero it reaches the successful all_reaped assignment instead of waiting. *)
Definition after_reap_loop_check k ve te count status m :=
  if Z.eqb count 1 then
    State code MainReapStart.collect_finish k ve (MainReapStart.collect_temps te (count-1)) m
  else at_first_waitpid k ve te (count-1) status m.

Theorem reap_repeats_wait_or_finishes_control program k ve te count status :
  ProgramLink.linked = Some program -> 1 <= count <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None ->
  ClightControl.control_path (globalenv program)
    (reap_loop_after_decrement k ve te count) (after_reap_loop_check k ve te count status).
Proof.
  intros Linked Count Status Global.
  assert (Test : Int64.eq (Int64.repr (count-1)) Int64.zero = Z.eqb count 1).
  { unfold Int64.eq. rewrite Int64.unsigned_repr by rep_lia. change (Int64.unsigned Int64.zero) with 0.
    destruct (Z.eq_dec count 1) as [-> | Other]; [reflexivity |].
    destruct (zeq (count - 1) 0); [lia |]. symmetry. now apply Z.eqb_neq. }
  unfold reap_loop_after_decrement, after_reap_loop_check, MainReapStart.collect_loop.
  control ltac:(apply ClightLocal.step_loop). unfold MainReapStart.collect_body at 1. seq.
  assert (Guard : forall m, @Clight.eval_expr (globalenv program) ve (MainReapStart.collect_temps te (count-1)) m
    MainReapStart.collect_guard (Val.of_bool (negb (Z.eqb count 1)))).
  { intro m. unfold MainReapStart.collect_guard. eapply eval_Ebinop with (v1 := MainForkEntry.counter (count-1)) (v2 := Vint Int.zero).
    - apply eval_Etempvar, PTree.gss.
    - constructor.
    - change (Some (Val.of_bool (negb (Int64.eq (Int64.repr (count-1)) Int64.zero))) =
        Some (Val.of_bool (negb (Z.eqb count 1)))). now rewrite Test. }
  destruct (Z.eqb count 1).
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [apply Guard | reflexivity]).
    control ltac:(apply ClightLocal.step_break_seq). control ltac:(apply ClightLocal.step_break_loop1). skip.
    apply rt1n_refl.
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one); [apply Guard | reflexivity]).
    skip. do 2 seq.
    pose proof MainReapStart.linked_reap_symbol as Symbols. rewrite Linked in Symbols.
    destruct Symbols as (fn & Position & Function).
    unfold MainReapStart.reap_stmt.
    eapply Relation_Operators.rt1n_trans; [split; [intro m |] |].
    + eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
        (tyargs := MainReapStart.reap_types) (tyres := tint) (cconv := cc_default).
      * reflexivity.
      * eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
          [apply eval_Evar_global; assumption | apply deref_loc_reference; reflexivity].
      * unfold MainReapStart.reap_types.
        eapply eval_Econs with (v1 := Vint Int.mone);
          [eapply eval_Eunop with (v1 := Vint Int.one); [constructor | reflexivity] | reflexivity |].
        eapply eval_Econs with (v1 := Vptr status Ptrofs.zero);
          [unfold MainReapStart.status_address; now apply eval_Eaddrof, eval_Evar_local | reflexivity | constructor].
      * exact Function.
      * reflexivity.
    + split; intro; split; reflexivity.
    + apply MainReapEntry.reap_control; [exact Linked | exact I].
Qed.

Theorem linked_reap_repeats_wait_or_finishes program k ve te count status m :
  ProgramLink.linked = Some program -> 1 <= count <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (reap_loop_after_decrement k ve te count m) (after_reap_loop_check k ve te count status m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_repeats_wait_or_finishes_control. Qed.

Local Lemma unchanged_trans ge s mid t :
  ProcessLinuxFile.unchanged_c_steps ge s mid -> ProcessLinuxFile.unchanged_c_steps ge mid t ->
  ProcessLinuxFile.unchanged_c_steps ge s t.
Proof. intros. apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. Qed.

Local Lemma reap_skips_close_and_checks_loop program k ve te m remaining status :
  ProgramLink.linked = Some program -> 1 <= remaining <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None ->
  te ! _t'9 = Some (vint 0) -> te ! _remaining = Some (MainForkEntry.counter remaining) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (before_close_dispatch (MainReapSearch.after_wait_cont k) ve te m)
    (after_reap_loop_check k ve (PTree.set _t'11 (vint 0) te) remaining status m).
Proof.
  intros Linked Positive Status Global Skip Remaining.
  set (regs := PTree.set _t'11 (vint 0) te).
  assert (Current : regs ! _remaining = Some (MainForkEntry.counter remaining)).
  { unfold regs. now rewrite PTree.gso by discriminate. }
  eapply unchanged_trans; [exact (linked_reap_dispatch_without_close _ _ _ _ _ Skip) |].
  eapply unchanged_trans.
  - exact (linked_reap_decrements_remaining (globalenv program) k ve regs remaining m Current).
  - exact (linked_reap_repeats_wait_or_finishes program k ve regs remaining status m Linked Positive Status Global).
Qed.

(* The next control state determined by the concrete reap counters. The
   close arm still needs a kernel-backed proof of the close_type body. *)
Definition post_reap_next k ve te run cfg typ produces count remaining status m :=
  if andb produces (Z.eqb count 1) then at_reap_close (MainReapSearch.after_wait_cont k) ve te run cfg typ m
  else after_reap_loop_check k ve (PTree.set _t'11 (vint 0) te) remaining status m.

Local Lemma selected_actor_temp te cfg i raw why :
  (reap_temps te cfg i raw why) ! _actor = Some (Vptr cfg (Ptrofs.repr (40 + 20 * i))).
Proof. unfold reap_temps, MainReapReport.decoded_temps. do 4 rewrite PTree.gso by discriminate. apply PTree.gss. Qed.

Local Tactic Notation "preserve_reap_temp" integer(n) :=
  unfold decremented_temps, reap_temps, MainReapReport.decoded_temps;
  do n rewrite PTree.gso by discriminate; assumption.

Theorem linked_reap_dispatches_next_action program k ve te jm view run cfg i raw why
    produces typ producers xs count remaining status F :
  let actor := Vptr cfg (Ptrofs.repr (40 + 20 * i)) in
  let resources := (kind_cell actor typ * (role_cell actor produces * F))%logic in
  let counters := if produces then upd_Znth (kind_code typ) xs (vint (count-1)) else xs in
  let reap_k := MainReapSearch.after_wait_cont k in
  ProgramLink.linked = Some program -> Int.eq (report_code why) Int.zero = true ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None -> ve ! close_symbol = None ->
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) -> producers <> shared_block view ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _remaining = Some (MainForkEntry.counter remaining) -> 1 <= remaining <= 32 ->
  (produces = true -> 1 <= count <= Int.max_unsigned /\ Zlength xs = 2 /\ Znth (kind_code typ) xs = vint count) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (MainChildCounts.producers_at producers xs * resources)%logic (m_phi jm) ->
  exists after temps,
    Smallstep.star ordinary_view_step (globalenv program)
      (reap_checked reap_k ve te cfg i raw why (m_dry jm), Some view) E0
      (post_reap_next k ve temps run cfg typ produces count remaining status (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (MainChildCounts.producers_at producers counters * resources)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Code Status Global CloseGlobal Stack Private Run Config Remaining Count Positive Current Owned.
  set (actor := Vptr cfg (Ptrofs.repr (40 + 20 * i))) in *.
  set (reap_k := MainReapSearch.after_wait_cont k) in *.
  set (regs := reap_temps te cfg i raw why).
  assert (Role : (role_cell actor produces * (MainChildCounts.producers_at producers xs * (kind_cell actor typ * F)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  pose proof (linked_reap_reads_producer_role program reap_k ve te jm cfg i raw why produces _ Linked Code Role) as Branch.
  assert (CurrentChecked : import_shared (Some view) (state_mem (reap_checked reap_k ve te cfg i raw why (m_dry jm))) =
    Some (state_mem (reap_checked reap_k ve te cfg i raw why (m_dry jm)))).
  { unfold reap_checked. now rewrite Code. }
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Branch CurrentChecked) as Prefix.
  destruct produces.
  - destruct (Positive eq_refl) as (Bounds & Len & Entry).
    assert (KindArray : (kind_cell actor typ * (MainChildCounts.producers_at producers xs * (role_cell actor true * F)))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
    destruct (linked_reap_decrements_owned_producer_count program reap_k ve regs jm view cfg (Ptrofs.repr (40 + 20 * i))
      typ producers xs count _ Linked (selected_actor_temp te cfg i raw why) Stack Private Len Entry Current KindArray)
      as (after & Decrement & Imported & Ghost & Updated).
    set (temps := PTree.set _t'9 (bool2val (Z.eqb count 1)) (decremented_temps regs typ count)).
    pose proof (linked_reap_sets_last_producer program reap_k ve regs (m_dry after) typ count Bounds) as Last.
    assert (Dispatch : ProcessLinuxFile.unchanged_c_steps (globalenv program)
      (before_close_dispatch reap_k ve temps (m_dry after))
      (post_reap_next k ve temps run cfg typ true count remaining status (m_dry after))).
    { unfold post_reap_next. cbn [andb]. destruct (Z.eqb count 1) eqn:Test.
      - eapply linked_reap_dispatch_calls_close with (b := cfg) (ofs := Ptrofs.repr (40 + 20 * i))
          (F := (MainChildCounts.producers_at producers (upd_Znth (kind_code typ) xs (vint (count-1))) *
            (role_cell actor true * F))%logic).
        + exact Linked.
        + exact CloseGlobal.
        + unfold temps. apply PTree.gss.
        + unfold temps, decremented_temps. do 6 rewrite PTree.gso by discriminate. apply selected_actor_temp.
        + unfold temps, regs. preserve_reap_temp 11.
        + unfold temps, regs. preserve_reap_temp 11.
        + eapply WritevMemory.use_derives; [|exact Updated]. fold actor. cancel.
      - eapply reap_skips_close_and_checks_loop; try eassumption.
        + unfold temps. apply PTree.gss.
        + unfold temps, regs. preserve_reap_temp 11. }
    exists after, temps. split; [|exact (conj Imported (conj Ghost Updated))].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Decrement | | reflexivity].
    eapply ProcessLinuxFile.unchanged_c_steps_view; [|exact Imported].
    eapply unchanged_trans; [exact Last | exact Dispatch].
  - set (temps := PTree.set _t'9 (vint 0) (PTree.set _t'15 (bool2val false) regs)).
    exists jm, temps. split; [|exact (conj Current (conj eq_refl Owned))].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
    eapply ProcessLinuxFile.unchanged_c_steps_view; [|exact Current].
    eapply unchanged_trans; [apply linked_reap_nonproducer_skips_close |].
    cbn [post_reap_next andb]. eapply reap_skips_close_and_checks_loop; try eassumption.
    + unfold temps. apply PTree.gss.
    + unfold temps, regs. preserve_reap_temp 7.
Qed.

Theorem scheduled_reap_dispatches_next_action program w now sleeps out pid p k ve te jm view run cfg i raw why
    produces typ producers xs count remaining status F :
  let actor := Vptr cfg (Ptrofs.repr (40 + 20 * i)) in
  let resources := (kind_cell actor typ * (role_cell actor produces * F))%logic in
  let counters := if produces then upd_Znth (kind_code typ) xs (vint (count-1)) else xs in
  let start := reap_checked (MainReapSearch.after_wait_cont k) ve te cfg i raw why (m_dry jm) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running start -> mapping w = Some view -> Int.eq (report_code why) Int.zero = true ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None -> ve ! close_symbol = None ->
  ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) -> producers <> shared_block view ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _remaining = Some (MainForkEntry.counter remaining) -> 1 <= remaining <= 32 ->
  (produces = true -> 1 <= count <= Int.max_unsigned /\ Zlength xs = 2 /\ Znth (kind_code typ) xs = vint count) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (MainChildCounts.producers_at producers xs * resources)%logic (m_phi jm) ->
  exists after temps,
    let next := post_reap_next k ve temps run cfg typ produces count remaining status (m_dry after) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running next)) now sleeps) out) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (MainChildCounts.producers_at producers counters * resources)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Code Status Global CloseGlobal Stack Private Run Config Remaining Count
    Positive Current Owned.
  destruct (linked_reap_dispatches_next_action program k ve te jm view run cfg i raw why produces typ producers xs count
    remaining status F Linked Code Status Global CloseGlobal Stack Private Run Config Remaining Count Positive Current Owned)
    as (after & temps & Path & Sync & Ghost & Own).
  exists after, temps. split; [|exact (conj Sync (conj Ghost Own))].
  exact (IpcMutexComposition.schedule_in_view program pid w p _ _ view now sleeps out Linked Idle Found At Mapped Path).
Qed.
