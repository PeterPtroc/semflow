From Coq Require Import Lia List Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Errors Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigActors ConfigDelayNumbers ConfigOwned ConfigReadStart
  ConfigCompareMemory ConfigRecordNumberStep MainReadParser ProcessInput.
From SemFlow Require ClightLocal ConfigWords ProgramLink.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition delay_actor_count := Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _actor_count tulong.
Definition delay_actor_array := Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _actors (tarray t_actor 32).
Definition delay_select_actor := Sset _actor (Ebinop Cop.Oadd delay_actor_array (Etempvar _i tulong) (tptr t_actor)).
Definition delay_count_guard := Ssequence (Sset _t'8 delay_actor_count)
  (Sifthenelse (Ebinop Cop.Olt (Etempvar _i tulong) (Etempvar _t'8 tulong) tint) Sskip Sbreak).
Definition delay_next_index := Sset _i (Ebinop Cop.Oadd (Etempvar _i tulong) (Econst_int Int.one tint) tulong).
Definition delay_actor_name := Efield (Ederef (Etempvar _actor (tptr t_actor)) t_actor) _name (tarray tuchar 4).
Definition delay_call_compare := Scall (Some _t'4) (Evar _strcmp (Tfunction [uchar_ptr; uchar_ptr] tint cc_default))
  [delay_actor_name; Etempvar _t'7 uchar_ptr].
Definition delay_compare_actor := Ssequence (Sset _t'7 (record_field_expr 1)) delay_call_compare.
Definition delay_actor_duration field := Efield (Ederef (Etempvar _actor (tptr t_actor)) t_actor) field tint.
Definition delay_copy_duration src temp field := Ssequence (Sset temp (Evar src tint))
  (Sassign (delay_actor_duration field) (Etempvar temp tint)).
Definition delay_assign_durations := Ssequence (delay_copy_duration _start _t'6 _start_ms)
  (Ssequence (delay_copy_duration _work _t'5 _work_ms) (Sreturn (Some (Econst_int Int.one tint)))).
Definition delay_match_guard := Sifthenelse (Ebinop Cop.Oeq (Etempvar _t'4 tint) (Econst_int Int.zero tint) tint)
  delay_assign_durations Sskip.
Definition delay_try_actor := Ssequence delay_select_actor (Ssequence delay_compare_actor delay_match_guard).
Definition delay_loop_body := Ssequence delay_count_guard delay_try_actor.
Definition delay_loop := Sloop delay_loop_body delay_next_index.
Definition delay_loop_exit k := Kseq return_bad_delay k.
Definition delay_actor_k k := Kloop1 delay_loop_body delay_next_index (delay_loop_exit k).
Definition delay_comparison_k ve te k := Kcall (Some _t'4) linked_delay ve te (Kseq delay_match_guard (delay_actor_k k)).

Theorem delay_actor_control_generated : delay_search =
  Ssequence (Ssequence (Sset _i (Ecast (Econst_int Int.zero tint) tulong)) delay_loop) return_bad_delay.
Proof. reflexivity. Qed.

Theorem delay_search_enters_loop ge ve te k m :
  ordinary_steps ge (delay_number_site false k ve te m)
    (State linked_delay delay_loop (delay_loop_exit k) ve (PTree.set _i (size_word 0) te) m).
Proof.
  cbn [delay_number_site]. rewrite delay_actor_control_generated. unfold delay_loop_exit.
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set, eval_Ecast with (v1 := Vint Int.zero); [apply eval_Econst_int | reflexivity] |].
  eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition delay_config_layout (ge : genv) :=
  match PTree.get _Config (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _actor_count (co_members co) = OK (24, Full) /\
      Ctypes.field_offset ge _actors (co_members co) = OK (40, Full) /\
      @Ctypes.sizeof ge t_actor = 20
  | None => False
  end.

Theorem linked_delay_config_layout :
  match ProgramLink.linked with Some program => delay_config_layout (globalenv program) | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* The owned actor count entails this scalar load. The branch is controlled
   by the unsigned C guard, which agrees with the index bound. *)
Theorem delay_search_tests_index program ve te k m b ofs i count :
  let ge := globalenv program in
  ProgramLink.linked = Some program ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  Mem.load Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) = Some (size_word count) ->
  0 <= i <= count -> 0 <= count <= 32 ->
  ordinary_steps ge (State linked_delay delay_loop (delay_loop_exit k) ve te m)
    (if Z.ltb i count then State linked_delay delay_try_actor (delay_actor_k k) ve (PTree.set _t'8 (size_word count) te) m
     else State linked_delay return_bad_delay k ve (PTree.set _t'8 (size_word count) te) m).
Proof.
  cbn zeta. intros Linked Config Index Load Bounds Extent.
  set (ge := globalenv program) in *.
  pose proof linked_delay_config_layout as Layout.
  rewrite Linked in Layout. unfold delay_config_layout in Layout. fold ge in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  unfold delay_loop at 1. unfold delay_actor_k. eapply next; [apply ClightLocal.step_loop |].
  unfold delay_loop_body at 1. eapply next; [apply ClightLocal.step_seq |].
  unfold delay_count_guard at 1. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := size_word count) |].
  { unfold delay_actor_count. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 24)) (bf := Full).
    - eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 24);
        [|reflexivity | exact Composite | exact (proj1 Layout)].
      eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
      + apply eval_Ederef. now apply eval_Etempvar.
      + apply deref_loc_copy. reflexivity.
    - eapply deref_loc_value with (chunk := Mint64); [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Z.ltb i count) (v1 := Val.of_bool (Z.ltb i count)).
    + eapply eval_Ebinop with (v1 := size_word i) (v2 := size_word count).
      * apply eval_Etempvar. now rewrite PTree.gso by discriminate.
      * apply eval_Etempvar, PTree.gss.
      * change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr count))) =
          Some (Val.of_bool (Z.ltb i count))).
        unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
        destruct (zlt i count) as [Less | NotLess].
        -- apply Z.ltb_lt in Less; now rewrite Less.
        -- assert (Test : Z.ltb i count = false) by (apply Z.ltb_ge; lia). now rewrite Test.
    + destruct (Z.ltb i count); reflexivity.
  - destruct (Z.ltb i count).
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + unfold delay_loop_exit. eapply next; [apply ClightLocal.step_break_seq |].
      eapply next; [apply ClightLocal.step_break_loop1 |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition delay_actor_offset ofs i := Ptrofs.add ofs (Ptrofs.repr (40 + 20 * i)).
Definition delay_scan_temps b ofs i target te :=
  PTree.set _t'7 target (PTree.set _actor (Vptr b (delay_actor_offset ofs i)) te).

Local Lemma delay_actor_names_and_compare :
  match ProgramLink.linked with Some program =>
    (match PTree.get _Actor (genv_cenv (globalenv program)) with
     | Some co => Ctypes.field_offset (globalenv program) _name (co_members co) = OK (0, Full)
     | None => False
     end) /\ PTree.get _strcmp (prog_defmap program) = Some (Gfun strcmp_external)
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma eval_struct_temp ge ve te m temp id b ofs :
  PTree.get temp te = Some (Vptr b ofs) ->
  @Clight.eval_expr ge ve te m
    (Ederef (Etempvar temp (tptr (Tstruct id noattr))) (Tstruct id noattr)) (Vptr b ofs).
Proof.
  intro Has. eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
  - apply eval_Ederef. now apply eval_Etempvar.
  - apply deref_loc_copy. reflexivity.
Qed.

Theorem delay_selected_actor_requests_compare program ve te k m b ofs fb i target :
  let ge := globalenv program in
  let actor := Vptr b (delay_actor_offset ofs i) in
  ProgramLink.linked = Some program -> 0 <= i < 32 -> isptr target ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> Mem.load Mptr m fb 8 = Some target -> PTree.get _strcmp ve = None ->
  ordinary_steps ge (State linked_delay delay_try_actor (delay_actor_k k) ve te m)
    (strcmp_request actor target (delay_comparison_k ve (delay_scan_temps b ofs i target te) k) m).
Proof.
  cbn zeta. intros Linked Bound TargetPtr Config Index Fields Load Shadow.
  set (ge := globalenv program) in *.
  pose proof linked_delay_config_layout as Layout.
  rewrite Linked in Layout. unfold delay_config_layout in Layout. fold ge in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  destruct Layout as (_ & Array & Size).
  pose proof delay_actor_names_and_compare as Names. rewrite Linked in Names. destruct Names as (Name & Compare).
  fold ge in Name. destruct (PTree.get _Actor (genv_cenv ge)) as [aco|] eqn:ActorComposite; [|contradiction].
  destruct (defmap_callable _ _ _ Compare) as (fn & Symbol & Found).
  set (aofs := delay_actor_offset ofs i) in *.
  set (actor := Vptr b aofs) in *.
  set (temps := PTree.set _actor actor te).
  unfold delay_try_actor at 1. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := actor) |].
  { unfold delay_select_actor. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.add ofs (Ptrofs.repr 40))) (v2 := size_word i).
    - unfold delay_actor_array. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 40)) (bf := Full).
      + eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 40);
          [|reflexivity | exact Composite | exact Array]. now apply eval_struct_temp.
      + apply deref_loc_reference. reflexivity.
    - now apply eval_Etempvar.
    - unfold actor, aofs, delay_actor_offset.
      change (Some (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 40))
          (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge t_actor)) (Ptrofs.of_int64 (Int64.repr i))))) =
        Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (40 + 20 * i))))).
      rewrite Size. unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
      now rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
  unfold delay_compare_actor at 1. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := target) |].
  { change (Mem.load Mptr m fb (8 * 1) = Some target) in Load.
    apply (ConfigRecordNumberStep.eval_record_field ge ve _ m fb 1 target); [lia | | exact Load].
    rewrite PTree.gso by discriminate. exact Fields. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  unfold delay_call_compare, strcmp_request, delay_comparison_k, delay_scan_temps.
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + apply deref_loc_reference. reflexivity.
  - eapply eval_Econs with (v1 := actor).
    + unfold delay_actor_name. eapply eval_Elvalue with (loc := b) (ofs := aofs) (bf := Full).
      * replace aofs with (Ptrofs.add aofs (Ptrofs.repr 0)) at 1 by apply Ptrofs.add_zero.
        eapply eval_Efield_struct with (ofs := aofs) (co := aco) (delta := 0);
          [|reflexivity | exact ActorComposite | exact Name].
        apply eval_struct_temp. rewrite PTree.gso by discriminate. apply PTree.gss.
      * apply deref_loc_reference. reflexivity.
    + reflexivity.
    + eapply eval_Econs with (v1 := target); [apply eval_Etempvar, PTree.gss | | constructor].
      destruct target; try contradiction; reflexivity.
  - exact Found.
Qed.

Theorem delay_compare_selects_branch ge ve te k m r i :
  PTree.get _i te = Some (size_word i) -> 0 <= i < 32 ->
  ordinary_steps ge (Returnstate (Vint r) (delay_comparison_k ve te k) m)
    (let cmp := PTree.set _t'4 (Vint r) te in
     if Int.eq r Int.zero then State linked_delay delay_assign_durations (delay_actor_k k) ve cmp m
     else State linked_delay delay_loop (delay_loop_exit k) ve (PTree.set _i (size_word (i + 1)) cmp) m).
Proof.
  intros Index Bound. unfold delay_comparison_k. cbn zeta.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  unfold delay_match_guard at 1. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Int.eq r Int.zero) (v1 := Val.of_bool (Int.eq r Int.zero)).
    + eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.zero); [apply eval_Etempvar, PTree.gss | apply eval_Econst_int | reflexivity].
    + destruct (Int.eq r Int.zero); reflexivity.
  - destruct (Int.eq r Int.zero); [apply done |].
    unfold delay_actor_k at 1. eapply next; [apply ClightLocal.step_skip_or_continue_loop1; left; reflexivity |].
    eapply next; [apply ClightLocal.step_set with (v := size_word (i + 1)) |].
    { unfold delay_next_index. eapply eval_Ebinop with (v1 := size_word i) (v2 := Vint Int.one).
      - apply eval_Etempvar. cbn [set_opttemp]. now rewrite PTree.gso by discriminate.
      - apply eval_Econst_int.
      - change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (size_word (i + 1))).
        unfold Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
    eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

Local Definition delay_duration_layout (ge : genv) :=
  match PTree.get _Actor (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _start_ms (co_members co) = OK (12, Full) /\
      Ctypes.field_offset ge _work_ms (co_members co) = OK (16, Full)
  | None => False
  end.

Local Lemma linked_delay_duration_layout :
  match ProgramLink.linked with Some program => delay_duration_layout (globalenv program) | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma delay_copy_duration_steps ge ve te k m after src temp field slot b ofs delta v :
  (exists co, PTree.get _Actor (genv_cenv ge) = Some co /\
    Ctypes.field_offset ge field (co_members co) = OK (delta, Full)) ->
  temp <> _actor -> PTree.get src ve = Some (slot, tint) -> PTree.get _actor te = Some (Vptr b ofs) ->
  Mem.load Mint32 m slot 0 = Some (Vint v) ->
  Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) (Vint v) = Some after ->
  ordinary_steps ge (State linked_delay (delay_copy_duration src temp field) k ve te m)
    (State linked_delay Sskip k ve (PTree.set temp (Vint v) te) after).
Proof.
  intros (co & Composite & Offset) Temp Local Actor Load Store.
  unfold delay_copy_duration. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := Vint v) |].
  { eapply eval_Elvalue with (loc := slot) (ofs := Ptrofs.zero) (bf := Full).
    - now apply eval_Evar_local.
    - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [|apply done].
  eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr delta)) (bf := Full)
    (v2 := Vint v) (v := Vint v).
  - unfold delay_actor_duration. eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := delta);
      [|reflexivity | exact Composite | exact Offset].
    apply eval_struct_temp. rewrite PTree.gso by congruence. exact Actor.
  - apply eval_Etempvar, PTree.gss.
  - reflexivity.
  - eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
Qed.

Local Lemma delay_steps_append ge a b c : ordinary_steps ge a b -> ordinary_steps ge b c -> ordinary_steps ge a c.
Proof.
  intros First Second. apply clos_rt_rt1n.
  eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Theorem delay_selected_actor_updates program sb wb te k m middle after b ofs u v :
  let ge := globalenv program in
  let ve := delay_env sb wb in
  let temps := PTree.set _t'5 (Vint v) (PTree.set _t'6 (Vint u) te) in
  ProgramLink.linked = Some program -> PTree.get _actor te = Some (Vptr b ofs) ->
  Mem.load Mint32 m sb 0 = Some (Vint u) -> Mem.load Mint32 middle wb 0 = Some (Vint v) ->
  Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) (Vint u) = Some middle ->
  Mem.store Mint32 middle b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) (Vint v) = Some after ->
  ordinary_steps ge (State linked_delay delay_assign_durations k ve te m)
    (State linked_delay (delay_return_statement true) k ve temps after).
Proof.
  cbn zeta. intros Linked Actor Start Work StoreStart StoreWork.
  set (ge := globalenv program) in *.
  pose proof linked_delay_duration_layout as Layout.
  rewrite Linked in Layout. unfold delay_duration_layout in Layout. fold ge in Layout.
  destruct (PTree.get _Actor (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  destruct Layout as (StartOffset & WorkOffset).
  set (ve := delay_env sb wb).
  set (ret := delay_return_statement true).
  set (work := delay_copy_duration _work _t'5 _work_ms).
  set (start := delay_copy_duration _start _t'6 _start_ms).
  change (ordinary_steps ge (State linked_delay (Ssequence start (Ssequence work ret)) k ve te m)
    (State linked_delay ret k ve (PTree.set _t'5 (Vint v) (PTree.set _t'6 (Vint u) te)) after)).
  eapply next; [apply ClightLocal.step_seq |].
  eapply delay_steps_append.
  - eapply (delay_copy_duration_steps ge ve te (Kseq (Ssequence work ret) k) m middle _start _t'6 _start_ms sb b ofs 12 u);
      try reflexivity; try assumption; [exists co; auto | discriminate].
  - eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
    eapply delay_steps_append.
    + eapply (delay_copy_duration_steps ge ve (PTree.set _t'6 (Vint u) te) (Kseq ret k)
        middle after _work _t'5 _work_ms wb b ofs 16 v);
        try reflexivity; try assumption.
      * exists co; auto.
      * discriminate.
      * now rewrite PTree.gso by discriminate.
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.
