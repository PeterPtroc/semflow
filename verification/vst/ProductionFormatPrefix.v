From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import binop_lemmas4.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessReadOnly ProductionCsvRecord ProductionFormat ProductionFormatLiterals
  ProductionFormatStore ProductionRecordImage ProductionTraceStorage ProductionWorkerDispatch TraceCall TraceClight
  TraceFormatEntry TraceRecordProof TraceRowsCall.
From SemFlow Require ClightLocal ProductionMainSignal ProgramLink TraceRecordWrite.
Local Open Scope Z_scope.

Lemma format_symbols : match ProgramLink.linked with Some p =>
  PTree.get (trace_rename _snprintf) (prog_defmap p) = Some (Gfun snprintf_fn) /\
  PTree.get (trace_rename _strlen) (prog_defmap p) = Some (Gfun strlen_fn) /\
  TraceRecordWrite.member_at (globalenv p) __1595 _prefix 0 /\
  TraceRecordWrite.member_at (globalenv p) __1595 _suffix 96 /\
  TraceRecordWrite.member_at (globalenv p) _Actor _name 0 /\
  TraceRecordWrite.member_at (globalenv p) _iovec _iov_base 0 /\
  TraceRecordWrite.member_at (globalenv p) _iovec _iov_len 8
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition field_expr reg tag id ty :=
  Efield (Ederef (Etempvar reg (tptr (Tstruct tag noattr))) (Tstruct tag noattr)) id ty.
Lemma field_location ge ve te m reg tag id ty b ofs z :
  TraceRecordWrite.member_at ge tag id z -> PTree.get reg te = Some (Vptr b ofs) ->
  @Clight.eval_lvalue ge ve te m (field_expr reg tag id ty) b (Ptrofs.add ofs (Ptrofs.repr z)) Full.
Proof.
  unfold TraceRecordWrite.member_at. destruct (PTree.get tag (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  intros Layout Reg. eapply eval_Efield_struct with (co := co) (delta := z); try eassumption; [|reflexivity].
  eapply eval_Elvalue with (bf := Full).
  - apply eval_Ederef, eval_Etempvar. exact Reg.
  - apply deref_loc_copy. reflexivity.
Qed.
Lemma array_field ge ve te m reg tag id size b ofs z :
  TraceRecordWrite.member_at ge tag id z -> PTree.get reg te = Some (Vptr b (Ptrofs.repr ofs)) ->
  @Clight.eval_expr ge ve te m (field_expr reg tag id (tarray tuchar size)) (Vptr b (Ptrofs.repr (ofs + z))).
Proof.
  intros Layout Reg. rewrite <- ptrofs_add_repr. eapply eval_Elvalue; [eapply field_location; eassumption|].
  apply deref_loc_reference. reflexivity.
Qed.
Lemma record_get ge ve te m id ty b r z ch v :
  TraceRecordWrite.trace_layout ge -> In (_TraceRecord,id,z) TraceRecordWrite.trace_members ->
  PTree.get _record te = Some (TraceRecordWrite.slot_ptr b r) -> 0 <= r < trace_cap -> 0 <= z <= 30 ->
  access_mode ty = By_value ch -> Mem.load ch m b (row_offset r + z) = Some v ->
  @Clight.eval_expr ge ve te m (field_expr _record _TraceRecord id ty) v.
Proof.
  intros Layout Member Reg Range Bound Mode Load. eapply eval_Elvalue.
  - eapply field_location; [exact (TraceRecordWrite.layout_member _ _ _ _ Layout Member)|exact Reg].
  - eapply deref_loc_value; [exact Mode|]. rewrite ptrofs_add_repr. unfold Mem.loadv.
    rewrite Ptrofs.unsigned_repr; [exact Load|]. unfold TraceRecordWrite.slot_offset, trace_cap in *. rep_lia.
Qed.
Lemma format_global (ge : genv) ve te m id ty b : ve ! id = None -> Genv.find_symbol ge id = Some b ->
  access_mode ty = By_reference -> @Clight.eval_expr ge ve te m (Evar id ty) (Vptr b Ptrofs.zero).
Proof.
  intros Local Symbol Mode. eapply eval_Elvalue with (bf := Full); [eapply eval_Evar_global; eassumption|].
  now apply deref_loc_reference.
Qed.
Lemma event_lookup p ve te m code : ve ! (trace_rename _names) = None -> te ! _t'24 = Some (vint code) ->
  0 <= code <= 5 -> Genv.find_symbol (globalenv p) (trace_rename _names) = Some (literal_block p _names) ->
  Mem.load Mptr m (literal_block p _names) (8*code) = Some (literal_ptr p (event_id code)) ->
  @Clight.eval_expr (globalenv p) ve te m
    (Ederef (Ebinop Oadd (Evar (trace_rename _names) (tarray (tptr tuchar) 6))
      (Etempvar _t'24 tint) (tptr (tptr tuchar))) (tptr tuchar)) (literal_ptr p (event_id code)).
Proof.
  intros Local Code Bound Symbol Load. eapply eval_Elvalue with (bf := Full) (loc := literal_block p _names)
    (ofs := Ptrofs.repr (8*code)).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := literal_ptr p _names) (v2 := vint code).
    + eapply format_global; [exact Local|exact Symbol|reflexivity].
    + now apply eval_Etempvar.
    + change (Some (Vptr (literal_block p _names) (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8)
        (Ptrofs.repr (Int.signed (Int.repr code)))))) = Some (Vptr (literal_block p _names) (Ptrofs.repr (8*code)))).
      rewrite Int.signed_repr by rep_lia. now rewrite Ptrofs.add_zero_l,ptrofs_mul_repr.
  - eapply deref_loc_value with (chunk := Mptr); [reflexivity|]. unfold Mem.loadv.
    rewrite Ptrofs.unsigned_repr by rep_lia. exact Load.
Qed.

Definition after_prefix := match fn_body TraceRowsCall.format_fn with Ssequence _ tail => tail | _ => Sskip end.
Definition prefix_cont caller ve regs := Kcall (Some _t'1) TraceRowsCall.format_fn ve regs
  (Kseq (Sset _n (Etempvar _t'1 tint)) (Kseq after_prefix caller)).
Definition prefix_args p r code cfg cell pid :=
  [vint (r+1); literal_ptr p (event_id code); actor_at cfg cell; Vlong (Int64.repr pid)].
Definition row_regs (regs : temp_env) b r text row parts :=
  regs ! _record = Some (TraceRecordWrite.slot_ptr b r) /\
  regs ! _text = Some (Vptr text (Ptrofs.repr (144*row))) /\ regs ! _parts = Some parts.
Definition print_types := [tptr tuchar;tulong;tptr tuchar].
Ltac fmt_control step := eapply Relation_Operators.rt1n_trans;
  [split; [shelve|apply ReduceC; [exact I|step]]|].
Ltac fmt_seq := fmt_control ltac:(apply ClightLocal.step_seq).
Ltac fmt_skip := fmt_control ltac:(apply ClightLocal.step_skip_seq).
Ltac fmt_set val0 := eapply Relation_Operators.rt1n_trans; [split; [shelve|apply ReduceC;
  [exact I|eapply ClightLocal.step_set with (v := val0)]]|].
Ltac fmt_get layout range offset chunk load :=
  eapply record_get with (z := offset) (ch := chunk); [exact layout|cbn [TraceRecordWrite.trace_members In];tauto|
    reflexivity|exact range|lia|reflexivity|exact load].

Theorem linked_prefix_call p root proc w ep caller b r text row parts u v s m cfg cell id pid code result kind x y :
  ProgramLink.linked = Some p -> trace_image p ep m -> 0 <= r < trace_cap -> 0 <= code <= 5 -> 0 < pid <= Int.max_signed ->
  image_at m b r (actor_at cfg cell) id (Int.repr pid) code result kind x y ->
  exists regs, row_regs regs b r text row parts /\
    readonly_c_steps (globalenv p) root proc w
      (format_body caller (TraceRecordWrite.slot_ptr b r) (vint (r+1)) (Vptr text (Ptrofs.repr (144*row))) parts
        u v s (fn_body TraceRowsCall.format_fn) m)
      (print_call text (144*row) 96 (literal_ptr p ___stringlit_8) (prefix_args p r code cfg cell pid)
        (prefix_cont caller (format_env u v s) regs) m).
Proof.
  intros Link Image Range Bound Pid (Actor & _ & Process & Event & _).
  pose proof TraceRecordWrite.linked_layout as Layout. rewrite Link in Layout.
  pose proof format_symbols as Symbols. rewrite Link in Symbols. destruct Symbols as (Print & _ & Prefix & _ & Name & _).
  destruct (trace_event_name p ep m code Link Image Bound) as (Names & Lookup & _).
  destruct (trace_literal p ep m ___stringlit_8 prefix_format Link Image ltac:(right; left; reflexivity)) as (Fmt & _).
  set (ve := format_env u v s).
  set (te := format_regs (TraceRecordWrite.slot_ptr b r) (vint (r+1)) (Vptr text (Ptrofs.repr (144*row))) parts).
  set (regs := PTree.set _t'27 (vint pid) (PTree.set _t'26 (actor_at cfg cell)
    (PTree.set _t'25 (literal_ptr p (event_id code)) (PTree.set _t'24 (vint code) te)))).
  destruct (ProductionMainSignal.linked_function_value p ve regs m (trace_rename _snprintf) print_types tint snprintf_cc _ eq_refl Print)
    as (fn & Expr & Find).
  exists regs. split; [repeat split; reflexivity|]. unfold format_body. fold ve te.
  do 3 fmt_seq. fmt_set (vint code). { fmt_get Layout Range 20 Mint32 Event. }
  fmt_skip. fmt_seq. fmt_set (literal_ptr p (event_id code)).
  { eapply event_lookup; [reflexivity|reflexivity|exact Bound|exact Names|exact Lookup]. }
  fmt_skip. fmt_seq. fmt_set (actor_at cfg cell). { fmt_get Layout Range 0 Mptr Actor. }
  fmt_skip. fmt_seq. fmt_set (vint pid). { fmt_get Layout Range 16 Mint32 Process. }
  fmt_skip. eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl]. split; [reflexivity|].
  eapply ReduceVararg with (ptr := Vptr fn Ptrofs.zero) (fixed := print_types) (rty := tint) (cc := snprintf_cc);
    [reflexivity|reflexivity|change (3 < 7)%nat; lia|exact Expr|exact Find|].
  eapply eval_Econs with (v1 := Vptr text (Ptrofs.repr (144*row))); [|reflexivity|].
  { rewrite <- (Z.add_0_r (144*row)) at 1. eapply array_field; [exact Prefix|reflexivity]. }
  eapply eval_Econs with (v1 := Vlong (Int64.repr 96)); [constructor|reflexivity|].
  eapply eval_Econs with (v1 := literal_ptr p ___stringlit_8); [eapply format_global; [reflexivity|exact Fmt|reflexivity]|reflexivity|].
  eapply eval_Econs with (v1 := vint (r+1)); [apply eval_Etempvar; reflexivity|reflexivity|].
  eapply eval_Econs with (v1 := literal_ptr p (event_id code)); [apply eval_Etempvar; reflexivity|reflexivity|].
  eapply eval_Econs with (v1 := actor_at cfg cell); [|reflexivity|].
  { unfold actor_at,actor_ofs. rewrite <- (Z.add_0_r (40+20*cell)) at 2. eapply array_field with (z := 0); [exact Name|reflexivity]. }
  eapply eval_Econs with (v1 := Vlong (Int64.repr pid)); [|reflexivity|constructor].
  eapply eval_Ecast with (v1 := vint pid); [apply eval_Etempvar; reflexivity|].
  change (Some (Vlong (Int64.repr (Int.signed (Int.repr pid)))) = Some (Vlong (Int64.repr pid))).
  now rewrite Int.signed_repr by rep_lia.
  Unshelve. all: reflexivity.
Qed.
