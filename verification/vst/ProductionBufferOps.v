From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer ClightLocal ProgramLink TraceRecordWrite.
Local Open Scope Z_scope.
Local Notation task := Buffer.t_task.
Local Notation buffer := Buffer.t_buffer.
Local Notation addr b z := (Vptr b (Ptrofs.repr z)).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation vi n := (Vint (Int.repr n)).

Definition lane_ref reg := Ederef (Ebinop Oadd BufferCheckExecution.counts_expr (Etempvar reg tint) (tptr tuint)) tuint.
Definition slot_expr ix := Ebinop Oadd
  (Efield (Ederef (Etempvar _buffer (tptr buffer)) buffer) _slots (tarray task 32)) ix (tptr task).

Lemma lane_address ge te m b lane reg :
  buffer_layout ge -> PTree.get _buffer te = Some (ptr b) -> PTree.get reg te = Some (Buffer.lane_value lane) ->
  @Clight.eval_lvalue ge empty_env te m (lane_ref reg) b (Ptrofs.repr (lane_pos lane)) Full.
Proof.
  intros Layout Buf Ix. unfold buffer_layout in Layout.
  destruct (PTree.get _Buffer (genv_cenv ge)) as [co|] eqn:Def; [|contradiction].
  apply eval_Ederef. eapply eval_Ebinop with (v1 := addr b 4) (v2 := Buffer.lane_value lane).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr 4) (bf := Full).
    + exact (BufferCheckExecution.field_lvalue _ _ _ _ _ _ _ _ _ Buf Def (proj2 Layout)).
    + now apply deref_loc_reference.
  - now apply eval_Etempvar.
  - destruct lane; reflexivity.
Qed.

Lemma eval_lane_reg ge te m b cap na nb lane reg :
  buffer_layout ge -> buffer_words m b cap na nb -> PTree.get _buffer te = Some (ptr b) ->
  PTree.get reg te = Some (Buffer.lane_value lane) ->
  @Clight.eval_expr ge empty_env te m (lane_ref reg) (vi (lane_count lane na nb)).
Proof.
  intros Layout Words Buf Reg. eapply eval_Elvalue with (bf := Full).
  - exact (lane_address _ _ _ _ _ _ Layout Buf Reg).
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|].
    pose proof (lane_load _ _ _ _ _ lane Words) as Load. destruct lane; exact Load.
Qed.

Lemma eval_slot ge te m b ix i :
  copy_layout ge -> PTree.get _buffer te = Some (ptr b) -> typeof ix = tuint -> 0 <= i < 32 ->
  @Clight.eval_expr ge empty_env te m ix (vi i) ->
  @Clight.eval_expr ge empty_env te m (slot_expr ix) (addr b (slot_pos i)).
Proof.
  intros (_ & Size & Slots & _) Buf Ty Bound Eval. eapply eval_Ebinop with (v1 := addr b 16) (v2 := vi i).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr 16) (bf := Full).
    + exact (TraceRecordWrite.eval_member ge te m _buffer _Buffer _slots (tarray task 32) b Ptrofs.zero 16 Slots Buf).
    + now apply deref_loc_reference.
  - exact Eval.
  - rewrite Ty. change (Some (Vptr b (Ptrofs.add (Ptrofs.repr 16)
      (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge task)) (Ptrofs.of_intu (Int.repr i))))) = Some (addr b (slot_pos i))).
    rewrite Size. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia.
    now rewrite ptrofs_mul_repr, ptrofs_add_repr.
Qed.

Definition copy_call dst src := Scall None
  (Evar (buffer_name _task_copy) (Tfunction [tptr task; tptr task] tvoid cc_default)) [dst; src].

Theorem stack_copy_call ge f te k m b n src x y id kind value owner after dst arg :
  copy_layout ge -> 0 <= x -> x+24 <= Ptrofs.max_unsigned -> 0 <= y -> y+24 <= Ptrofs.max_unsigned ->
  y+24 <= n -> (src <> b \/ x+24 <= y \/ y+24 <= x) ->
  task_image m src x id kind value owner -> task_stores m b y id kind value owner after ->
  typeof dst = tptr task -> typeof arg = tptr task ->
  @Clight.eval_expr ge empty_env te m dst (addr b y) -> @Clight.eval_expr ge empty_env te m arg (addr src x) ->
  copy_path ge b n (copy_values id) (Kcall None f empty_env te k) (State f (copy_call dst arg) k empty_env te m) (State f Sskip k empty_env te after).
Proof.
  intros Layout X Xe Y Ye N Apart Image Copy Td Ts Dst Src.
  pose proof (proj1 Layout) as Found. unfold resolves in Found.
  destruct (Genv.find_symbol ge (buffer_name _task_copy)) as [g|] eqn:Name; [|contradiction].
  mapped_read ltac:(eapply ClightLocal.step_call with (vf := ptr g) (tyargs := [tptr task; tptr task])
    (tyres := tvoid) (cconv := cc_default) (fd := Ctypes.Internal copy_fn) (vargs := [addr b y; addr src x]);
    [reflexivity|eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Name]|now apply deref_loc_reference]
    |eapply eval_Econs with (v1 := addr b y); [exact Dst|now rewrite Td|];
     eapply eval_Econs with (v1 := addr src x); [exact Src|now rewrite Ts|constructor]
    |exact Found|reflexivity]).
  eapply copy_trans; [eapply mapped_task_copy; [exact Layout|exact I|eassumption..]|].
  mapped_read ltac:(apply ClightLocal.step_returnstate). constructor.
Qed.

Theorem mapped_copy_call ge f te k m b n src x y id kind value owner after dst arg :
  copy_layout ge -> 0 <= x -> x+24 <= Ptrofs.max_unsigned -> 0 <= y -> y+24 <= Ptrofs.max_unsigned ->
  y+24 <= Z.min n 788 -> (src <> b \/ x+24 <= y \/ y+24 <= x) ->
  task_image m src x id kind value owner -> task_stores m b y id kind value owner after ->
  typeof dst = tptr task -> typeof arg = tptr task ->
  @Clight.eval_expr ge empty_env te m dst (addr b y) -> @Clight.eval_expr ge empty_env te m arg (addr src x) ->
  mapped_path ge b n (copy_values id) (State f (copy_call dst arg) k empty_env te m) (State f Sskip k empty_env te after).
Proof.
  intros. eapply copy_mapped. apply (stack_copy_call ge f te k m b (Z.min n 788) src x y id kind value owner after dst arg); assumption.
Qed.

Lemma eval_id_nonnull ge te m id reg digit :
  Mem.load Mint8unsigned m id 0 = Some (vi digit) -> PTree.get reg te = Some (ptr id) ->
  @Clight.eval_expr ge empty_env te m (Ebinop One (Etempvar reg (tptr tuchar))
    (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint) Vtrue.
Proof.
  intros Load Reg. assert (Valid : Mem.valid_pointer m id 0 = true).
  { apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [|apply perm_any_N].
    exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) 0 ltac:(cbn; lia)). }
  eapply eval_Ebinop with (v1 := ptr id) (v2 := Vlong Int64.zero).
  - now apply eval_Etempvar.
  - eapply eval_Ecast with (v1 := Vint Int.zero); [constructor|reflexivity].
  - change (option_map Val.of_bool (if orb (Mem.valid_pointer m id 0) (Mem.valid_pointer m id (-1))
      then Some true else None) = Some Vtrue). now rewrite Valid.
Qed.
