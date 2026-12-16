From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem binop_lemmas4.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionFormatStore ProductionIovecStore TraceClight TraceWriteAll.
From SemFlow Require ClightLocal ProcessPrivateStore ProgramLink TraceRowsCall TraceWriteHeaderCall TraceWriteHeaderEntry WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition view_path ge view a b := Smallstep.star ordinary_view_step ge (a,Some view) E0 (b,Some view).
Lemma view_then ge view a b c : view_path ge view a b -> view_path ge view b c -> view_path ge view a c.
Proof. unfold view_path. intros X Y. eapply Smallstep.star_trans; [exact X|exact Y|reflexivity]. Qed.
Lemma view_next ge view f stmt k ve te m t target : import_shared (Some view) m = Some m ->
  ClightLocal.ordinary_step ge (State f stmt k ve te m) t -> import_shared (Some view) (state_mem t) = Some (state_mem t) ->
  view_path ge view t target -> view_path ge view (State f stmt k ve te m) target.
Proof.
  intros Sync Step After Tail. eapply view_then; [|exact Tail].
  apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m); [exact Sync|exact Step|exact (shared_snapshot_round_trip _ _ _ After)].
Qed.
Ltac view_seq sync := eapply view_next; [exact sync|apply ClightLocal.step_seq|exact sync|].
Ltac view_skip sync := eapply view_next; [exact sync|apply ClightLocal.step_skip_seq|exact sync|].
Definition member_lhs name base := Efield (Evar name t_iovec) (TraceWriteHeaderCall.member_id base)
  (TraceWriteHeaderCall.member_type base).
Lemma eval_compound p ve te m name b base : ProgramLink.linked = Some p -> ve ! name = Some (b,t_iovec) ->
  @Clight.eval_lvalue (globalenv p) ve te m (member_lhs name base) b (Ptrofs.repr (TraceWriteHeaderCall.member_offset base)) Full.
Proof.
  intros Link Local. pose proof TraceWriteHeaderCall.linked_header_layout as Layout. rewrite Link in Layout. specialize (Layout base).
  destruct ((genv_cenv (globalenv p)) ! _iovec) as [co|] eqn:Found; [|contradiction].
  unfold member_lhs. rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr (TraceWriteHeaderCall.member_offset base))).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (co := co) (delta := TraceWriteHeaderCall.member_offset base);
    [|reflexivity|exact Found|exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_local.
  - apply deref_loc_copy. reflexivity.
Qed.
Definition compound_assign name base rhs := Sassign (member_lhs name base) rhs.
Lemma compound_step p view k ve te name b base rhs v m after :
  ProgramLink.linked = Some p -> ve ! name = Some (b,t_iovec) -> import_shared (Some view) m = Some m ->
  import_shared (Some view) after = Some after -> @Clight.eval_expr (globalenv p) ve te m rhs v ->
  Cop.sem_cast v (typeof rhs) (TraceWriteHeaderCall.member_type base) m = Some v ->
  Mem.store (TraceWriteHeaderCall.member_chunk base) m b (TraceWriteHeaderCall.member_offset base) v = Some after ->
  view_path (globalenv p) view (State fn (compound_assign name base rhs) k ve te m) (State fn Sskip k ve te after).
Proof.
  intros Link Slot Sync Synced Expr Cast Store. apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m);
    [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Synced)].
  eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr (TraceWriteHeaderCall.member_offset base)) (bf := Full)
    (v2 := v) (v := v); [exact (eval_compound _ _ _ _ _ _ _ Link Slot)|exact Expr|exact Cast|].
  eapply assign_loc_value with (chunk := TraceWriteHeaderCall.member_chunk base); [now destruct base|].
  destruct base; exact Store.
Qed.
Definition copy_stmt name index := Sassign (Ederef (Ebinop Oadd (Etempvar _parts (tptr t_iovec))
  (Econst_int (Int.repr index) tint) (tptr t_iovec)) t_iovec) (Evar name t_iovec).
Lemma copy_step p view k ve te name b table row index bytes m after :
  ProgramLink.linked = Some p -> ve ! name = Some (b,t_iovec) -> te ! _parts = Some (Vptr table (Ptrofs.repr (48*row))) ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after ->
  b <> table -> 0 <= row < 32 -> 0 <= index < 3 -> Mem.loadbytes m b 0 16 = Some bytes ->
  Mem.storebytes m table (48*row+16*index) bytes = Some after ->
  view_path (globalenv p) view (State fn (copy_stmt name index) k ve te m) (State fn Sskip k ve te after).
Proof.
  intros Link Slot Parts Sync Synced Apart Row Index Load Store.
  pose proof TraceWriteHeaderEntry.linked_header_stack_layout as Layout. rewrite Link in Layout. destruct Layout as [Size _].
  assert (Align : match ProgramLink.linked with Some program => @Ctypes.alignof_blockcopy (globalenv program) t_iovec = 8 | None => False end)
    by (vm_compute; reflexivity). rewrite Link in Align.
  set (ofs := 48*row+16*index) in *.
  assert (Pos : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs) by (apply Ptrofs.unsigned_repr; unfold ofs;rep_lia).
  apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Synced)].
  eapply ClightLocal.step_assign with (loc := table) (ofs := Ptrofs.repr ofs) (bf := Full) (v2 := ptr b) (v := ptr b).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr table (Ptrofs.repr (48*row))) (v2 := Vint (Int.repr index));
      [now apply eval_Etempvar|constructor|].
    change (Some (Vptr table (Ptrofs.add (Ptrofs.repr (48*row)) (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv p) t_iovec))
      (Ptrofs.repr (Int.signed (Int.repr index)))))) = Some (Vptr table (Ptrofs.repr ofs))).
    rewrite Size,Int.signed_repr by rep_lia. now rewrite ptrofs_mul_repr,ptrofs_add_repr.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full); [now apply eval_Evar_local|apply deref_loc_copy; reflexivity].
  - reflexivity.
  - change (@Clight.assign_loc (globalenv p) t_iovec m table (Ptrofs.repr ofs) Full (ptr b) after).
    eapply assign_loc_copy with (bytes := bytes); rewrite ?Size,?Align,?Pos,?Ptrofs.unsigned_zero.
    + reflexivity.
    + intros. exists 0. lia.
    + intros. exists (6*row+2*index). unfold ofs. lia.
    + now left.
    + exact Load.
    + exact Store.
Qed.
