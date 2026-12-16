From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionBufferOps ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer ClightLocal ProgramLink WorkerGet.

Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation vi n := (Vint (Int.repr n)).
Local Notation get := WorkerGet.scoped_get.

Definition get_call k b lane x := Callstate (Ctypes.Internal get) [ptr b; Buffer.lane_value lane; ptr x] k.
Definition get_params te b lane x := PTree.get _buffer te = Some (ptr b) /\
  PTree.get _type te = Some (Buffer.lane_value lane) /\ PTree.get _task te = Some (ptr x).
Definition scan_regs te b lane x total i := get_params te b lane x /\
  PTree.get _total te = Some (vi total) /\ PTree.get _index te = Some (vi i).
Local Definition tail s := match s with Ssequence _ t => t | _ => Sskip end.
Definition get_nonempty := tail (tail (tail (fn_body get))).
Definition scan_code := tail (tail get_nonempty).
Definition scan_loop := match scan_code with Ssequence s _ => s | _ => Sskip end.
Definition scan_rest := tail scan_code.
Definition scanning k te := State get scan_loop (Kseq scan_rest k) empty_env te.
Local Definition branch k te := State get (Sifthenelse
  (Ebinop Oeq (Etempvar _t'4 tuint) (Econst_int Int.zero tint) tint)
  (Sreturn (Some (Econst_int Int.zero tint))) Sskip) (Kseq get_nonempty k) empty_env te.

Ltac get_control := repeat first [mapped_seq|mapped_skip].
Ltac get_lt lhs rhs left_eval right_eval :=
  mapped_read ltac:(eapply BufferCheckExecution.positive_unsigned_guard with (cmp := Clt) (x := lhs) (y := rhs);
    [reflexivity|(left; reflexivity) || (right; reflexivity)|left_eval|right_eval|
     cbn [Int.cmpu]; unfold Int.ltu; repeat rewrite Int.unsigned_repr by rep_lia;
     destruct (zlt _ _); first [reflexivity|lia]]).

Local Lemma mapped_head program k m b n allowed lane x cap na nb :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  exists te, mapped_path (globalenv program) b n allowed (get_call k b lane x m) (branch k te m) /\
    get_params te b lane x /\ PTree.get _t'4 te = Some (vi (lane_count lane na nb)).
Proof.
  intros Linked Counts Words. pose proof linked_buffer_check_symbols as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (Buf & _). assert (Ix : 0 <= Buffer.lane_index lane < 2) by (destruct lane; simpl; lia).
  eexists. split.
  - mapped_read ltac:(apply ClightLocal.step_internal_function; buffer_entry_proof).
    mapped_seq. eapply mapped_trans; [eapply mapped_check; [exact Linked|exact Counts|exact Words|buffer_register]|].
    get_control. get_lt (Buffer.lane_index lane) 2 ltac:(eapply eval_Ecast with (v1 := Buffer.lane_value lane);
      [apply eval_Etempvar; buffer_register|reflexivity]) ltac:(constructor).
    get_control. mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (lane_count lane na nb));
      eapply eval_lane_reg; [exact Buf|exact Words|buffer_register|buffer_register]).
    mapped_skip. apply rt1n_refl.
  - repeat split; buffer_register.
Qed.

Theorem mapped_empty_get program k m b n allowed lane x cap na nb :
  ProgramLink.linked = Some program -> is_call_cont k -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  lane_count lane na nb = 0 ->
  mapped_path (globalenv program) b n allowed (get_call k b lane x m) (Returnstate (Vint Int.zero) k m).
Proof.
  intros Linked Caller Counts Words Empty.
  destruct (mapped_head _ k _ _ n allowed lane x _ _ _ Linked Counts Words) as (te & Path & _ & Reg).
  rewrite Empty in Reg. eapply mapped_trans; [exact Path|]. unfold branch.
  mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := vi 0) (v2 := vi 0); [now apply eval_Etempvar|constructor|reflexivity]|reflexivity]).
  mapped_read ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor|reflexivity|reflexivity]).
  assert (Call : call_cont (Kseq get_nonempty k) = k) by (destruct k; try contradiction; reflexivity).
  rewrite Call. apply rt1n_refl.
Qed.

Theorem mapped_start_scan program k m b n allowed lane x cap na nb :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  0 < lane_count lane na nb -> exists te, scan_regs te b lane x (na+nb) 0 /\
    mapped_path (globalenv program) b n allowed (get_call k b lane x m) (scanning k te m).
Proof.
  intros Linked Counts Words Positive.
  destruct (mapped_head _ k _ _ n allowed lane x _ _ _ Linked Counts Words) as (te & Path & (Buf & Kind & Task) & Reg).
  assert (NotZero : Int.eq (Int.repr (lane_count lane na nb)) Int.zero = false).
  { apply Int.eq_false. intro Eq. apply (f_equal Int.unsigned) in Eq.
    destruct Counts as (Cap & Na & Nb & _). rewrite Int.unsigned_repr, Int.unsigned_zero in Eq; [lia|].
    destruct lane; cbn [lane_count]; rep_lia. }
  eexists. split; [shelve|]. eapply mapped_trans; [exact Path|]. unfold branch.
  mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := vi (lane_count lane na nb)) (v2 := Vint Int.zero);
      [now apply eval_Etempvar|constructor|change (Some (Val.of_bool (Int.eq (Int.repr (lane_count lane na nb)) Int.zero)) = Some Vfalse);
        now rewrite NotZero]|reflexivity]).
  get_control. eapply mapped_trans; [eapply mapped_size; [exact Linked|exact Counts|exact Words|exact Buf]|].
  get_control. mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (na+nb)); apply eval_Etempvar, PTree.gss).
  get_control. mapped_read ltac:(eapply ClightLocal.step_set with (v := vi 0); constructor).
  get_control. apply rt1n_refl.
  Unshelve. repeat split; repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; auto.
Qed.
