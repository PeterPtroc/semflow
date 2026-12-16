From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightStackPrivate ProductionCFrame ProcessCore BufferClight ProductionBufferCheck ProductionSharedPath ProductionTaskImage.
From SemFlow Require Buffer ClightLocal ProgramLink TraceRecordWrite.
Local Open Scope Z_scope.
Local Notation task := Buffer.t_task.
Local Notation addr b z := (Vptr b (Ptrofs.repr z)).

Definition task_member reg field ty := Efield (Ederef (Etempvar reg (tptr task)) task) field ty.
Definition copy_values id (v : val) := v = Vptr id Ptrofs.zero \/ (exists x, v = Vint x) \/ (exists x, v = Vlong x).

Lemma eval_task_field ge te m reg field ty b z delta ch v :
  TraceRecordWrite.member_at ge _Task field delta -> PTree.get reg te = Some (addr b z) ->
  access_mode ty = By_value ch -> 0 <= z + delta <= Ptrofs.max_unsigned ->
  Mem.load ch m b (z + delta) = Some v ->
  @Clight.eval_expr ge empty_env te m (task_member reg field ty) v.
Proof.
  intros Layout Reg Mode Bound Load. eapply TraceRecordWrite.field_eval; [exact Layout|exact Reg|exact Mode|].
  cbn [Mem.loadv]. now rewrite ptrofs_add_repr, Ptrofs.unsigned_repr by assumption.
Qed.

Local Definition move reg field ty := Ssequence (Sset reg (task_member _src field ty))
  (Sassign (task_member _dest field ty) (Etempvar reg ty)).

Ltac mapped_read transition := eapply rt1n_trans; [split; [transition|left; reflexivity]|].
Ltac mapped_seq := mapped_read ltac:(apply ClightLocal.step_seq).
Ltac mapped_skip := mapped_read ltac:(apply ClightLocal.step_skip_seq).

(* During a private copy the destination is in an older frame. Save
   the caller continuation at every store, including nested calls. *)
Definition copy_path ge b n allowed caller := clos_refl_trans_1n state
  (fun s t => ClightLocal.ordinary_step ge s t /\ (state_mem s = state_mem t \/
    ((forall a, apart_stack below_main a s -> apart_cont below_main a caller) /\
     mapped_edit b n allowed (state_mem s) (state_mem t)))).

Lemma copy_trans ge b n allowed k s mid : copy_path ge b n allowed k s mid -> forall last,
  copy_path ge b n allowed k mid last -> copy_path ge b n allowed k s last.
Proof.
  induction 1 as [s|s next mid Step Tail IH]; intros last Rest; [exact Rest|].
  eapply rt1n_trans; [exact Step|exact (IH _ Rest)].
Qed.

Lemma copy_mapped ge b n allowed k s t : copy_path ge b (Z.min n 788) allowed k s t -> mapped_path ge b n allowed s t.
Proof.
  induction 1 as [s|s next t [Step Edit] Tail IH]; [constructor|].
  eapply rt1n_trans; [split; [exact Step|]|exact IH]. destruct Edit as [Same|[_ Write]]; [now left|exact Write].
Qed.

Local Lemma mapped_field ge te m b n allowed k base src x y reg field ty delta ch v after :
  (forall a, apart_cont below_main a k -> apart_cont below_main a base) ->
  TraceRecordWrite.member_at ge _Task field delta -> PTree.get _src te = Some (addr src x) ->
  PTree.get _dest (PTree.set reg v te) = Some (addr b y) -> access_mode ty = By_value ch ->
  0 <= x+delta <= Ptrofs.max_unsigned -> 0 <= y+delta <= Ptrofs.max_unsigned ->
  y+delta+size_chunk ch <= n -> allowed v -> sem_cast v ty ty m = Some v ->
  Mem.load ch m src (x+delta) = Some v -> Mem.store ch m b (y+delta) v = Some after ->
  copy_path ge b n allowed base (State copy_fn (move reg field ty) k empty_env te m)
    (State copy_fn Sskip k empty_env (PTree.set reg v te) after).
Proof.
  intros Outer Field Src Dst Mode From Into Limit Allow Cast Load Store.
  mapped_seq. mapped_read ltac:(eapply ClightLocal.step_set; eapply eval_task_field; eassumption).
  mapped_skip. eapply rt1n_trans; [|apply rt1n_refl]. split.
  - eapply ClightLocal.step_assign with (v2 := v) (v := v) (bf := Full).
    + eapply TraceRecordWrite.eval_member; [exact Field|exact Dst].
    + apply eval_Etempvar, PTree.gss.
    + exact Cast.
    + eapply assign_loc_value with (chunk := ch); [exact Mode|]. cbn [Mem.storev].
      now rewrite ptrofs_add_repr, Ptrofs.unsigned_repr by assumption.
  - right. split; [intros a [_ Stack]; exact (Outer a Stack)|]. right. exists ch, (y+delta), v. exact (conj (proj1 Into) (conj Limit (conj Allow Store))).
Qed.

Ltac buffer_entry_proof :=
  apply function_entry2_intro;
  [repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
  |vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
  |unfold list_disjoint; vm_compute; intros param temp Param Temp ->; intuition congruence
  |constructor|reflexivity].

Ltac buffer_register := cbn [set_opttemp]; repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; reflexivity.

Theorem mapped_task_copy ge m b n k src x y id kind value owner after :
  copy_layout ge -> is_call_cont k -> 0 <= x -> x+24 <= Ptrofs.max_unsigned ->
  0 <= y -> y+24 <= Ptrofs.max_unsigned -> y+24 <= n -> (src <> b \/ x+24 <= y \/ y+24 <= x) ->
  task_image m src x id kind value owner -> task_stores m b y id kind value owner after ->
  copy_path ge b n (copy_values id) k
    (Callstate (Ctypes.Internal copy_fn) [addr b y; addr src x] k m) (Returnstate Vundef k after).
Proof.
  intros (_ & _ & _ & Id & Kind & Value & Owner) Caller X Xend Y Yend N Apart
    (L0 & L8 & L12 & L16) (a & c & d & A & C & D & Last).
  mapped_read ltac:(apply ClightLocal.step_internal_function; buffer_entry_proof).
  Local Ltac move_scalar source offset target A C D layout typ chunk datum store :=
    eapply copy_trans;
    [eapply mapped_field with (ty := typ) (ch := chunk) (v := datum) (src := source) (x := offset) (y := target);
      [intros protected H; exact H|exact layout|buffer_register|buffer_register|reflexivity|lia|lia|cbn [size_chunk]; lia
      |unfold copy_values; eauto|reflexivity|
        repeat first [rewrite (Mem.load_store_other _ _ _ _ _ _ D) by (cbn [size_chunk]; tauto || lia)
          |rewrite (Mem.load_store_other _ _ _ _ _ _ C) by (cbn [size_chunk]; tauto || lia)
          |rewrite (Mem.load_store_other _ _ _ _ _ _ A) by (cbn [size_chunk]; tauto || lia)]; assumption
      |exact store]|].
  mapped_seq. move_scalar src x y A C D Id (tptr tuchar) Mint64 (Vptr id Ptrofs.zero) A. mapped_skip.
  mapped_seq. move_scalar src x y A C D Kind tint Mint32 (Vint (Int.repr kind)) C. mapped_skip.
  mapped_seq. move_scalar src x y A C D Value tint Mint32 (Vint (Int.repr value)) D. mapped_skip.
  move_scalar src x y A C D Owner tulong Mint64 (Vlong (Int64.repr owner)) Last.
  mapped_read ltac:(eapply ClightLocal.step_skip_call; [exact Caller|reflexivity]). constructor.
Qed.
