From SemFlow Require Import StartupWrites.
From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ScalarImage ProductionConfigImage.
From SemFlow Require ClightLocal ProcessPrivateStore ScalarArrayStore WritevMemory.

Local Open Scope logic.
Local Open Scope Z_scope.

Definition indexed_element t n id index :=
  Ederef (Ebinop Oadd (Evar id (tarray t n)) index (tptr t)) t.

Definition element t n id i := indexed_element t n id (Econst_int (Int.repr i) tint).

Fixpoint consecutive_stores t n id i operands tail :=
  match operands with
  | [] => tail
  | rhs :: rest => Ssequence (Sassign (element t n id i) rhs) (consecutive_stores t n id (i + 1) rest tail)
  end.

Fixpoint update_cells i (xs values : list val) : list val :=
  match values with
  | [] => xs
  | v :: rest => update_cells (i + 1) (upd_Znth i xs v) rest
  end.

Section IntegerArray.
Context {cs : compspecs} (sz : intsize) (sg : signedness).
Local Definition cell := Tint sz sg noattr.
Context (n : Z) (id : ident) (b : block) (view : SharedView) (ch : memory_chunk).
Context (ge : Clight.genv) (f : Clight.function) (k : cont) (ve : env) (te : temp_env).
Hypotheses (Capacity : n <= Int.max_signed) (Binding : ve ! id = Some (b, tarray cell n))
  (Private : b <> shared_block view) (Mode : access_mode cell = By_value ch).

Local Lemma eval_element m i :
  0 <= i < n -> @Clight.eval_lvalue ge ve te m (element cell n id i) b (Ptrofs.repr (sizeof cell * i)) Full.
Proof.
  intro Range. unfold element, indexed_element. apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := Vint (Int.repr i)).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_local.
    + apply deref_loc_reference. reflexivity.
  - constructor.
  - change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof cell))
      (Ptrofs.of_ints (Int.repr i))))) = Some (Vptr b (Ptrofs.repr (sizeof cell * i)))).
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
    now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
Qed.

Local Lemma eval_long_index m i tmp :
  0 <= i < n -> te ! tmp = Some (Vlong (Int64.repr i)) ->
  @Clight.eval_lvalue ge ve te m (indexed_element cell n id (Etempvar tmp tulong))
    b (Ptrofs.repr (sizeof cell * i)) Full.
Proof.
  intros Range Loaded. apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := Vlong (Int64.repr i)).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_local.
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof cell))
      (Ptrofs.of_int64 (Int64.repr i))))) = Some (Vptr b (Ptrofs.repr (sizeof cell * i)))).
    unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
    now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
Qed.

Definition assignment_value e v :=
  tc_val cell v /\ decode_val ch (encode_val ch v) = v /\
  forall m, exists raw, @Clight.eval_expr ge ve te m e raw /\
    Cop.sem_cast raw (typeof e) cell m = Some v.

Local Lemma private_store_lvalue i jm xs lhs e v cont F :
  0 <= i < n -> typeof lhs = cell ->
  @Clight.eval_lvalue ge ve te (m_dry jm) lhs b (Ptrofs.repr (sizeof cell * i)) Full ->
  assignment_value e v -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (tarray cell n) xs (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step ge
      (State f (Sassign lhs e) cont ve te (m_dry jm), Some view) E0
      (State f Sskip cont ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [b] (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh (tarray cell n) (upd_Znth i xs v) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Index LhsType Destination (Typed & Encode & Eval) Import Own.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  assert (Field : field_compatible (tarray cell n) [ArraySubsc i] (Vptr b Ptrofs.zero)) by
    (apply field_compatible_cons; now split).
  assert (Address : field_address (tarray cell n) [ArraySubsc i] (Vptr b Ptrofs.zero) =
    Vptr b (Ptrofs.repr (sizeof cell * i))).
  { rewrite field_compatible_field_address by exact Field.
    change (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (sizeof cell * i))) =
      Vptr b (Ptrofs.repr (sizeof cell * i))).
    now rewrite Ptrofs.add_zero_l. }
  destruct (@ScalarArrayStore.store_owned_array_cell cs jm cell ch n xs (Vptr b Ptrofs.zero) i v (Znth i xs) v F
    Index Mode ltac:(unfold cell; destruct sz, sg; reflexivity) (JMeq_refl _) (JMeq_refl _) Typed Encode Own) as (after & Store & Ghost & Updated).
  rewrite Address in Store. cbn [Mem.storev] in Store.
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Private Store) as Sync.
  destruct (Eval (m_dry jm)) as (raw & Right & Cast).
  assert (Scalar : Val.inject (fun _ => None) v v).
  { destruct v; try constructor.
    destruct sz, sg; contradiction. }
  pose proof (store_scalar_frame _ _ _ _ _ _ Store Scalar) as Keep.
  pose proof (image_scalar_store _ _ _ _ _ _ Store Scalar) as Image.
  exists after. split; [|exact (conj Sync (conj Ghost (conj Keep (conj Image (conj (writes_store [b] _ _ _ _ _ _ Store (or_introl eq_refl)) Updated)))))].
  apply OrdinaryViewStep with (synchronized := m_dry jm).
  - exact Import.
  - eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr (sizeof cell * i)) (bf := Full)
      (v2 := raw) (v := v).
    + exact Destination.
    + exact Right.
    + now rewrite LhsType.
    + rewrite LhsType. eapply assign_loc_value with (chunk := ch); [exact Mode | exact Store].
  - exact (shared_snapshot_round_trip _ _ _ Sync).
Qed.

Theorem private_store_cell i jm xs e v cont F :
  0 <= i < n -> assignment_value e v -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (tarray cell n) xs (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step ge
      (State f (Sassign (element cell n id i) e) cont ve te (m_dry jm), Some view) E0
      (State f Sskip cont ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [b] (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh (tarray cell n) (upd_Znth i xs v) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Index Eval Import Own.
  destruct (private_store_lvalue i jm xs (element cell n id i) e v cont F Index eq_refl
    (eval_element (m_dry jm) i Index)
    Eval Import Own) as (after & Step & Current & _ & Updated).
  exists after. exact (conj Step (conj Current Updated)).
Qed.

Theorem private_store_indexed_long i tmp jm xs e v cont F :
  0 <= i < n -> te ! tmp = Some (Vlong (Int64.repr i)) ->
  assignment_value e v -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (tarray cell n) xs (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step ge
      (State f (Sassign (indexed_element cell n id (Etempvar tmp tulong)) e) cont ve te (m_dry jm), Some view) E0
      (State f Sskip cont ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh (tarray cell n) (upd_Znth i xs v) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Index Loaded Eval Import Own.
  destruct (private_store_lvalue i jm xs (indexed_element cell n id (Etempvar tmp tulong)) e v cont F
    Index eq_refl (eval_long_index _ _ _ Index Loaded)
    Eval Import Own) as (after & Step & Sync & Ghost & _ & _ & _ & Updated).
  exists after. exact (conj Step (conj Sync (conj Ghost Updated))).
Qed.

Local Lemma append_store i jm xs e v tail F :
  0 <= i < n -> assignment_value e v -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (tarray cell n) xs (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step ge
      (State f (Ssequence (Sassign (element cell n id i) e) tail) k ve te (m_dry jm), Some view) E0
      (State f tail k ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [b] (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh (tarray cell n) (upd_Znth i xs v) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Index Eval Import Own.
  destruct (private_store_cell i jm xs e v (Kseq tail k) F Index Eval Import Own) as (after & Store & Sync & Updated).
  exists after. split; [|now split].
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
  - eapply OrdinaryViewStep with (synchronized := m_dry jm).
    + exact Import.
    + apply ClightLocal.step_seq.
    + exact (shared_snapshot_round_trip _ _ _ Import).
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | | reflexivity].
    apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry after).
    + exact Sync.
    + apply ClightLocal.step_skip_seq.
    + exact (shared_snapshot_round_trip _ _ _ Sync).
Qed.

(* The initializer syntax must match the generated statements. The proof
   runs the standard assignment rule for each cell and keeps the caller's
   frame and imported mapping throughout the path. *)
Theorem consecutive_private_stores operands values tail :
  Forall2 assignment_value operands values -> forall i jm xs F,
  0 <= i -> i + Zlength values <= n -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (tarray cell n) xs (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step ge
      (State f (consecutive_stores cell n id i operands tail) k ve te (m_dry jm), Some view) E0
      (State f tail k ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [b] (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh (tarray cell n) (update_cells i xs values) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  induction 1 as [|e v es vs Eval Operands IH]; intros i jm xs F Start End Import Own.
  - exists jm. split; [apply Smallstep.star_refl |]. split; [exact Import|]. split; [intros x H; exact H|]. split; [intros d x H; exact H|split; [apply writes_refl|exact Own]].
  - rewrite Zlength_cons in End. pose proof (Zlength_nonneg vs) as Nonnegative.
    destruct (append_store i jm xs e v (consecutive_stores cell n id (i + 1) es tail) F
      ltac:(lia) Eval Import Own) as (middle & First & Sync & Keep & FirstImage & FirstWrites & Current).
    destruct (IH (i + 1) middle _ F ltac:(lia) ltac:(lia) Sync Current) as (after & Rest & Synced & Later & LastImage & LastWrites & Updated).
    exists after. split; [|exact (conj Synced (conj (fun x H => Later x (Keep x H)) (conj (ProductionConfigImage.image_join _ _ _ FirstImage LastImage)
      (conj (writes_join _ _ _ _ FirstWrites LastWrites) Updated))))].
    cbn [consecutive_stores update_cells].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact First | exact Rest | reflexivity].
Qed.
End IntegerArray.
