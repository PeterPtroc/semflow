From Coq Require Import Bool List ZArith Lia Relation_Operators.
From compcert Require Import AST Ctypes Clight Coqlib Cop Errors Integers Maps Memory Values.
From SemFlow Require ClightLocal ProductionConfigImage ScalarImage.

Import ListNotations.
Local Open Scope Z_scope.

(* A checker for scalar aggregate initialization on private stack blocks. *)
Lemma allocated_scalar_image ge e m vars e' after :
  alloc_variables ge e m vars e' after -> forall x,
  ~ Mem.valid_block m x -> Mem.valid_block after x -> ScalarImage.scalar_image after x.
Proof.
  induction 1 as [|e m id ty vars middle b e' after Alloc Tail IH]; intros x Fresh Valid; [contradiction|].
  destruct (plt x (Mem.nextblock middle)) as [Live|New]; [|now apply IH].
  destruct (Mem.valid_block_alloc_inv _ _ _ _ _ Alloc _ Live) as [->|Old]; [|contradiction].
  apply (ScalarImage.stack_scalar_frame _ _ _ _ _ _ Tail).
  exact (proj1 (ScalarImage.fresh_scalar_image _ _ _ _ _ Alloc)).
Qed.

Theorem entry_scalar_image ge fn args m le te after :
  function_entry2 ge fn args m le te after -> forall x,
  ~ Mem.valid_block m x -> Mem.valid_block after x -> ScalarImage.scalar_image after x.
Proof. inversion 1. eapply allocated_scalar_image; eassumption. Qed.

Definition place := (ident * type * ptrofs)%type.

Fixpoint local_place (ge : genv) (a : expr) : option place :=
  match a with
  | Evar id ty => Some (id, ty, Ptrofs.zero)
  | Efield base id _ =>
      match local_place ge base with
      | Some (local, ty, offset) =>
          let field :=
            match typeof base with
            | Tstruct tag _ =>
                match PTree.get tag (genv_cenv ge) with
                | Some co => field_offset ge id (co_members co)
                | None => Error []
                end
            | Tunion tag _ =>
                match PTree.get tag (genv_cenv ge) with
                | Some co => union_field_offset ge id (co_members co)
                | None => Error []
                end
            | _ => Error []
            end in
          match field with
          | OK (delta, Full) => Some (local, ty, Ptrofs.add offset (Ptrofs.repr delta))
          | _ => None
          end
      | None => None
      end
  | Ederef (Ebinop Oadd base (Econst_int index index_type) _) _ =>
      match local_place ge base, access_mode (typeof base), classify_add (typeof base) index_type with
      | Some (local, ty, offset), By_reference, add_case_pi elem si =>
          Some (local, ty, Ptrofs.add offset
            (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge elem)) (ptrofs_of_int si index)))
      | _, _, _ => None
      end
  | _ => None
  end.

Local Lemma eval_reference ge le te m a b offset :
  eval_lvalue ge le te m a b offset Full -> (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
  eval_expr ge le te m a (Vptr b offset).
Proof.
  intros Lvalue [Reference|Copy]; eapply eval_Elvalue; [exact Lvalue | now apply deref_loc_reference
                                                  |exact Lvalue | now apply deref_loc_copy].
Qed.

Lemma local_place_sound ge le te m a local ty offset b :
  local_place ge a = Some (local, ty, offset) -> PTree.get local le = Some (b, ty) ->
  eval_lvalue ge le te m a b offset Full.
Proof.
  revert a local ty offset b. fix IH 1. destruct a; intros local ty offset block_at Check Lookup; try discriminate Check.
  - cbn [local_place] in Check. inversion Check; subst. now apply eval_Evar_local.
  - destruct a as [| | | | | | | | |op a1 a2 sum_type| | | |]; try discriminate Check.
    destruct op; try discriminate Check.
    destruct a2 as [index index_type| | | | | | | | | | | | |]; try discriminate Check.
    cbn [local_place] in Check.
    destruct (local_place ge a1) as [[[id base_ty] base_ofs]|] eqn:Base; try discriminate Check.
    destruct (access_mode (typeof a1)) eqn:Access; try discriminate Check.
    destruct (classify_add (typeof a1) index_type) eqn:Add; try discriminate Check.
    inversion Check; subst. apply eval_Ederef.
    eapply eval_Ebinop with (v1 := Vptr block_at base_ofs) (v2 := Vint index).
    + eapply eval_reference; [eapply IH; [exact Base|exact Lookup] | now left].
    + constructor.
    + cbn [sem_binary_operation typeof]. unfold sem_add. now rewrite Add.
  - cbn [local_place] in Check.
    destruct (local_place ge a) as [[[id base_ty] base_ofs]|] eqn:Base; try discriminate Check.
    destruct (typeof a) as [| | | | | | |tag attrs|tag attrs] eqn:BaseType; try discriminate Check;
      destruct (PTree.get tag (genv_cenv ge)) as [co|] eqn:Composite; try discriminate Check.
    + destruct (field_offset ge i (co_members co)) as [[delta bf]|] eqn:Field; try discriminate Check.
      destruct bf; try discriminate Check. inversion Check; subst.
      eapply eval_Efield_struct; [|exact BaseType|exact Composite|exact Field].
      eapply eval_reference; [eapply IH; [exact Base|exact Lookup] | rewrite BaseType; now right].
    + destruct (union_field_offset ge i (co_members co)) as [[delta bf]|] eqn:Field; try discriminate Check.
      destruct bf; try discriminate Check. inversion Check; subst.
      eapply eval_Efield_union; [|exact BaseType|exact Composite|exact Field].
      eapply eval_reference; [eapply IH; [exact Base|exact Lookup] | rewrite BaseType; now right].
Qed.

Definition numeric (v : val) : bool :=
  match v with Vint _ | Vlong _ => true | _ => false end.

Definition only_numeric v :=
  match v with Some n => if numeric n then Some n else None | None => None end.

Fixpoint constant_value (a : expr) : option val :=
  match a with
  | Econst_int n _ => Some (Vint n)
  | Econst_long n _ => Some (Vlong n)
  | Eunop Oneg arg _ =>
      match constant_value arg with Some v => only_numeric (sem_neg v (typeof arg)) | None => None end
  | Ecast arg ty =>
      match constant_value arg with
      | Some v => only_numeric (sem_cast v (typeof arg) ty Mem.empty)
      | None => None
      end
  | _ => None
  end.

Local Lemma only_numeric_sound r v :
  only_numeric r = Some v -> r = Some v /\ numeric v = true.
Proof. destruct r as [n|]; cbn; try discriminate. destruct (numeric n) eqn:Number; inversion 1; subst; auto. Qed.

Local Lemma numeric_cast v from to m m' :
  numeric v = true -> sem_cast v from to m = sem_cast v from to m'.
Proof. destruct v; try discriminate; unfold sem_cast; now destruct (classify_cast from to). Qed.

Local Lemma constant_value_sound ge le te m a v :
  constant_value a = Some v -> eval_expr ge le te m a v /\ numeric v = true.
Proof.
  revert v. induction a; intros v Check; try discriminate Check;
    try solve [inversion Check; split; constructor].
  - destruct u; try discriminate Check. cbn [constant_value] in Check.
    destruct (constant_value a) as [input|] eqn:Value; try discriminate Check.
    destruct (IHa _ eq_refl) as [Eval Numeric].
    apply only_numeric_sound in Check as [Result Number]. split; [|exact Number].
    eapply eval_Eunop; [exact Eval | exact Result].
  - cbn [constant_value] in Check.
    destruct (constant_value a) as [input|] eqn:Value; try discriminate Check.
    destruct (IHa _ eq_refl) as [Eval Numeric].
    apply only_numeric_sound in Check as [Result Number]. split; [|exact Number].
    eapply eval_Ecast; [exact Eval | now rewrite (numeric_cast _ _ _ m Mem.empty Numeric)].
Qed.

Definition stack_layout (vars : list (ident * type)) :=
  fold_left (fun types '(id, ty) => PTree.set id ty types) vars (PTree.empty type).

Definition stack_frame (ge : genv) (types : PTree.t type) (le : env) before m :=
  forall id ty, PTree.get id types = Some ty ->
    exists b, PTree.get id le = Some (b, ty) /\ ~ Mem.valid_block before b /\
      Mem.range_perm m b 0 (@Ctypes.sizeof ge ty) Cur Freeable.

Definition stack_blocks_disjoint (le : env) :=
  forall id other b peer ty other_ty,
    PTree.get id le = Some (b, ty) -> PTree.get other le = Some (peer, other_ty) -> id <> other -> b <> peer.

Definition outside_stack_types (types : PTree.t type) (le : env) b :=
  forall id ty, PTree.get id types = Some ty -> PTree.get id le <> Some (b, ty).

Definition outside_stack_bytes (ge : genv) (types : PTree.t type) (le : env) b ofs :=
  forall id ty, PTree.get id types = Some ty -> PTree.get id le = Some (b, ty) ->
    ~ (0 <= ofs < @Ctypes.sizeof ge ty).

Lemma old_block_outside_stack ge types le before m b :
  stack_frame ge types le before m -> Mem.valid_block before b -> outside_stack_types types le b.
Proof.
  intros Stack Old id ty Layout Binding. destruct (Stack _ _ Layout) as (slot & Found & Fresh & _).
  rewrite Binding in Found. injection Found as <-. contradiction.
Qed.

Local Lemma alloc_variables_disjoint ge le m vars le' after :
  alloc_variables ge le m vars le' after ->
  stack_blocks_disjoint le ->
  (forall id b ty, PTree.get id le = Some (b, ty) -> Mem.valid_block m b) ->
  stack_blocks_disjoint le'.
Proof.
  induction 1 as [le m | le m id ty vars allocated b after le' Alloc Rest IH]; [auto|].
  intros Distinct Old. apply IH.
  - intros x y p q tx ty' X Y Apart. rewrite !PTree.gsspec in X, Y.
    destruct (peq x id) as [->|OtherX], (peq y id) as [->|OtherY]; try contradiction.
    + injection X as <- _. intro Equal. subst q. eapply Mem.fresh_block_alloc; [exact Alloc|eapply Old; exact Y].
    + injection Y as <- _. intro Equal. subst p. eapply Mem.fresh_block_alloc; [exact Alloc|eapply Old; exact X].
    + eapply Distinct; eassumption.
  - intros x p tx Get. rewrite PTree.gsspec in Get. destruct (peq x id).
    + injection Get as <- _. eapply Mem.valid_new_block; exact Alloc.
    + eapply Mem.valid_block_alloc; [exact Alloc|eapply Old; exact Get].
Qed.

Theorem function_entry_has_disjoint_stack ge fn args m le te after :
  function_entry2 ge fn args m le te after -> stack_blocks_disjoint le.
Proof.
  inversion 1 as [Vars Params Separate Allocated Bound].
  eapply alloc_variables_disjoint; [exact Allocated | | ];
    unfold stack_blocks_disjoint; intros; now rewrite PTree.gempty in *.
Qed.

Definition stack_scalar := (ident * Z * memory_chunk)%type.

Definition scalar_load (le : env) (m : mem) (cell : stack_scalar) (value : option val) : Prop :=
  match value with
  | None => True
  | Some v => let '(id, ofs, chunk) := cell in
      forall b ty, PTree.get id le = Some (b, ty) -> Mem.load chunk m b ofs = Some v
  end.

Local Definition load_after_store id offset chunk v (cell : stack_scalar) previous :=
  let '(name, start, load_chunk) := cell in
  if Pos.eqb name id then
    if chunk_eq chunk load_chunk then
      if Z.eqb start offset then Some (Val.load_result chunk v)
      else if (start + size_chunk load_chunk <=? offset) || (offset + size_chunk chunk <=? start)
           then previous else None
    else if (start + size_chunk load_chunk <=? offset) || (offset + size_chunk chunk <=? start)
         then previous else None
  else previous.

Local Lemma load_after_store_sound le m after id b ty offset chunk v cell previous :
  stack_blocks_disjoint le -> PTree.get id le = Some (b, ty) -> Mem.store chunk m b offset v = Some after ->
  scalar_load le m cell previous -> scalar_load le after cell (load_after_store id offset chunk v cell previous).
Proof.
  intros Distinct At Store Old. destruct cell as [[name start] load_chunk]. unfold load_after_store.
  destruct (Pos.eqb_spec name id) as [->|Apart].
  - assert (Retained : (start + size_chunk load_chunk <=? offset) || (offset + size_chunk chunk <=? start) = true ->
        scalar_load le after (id, start, load_chunk) previous).
    { intros Clear. destruct previous as [p|]; [|exact I].
      intros peer tp Here. apply orb_true_iff in Clear as [Before|After]; [apply Z.leb_le in Before|apply Z.leb_le in After];
        erewrite Mem.load_store_other by (exact Store || (right; lia)); now apply (Old peer tp). }
    destruct (chunk_eq chunk load_chunk) as [<-|Different].
    + destruct (Z.eqb_spec start offset) as [-> | Other].
      * intros peer tp Here. rewrite At in Here. injection Here as <- _. eapply Mem.load_store_same; exact Store.
      * destruct (_ || _); [apply Retained; reflexivity|exact I].
    + destruct (_ || _); [apply Retained; reflexivity|exact I].
  - destruct previous as [p|]; [|exact I]. intros peer tp Here.
    erewrite Mem.load_store_other; [now apply (Old peer tp) | exact Store |].
    left. eapply Distinct; eassumption.
Qed.

Definition initializer_load (ge : genv) s cell previous :=
  match s with
  | Sassign lhs rhs =>
      match local_place ge lhs, access_mode (typeof lhs), constant_value rhs with
      | Some (id, _, offset), By_value chunk, Some input =>
          match sem_cast input (typeof rhs) (typeof lhs) Mem.empty with
          | Some v => load_after_store id (Ptrofs.unsigned offset) chunk v cell previous
          | None => None
          end
      | _, _, _ => None
      end
  | _ => previous
  end.

Local Definition checked_store (ge : genv) (types : PTree.t type) lhs rhs : bool :=
  match local_place ge lhs, access_mode (typeof lhs), constant_value rhs with
  | Some (id, ty, offset), By_value chunk, Some v =>
      match PTree.get id types, sem_cast v (typeof rhs) (typeof lhs) Mem.empty with
      | Some allocated_type, Some _ =>
          if type_eq allocated_type ty then
            let start := Ptrofs.unsigned offset in
            (start + size_chunk chunk <=? @Ctypes.sizeof ge ty) &&
            (start mod align_chunk chunk =? 0)
          else false
      | _, _ => false
      end
  | _, _, _ => false
  end.

Definition checked_initializer (ge : genv) (types : PTree.t type) s :=
  match s with
  | Sassign lhs rhs => checked_store ge types lhs rhs
  | Sset _ rhs => match constant_value rhs with Some _ => true | None => false end
  | _ => false
  end.

Local Lemma checked_store_sound ge types fn le te before m k lhs rhs :
  checked_store ge types lhs rhs = true -> stack_frame ge types le before m ->
  exists after,
    ClightLocal.ordinary_step ge (State fn (Sassign lhs rhs) k le te m) (State fn Sskip k le te after) /\
    Mem.mem_access after = Mem.mem_access m /\
    ScalarImage.scalar_frame m after /\ ProductionConfigImage.image_frame m after /\
    stack_frame ge types le before after /\
    Mem.unchanged_on (outside_stack_bytes ge types le) m after /\
    (stack_blocks_disjoint le -> forall cell previous, scalar_load le m cell previous ->
      scalar_load le after cell (initializer_load ge (Sassign lhs rhs) cell previous)).
Proof.
  unfold checked_store.
  destruct (local_place ge lhs) as [[[local ty] offset]|] eqn:Place; try discriminate.
  destruct (access_mode (typeof lhs)) as [chunk| | |] eqn:Mode; try discriminate.
  destruct (constant_value rhs) as [input|] eqn:Value; try discriminate.
  destruct (PTree.get local types) as [allocated|] eqn:Allocated; try discriminate.
  destruct (sem_cast input (typeof rhs) (typeof lhs) Mem.empty) as [v|] eqn:Cast; try discriminate.
  destruct (type_eq allocated ty) as [->|]; try discriminate.
  intros Check Frame. apply andb_true_iff in Check as [Bound Aligned].
  apply Z.leb_le in Bound. apply Z.eqb_eq in Aligned.
  destruct (Frame _ _ Allocated) as [b [Lookup [Fresh Perm]]].
  assert (Mem.valid_access m chunk b (Ptrofs.unsigned offset) Writable) as Access.
  { split.
    - intros at_offset InChunk. apply Mem.perm_implies with (p1 := Freeable); [apply Perm|constructor].
      pose proof (Ptrofs.unsigned_range offset). lia.
    - apply Z.mod_divide in Aligned; [exact Aligned|pose proof (align_chunk_pos chunk); lia]. }
  destruct (Mem.valid_access_store _ _ _ _ v Access) as [after Store]. exists after.
  destruct (constant_value_sound ge le te m _ _ Value) as [Eval Number].
  split.
  - eapply ClightLocal.step_assign with (v := v).
    + eapply local_place_sound; eassumption.
    + exact Eval.
    + now rewrite (numeric_cast _ _ _ m Mem.empty Number).
    + eapply assign_loc_value; eassumption.
  - split; [eapply Mem.store_access; exact Store|].
    assert (Scalar : Val.inject (fun _ => None) v v).
    { assert (Inj : Val.inject (fun _ => None) input input) by (destruct input; try discriminate Number; constructor).
        destruct (sem_cast_inject _ _ _ _ _ _ _ Mem.empty Cast Inj
          (ScalarImage.scalar_images_inject (fun _ => false) Mem.empty ltac:(intros a H; discriminate H)))
          as (out & Result & ValueInj). rewrite Cast in Result. now injection Result as <-. }
    split; [eapply ScalarImage.store_scalar_frame; eassumption|].
    split; [eapply ProductionConfigImage.image_scalar_store; eassumption|].
    split.
    + intros id local_ty Local. destruct (Frame _ _ Local) as [peer [PeerLookup [PeerFresh PeerPerm]]].
      exists peer. split; [exact PeerLookup|]. split; [exact PeerFresh|].
      intros ofs Range. eapply Mem.perm_store_1; [exact Store | now apply PeerPerm].
    + split.
      * eapply Mem.store_unchanged_on; [exact Store|]. intros ofs Range Outside.
        apply (Outside _ _ Allocated Lookup). pose proof (Ptrofs.unsigned_range offset). lia.
      * intros Distinct cell previous Old. cbn [initializer_load]. rewrite Place, Mode, Value, Cast.
        eapply load_after_store_sound; eassumption.
Qed.

Definition initializer_keeps_temp (id : ident) s :=
  match s with Sset changed _ => negb (Pos.eqb id changed) | _ => true end.

Definition initializer_temp id s previous :=
  match s with
  | Sset changed rhs => if Pos.eqb id changed then constant_value rhs else previous
  | _ => previous
  end.

Theorem checked_initializer_sound ge types fn le te before m k s :
  checked_initializer ge types s = true -> stack_frame ge types le before m ->
  exists te' after,
    ClightLocal.ordinary_step ge (State fn s k le te m) (State fn Sskip k le te' after) /\
    Mem.mem_access after = Mem.mem_access m /\
    ScalarImage.scalar_frame m after /\ ProductionConfigImage.image_frame m after /\
    stack_frame ge types le before after /\
    Mem.unchanged_on (outside_stack_bytes ge types le) m after /\
    (forall id, initializer_keeps_temp id s = true -> PTree.get id te' = PTree.get id te) /\
    (forall id, PTree.get id te' = initializer_temp id s (PTree.get id te)) /\
    (stack_blocks_disjoint le -> forall cell previous, scalar_load le m cell previous ->
      scalar_load le after cell (initializer_load ge s cell previous)).
Proof.
  destruct s; cbn [checked_initializer]; try discriminate.
  - intros Check Frame. destruct (checked_store_sound ge types fn le te before m k e e0 Check Frame)
      as (after & Step & Access & Image & Closed & Preserved & Stable & Loaded).
    exists te, after. split; [exact Step|]. split; [exact Access|]. split; [exact Image|]. split; [exact Closed|]. split; [exact Preserved|].
    split; [exact Stable|]. split; [reflexivity|]. split; [reflexivity|exact Loaded].
  - destruct (constant_value e) eqn:Value; try discriminate. intros _ Frame.
    destruct (constant_value_sound ge le te m e v Value) as [Eval _].
    eexists _, m. split; [eapply ClightLocal.step_set; exact Eval|].
    split; [reflexivity|]. split; [intros x H; exact H|]. split; [intros d x H; exact H|].
    split; [exact Frame|]. split; [apply Mem.unchanged_on_refl|].
    split.
    + cbn [initializer_keeps_temp]. intros id Apart. apply negb_true_iff, Pos.eqb_neq in Apart. now rewrite PTree.gso.
    + split; [|intros; assumption].
      intro id. cbn [initializer_temp]. destruct (Pos.eqb_spec id i) as [-> | Apart].
      * now rewrite PTree.gss.
      * now rewrite PTree.gso.
Qed.

(* Stop at the first non-initialization statement, leaving its control
   and continuation available to the following proof. *)
Fixpoint initialization_tail (ge : genv) types s : statement :=
  match s with
  | Ssequence head tail => if checked_initializer ge types head then initialization_tail ge types tail else s
  | _ => s
  end.

Fixpoint initialization_keeps_temp (ge : genv) types s id : bool :=
  match s with
  | Ssequence head tail =>
      if checked_initializer ge types head then
        initializer_keeps_temp id head && initialization_keeps_temp ge types tail id
      else true
  | _ => true
  end.

Fixpoint initialization_load (ge : genv) types s cell previous : option val :=
  match s with
  | Ssequence head tail => if checked_initializer ge types head then
      initialization_load ge types tail cell (initializer_load ge head cell previous)
    else previous
  | _ => previous
  end.

Fixpoint initialization_temp (ge : genv) types s id previous : option val :=
  match s with
  | Ssequence head tail => if checked_initializer ge types head then
      initialization_temp ge types tail id (initializer_temp id head previous)
    else previous
  | _ => previous
  end.

Definition ordinary_steps ge := clos_refl_trans_1n state (ClightLocal.ordinary_step ge).

Theorem checked_initialization_prefix ge types fn le te before m k s :
  stack_frame ge types le before m ->
  exists te' after,
    ordinary_steps ge (State fn s k le te m) (State fn (initialization_tail ge types s) k le te' after) /\
    Mem.mem_access after = Mem.mem_access m /\
    ScalarImage.scalar_frame m after /\ ProductionConfigImage.image_frame m after /\
    stack_frame ge types le before after /\
    Mem.unchanged_on (outside_stack_bytes ge types le) m after /\
    (forall id, initialization_keeps_temp ge types s id = true -> PTree.get id te' = PTree.get id te) /\
    (forall id, PTree.get id te' = initialization_temp ge types s id (PTree.get id te)) /\
    (stack_blocks_disjoint le -> forall cell previous, scalar_load le m cell previous ->
      scalar_load le after cell (initialization_load ge types s cell previous)).
Proof.
  revert te m. induction s; intros te m Frame;
    try solve [exists te, m; split; [apply rt1n_refl|]; split; [reflexivity|]; split; [intros x H; exact H|]; split; [intros d x H; exact H|]; split; [exact Frame | split; [apply Mem.unchanged_on_refl | repeat split; auto]]].
  cbn [initialization_tail initialization_keeps_temp initialization_temp initialization_load].
  destruct (checked_initializer ge types s1) eqn:Head;
    [|exists te, m; split; [apply rt1n_refl|]; split; [reflexivity|]; split; [intros x H; exact H|]; split; [intros d x H; exact H|]; split; [exact Frame | split; [apply Mem.unchanged_on_refl | repeat split; auto]]].
  destruct (checked_initializer_sound ge types fn le te before m (Kseq s2 k) s1 Head Frame)
    as (middle_te & middle_m & HeadStep & MiddleAccess & HeadImage & HeadClosed & MiddleFrame & MiddleKeep & TempMiddle & ValueMiddle & LoadMiddle).
  destruct (IHs2 middle_te middle_m MiddleFrame) as (te' & after & Steps & EndAccess & TailImage & TailClosed & EndFrame & EndKeep & TempEnd & ValueEnd & LoadEnd).
  exists te', after. split.
  - eapply rt1n_trans; [ apply ClightLocal.step_seq | ].
    eapply rt1n_trans; [ exact HeadStep | ].
    eapply rt1n_trans; [ apply ClightLocal.step_skip_seq | exact Steps ].
  - split; [exact (eq_trans EndAccess MiddleAccess)|]. split; [intros x H; now apply TailImage, HeadImage|].
    split; [eapply ProductionConfigImage.image_join; eassumption|].
    split; [exact EndFrame|]. split; [eapply Mem.unchanged_on_trans; eassumption|].
    split.
    + intros id Kept. apply andb_true_iff in Kept as [HeadKeeps TailKeeps].
      now rewrite (TempEnd _ TailKeeps), (TempMiddle _ HeadKeeps).
    + split.
      * intro id. now rewrite ValueEnd, ValueMiddle.
      * intros Distinct cell previous Before. apply LoadEnd, LoadMiddle; assumption.
Qed.

Local Lemma allocated_layout ge le m vars le' m' :
  alloc_variables ge le m vars le' m' ->
  forall types,
    (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id types) ->
    forall id,
      option_map (@snd block type) (PTree.get id le') =
      PTree.get id (fold_left (fun ts '(name, ty) => PTree.set name ty ts) vars types).
Proof.
  induction 1 as [le mem | le mem name ty vars allocated b final le' Alloc Rest IH].
  - cbn. auto.
  - intros types Layout id. cbn. apply IH. intro peer. rewrite !PTree.gsspec.
    destruct (peq peer name); [reflexivity | apply Layout].
Qed.

Theorem function_entry_has_stack_layout ge fn args m le te after :
  function_entry2 ge fn args m le te after ->
  forall id, option_map (@snd block type) (PTree.get id le) =
    PTree.get id (stack_layout (fn_vars fn)).
Proof.
  inversion 1 as [Variables Parameters Disjoint Allocated Bound].
  apply (allocated_layout _ _ _ _ _ _ Allocated (PTree.empty type)).
  intro local. now rewrite !PTree.gempty.
Qed.

Local Lemma free_distinct_bindings (ge : genv) (bindings : list (ident * (block * type))) m :
  NoDup (map (fun '(_, (b, _)) => b) bindings) ->
  (forall id b ty, In (id, (b, ty)) bindings -> Mem.range_perm m b 0 (@Ctypes.sizeof ge ty) Cur Freeable) ->
  exists after, Mem.free_list m (map (@Clight.block_of_binding ge) bindings) = Some after.
Proof.
  revert m. induction bindings as [|[id [b ty]] bindings IH]; intros m Distinct Own.
  - now exists m.
  - inversion Distinct as [|? ? Outside Rest]; subst.
    destruct (Mem.range_perm_free _ _ _ _ (Own id b ty (or_introl eq_refl))) as (released & Freed).
    destruct (IH released Rest) as (after & FreedRest).
    { intros other peer peer_ty Listed i Within.
      eapply Mem.perm_free_1; [exact Freed | left | exact (Own other peer peer_ty (or_intror Listed) i Within)].
      intro Same. subst peer. apply Outside. apply in_map_iff. now exists (other, (b, peer_ty)). }
    exists after. cbn [Clight.block_of_binding Mem.free_list map]. now rewrite Freed.
Qed.

Theorem free_stack_frame ge types le before m :
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id types) ->
  stack_blocks_disjoint le -> stack_frame ge types le before m ->
  exists after, Mem.free_list m (Clight.blocks_of_env ge le) = Some after.
Proof.
  intros Layout Distinct Frame. unfold Clight.blocks_of_env. apply free_distinct_bindings.
  - apply NoDup_map_NoDup_ForallPairs.
    + intros [id [b ty]] [other [peer peer_ty]] InFirst InSecond Same. cbn in Same. subst peer.
      apply PTree.elements_complete in InFirst, InSecond.
      destruct (Pos.eq_dec id other) as [-> | Apart].
      * rewrite InFirst in InSecond. now injection InSecond as ->.
      * exfalso. exact (Distinct id other b b ty peer_ty InFirst InSecond Apart eq_refl).
    + apply (NoDup_map_inv fst).
      assert (Convert : forall keys : list positive, list_norepet keys -> NoDup keys).
      { induction 1; constructor; assumption. }
      apply Convert, PTree.elements_keys_norepet.
  - intros id b ty Listed. apply PTree.elements_complete in Listed.
    specialize (Layout id). rewrite Listed in Layout. symmetry in Layout.
    destruct (Frame _ _ Layout) as (slot & Lookup & _ & Own).
    rewrite Listed in Lookup. now injection Lookup as <-.
Qed.
