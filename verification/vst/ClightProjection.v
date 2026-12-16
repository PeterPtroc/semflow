From Coq Require Import List ZArith Lia Relation_Operators.
From compcert Require Import Coqlib Ctypes AST Maps Integers Values Memory Globalenvs Clight Cop.
From compcert Require Events Memdata.
From SemFlow Require ClightLocal ProcessCore ProcessSequential.

Local Open Scope Z_scope.

(* Each source block has a distinct image within this process. Two
   processes can still map the same shared object to one common block. *)
Definition blockwise (j : meminj) :=
  (forall b target delta, j b = Some (target, delta) -> delta = 0) /\
  (forall b b' target, j b = Some (target, 0) -> j b' = Some (target, 0) -> b = b').

Definition globals_fixed (ge : genv) (j : meminj) :=
  (forall id b, Genv.find_symbol ge id = Some b -> j b = Some (b, 0)) /\
  (forall b fd, Genv.find_funct_ptr ge b = Some fd -> j b = Some (b, 0)).

Definition tree_projects {A B} (R : A -> B -> Prop) (xs : PTree.t A) (ys : PTree.t B) :=
  forall id, match xs ! id, ys ! id with
    | Some x, Some y => R x y
    | None, None => True
    | _, _ => False
  end.

Local Definition binding_projects (j : meminj) (x y : block * type) :=
  snd x = snd y /\ j (fst x) = Some (fst y, 0).

Definition env_projects j := tree_projects (binding_projects j).
Definition temps_project j := tree_projects (Val.inject j).

Local Lemma tree_projects_lookup {A B} (R : A -> B -> Prop) xs ys id x :
  tree_projects R xs ys -> xs ! id = Some x -> exists y, ys ! id = Some y /\ R x y.
Proof.
  intros At Bound. specialize (At id). rewrite Bound in At.
  destruct (ys ! id); [eauto | contradiction].
Qed.

Local Lemma tree_projects_set {A B} (R : A -> B -> Prop) xs ys id x y :
  tree_projects R xs ys -> R x y -> tree_projects R (PTree.set id x xs) (PTree.set id y ys).
Proof. intros Proj Rel item. rewrite !PTree.gsspec. destruct (peq item id); [exact Rel | exact (Proj item)]. Qed.

Local Lemma tree_projects_empty {A B} (R : A -> B -> Prop) :
  tree_projects R (PTree.empty A) (PTree.empty B).
Proof. intros id. now rewrite !PTree.gempty. Qed.

Local Lemma tree_projects_impl {A B} (R S : A -> B -> Prop) xs ys :
  (forall x y, R x y -> S x y) -> tree_projects R xs ys -> tree_projects S xs ys.
Proof. intros Sub Proj id. specialize (Proj id). destruct (xs ! id), (ys ! id); auto. Qed.

Local Lemma pointer_projects j b b' ofs :
  j b = Some (b', 0) -> Val.inject j (Vptr b ofs) (Vptr b' ofs).
Proof. intro Map. eapply Val.inject_ptr; [exact Map | symmetry; apply Ptrofs.add_zero]. Qed.

Local Lemma projected_pointer j b ofs v :
  blockwise j -> Val.inject j (Vptr b ofs) v -> exists b', v = Vptr b' ofs /\ j b = Some (b', 0).
Proof.
  intros [Zero _] Injected. inversion Injected; subst.
  match goal with At : j _ = Some (_, ?d) |- _ => assert (d = 0) by (eapply Zero; exact At); subst d end.
  rewrite Ptrofs.add_zero. eauto.
Qed.

Local Lemma dereference_projects j ty m common b b' ofs bf v :
  Mem.inject j m common -> j b = Some (b', 0) -> deref_loc ty m b ofs bf v ->
  exists v', deref_loc ty common b' ofs bf v' /\ Val.inject j v v'.
Proof.
  intros Inj At Read. pose proof (pointer_projects j b b' ofs At) as Addr.
  destruct Read as [chunk v ByValue Load | Reference | Copy | sz sg pos width v Load].
  - destruct (Mem.loadv_inject _ _ _ _ _ _ _ Inj Load Addr) as (word & Reads & Rel).
    exists word. split; [econstructor; eassumption | exact Rel].
  - exists (Vptr b' ofs). split; [now apply deref_loc_reference | exact Addr].
  - exists (Vptr b' ofs). split; [now apply deref_loc_copy | exact Addr].
  - inversion Load; subst.
    match goal with Scalar : Mem.loadv _ _ _ = Some (Vint _) |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Inj Scalar Addr) as (word & Reads & Rel)
    end.
    inversion Rel; subst. eexists. split; [eapply deref_loc_bitfield; econstructor; (eassumption || reflexivity) | constructor].
Qed.

Section Evaluation.
Context (ge : genv) (j : meminj) (e e' : env) (te te' : temp_env) (m common : mem).
Context (Blocks : blockwise j) (Globals : globals_fixed ge j).
Context (Env : env_projects j e e') (Temps : temps_project j te te') (Memories : Mem.inject j m common).

Local Lemma evaluation_projects :
  (forall a v, eval_expr ge e te m a v ->
    exists v', eval_expr ge e' te' common a v' /\ Val.inject j v v') /\
  (forall a b ofs bf, eval_lvalue ge e te m a b ofs bf ->
    exists b', eval_lvalue ge e' te' common a b' ofs bf /\ j b = Some (b', 0)).
Proof.
  apply eval_expr_lvalue_ind.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros id ty v At. destruct (tree_projects_lookup _ _ _ _ _ Temps At) as (v' & At' & Rel).
    exists v'. split; [now constructor | exact Rel].
  - intros a ty b ofs _ (b' & Eval & At). exists (Vptr b' ofs).
    split; [now constructor | now apply pointer_projects].
  - intros op a ty v result _ (v' & Eval & Rel) Expr.
    destruct (sem_unary_operation_inject _ _ _ _ _ _ _ _ Expr Rel Memories) as (r & EvalOp & RelOp).
    exists r. split; [econstructor; eassumption | exact RelOp].
  - intros op a1 a2 ty v1 v2 result _ (v1' & Eval1 & Rel1) _ (v2' & Eval2 & Rel2) Expr.
    destruct (sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ Expr Rel1 Rel2 Memories)
      as (r & EvalOp & RelOp).
    exists r. split; [econstructor; eassumption | exact RelOp].
  - intros a ty v result _ (v' & Eval & Rel) Expr.
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ Expr Rel Memories) as (r & EvalCast & RelCast).
    exists r. split; [econstructor; eassumption | exact RelCast].
  - intros. eexists. split; [constructor | unfold Vptrofs; destruct Archi.ptr64; constructor].
  - intros. eexists. split; [constructor | unfold Vptrofs; destruct Archi.ptr64; constructor].
  - intros a b ofs bf v _ (b' & Eval & At) Load.
    destruct (dereference_projects _ _ _ _ _ _ _ _ _ Memories At Load) as (v' & Load' & Rel).
    exists v'. split; [eapply eval_Elvalue; eassumption | exact Rel].
  - intros id b ty At. destruct (tree_projects_lookup _ _ _ _ _ Env At) as ([b' ty'] & At' & Eq & Map).
    cbn in Eq, Map. subst ty'. exists b'. split; [now constructor | exact Map].
  - intros id b ty Absent Global. exists b. split.
    + apply eval_Evar_global; [|exact Global]. specialize (Env id). rewrite Absent in Env.
      destruct (e' ! id); [contradiction | reflexivity].
    + eapply (proj1 Globals); eassumption.
  - intros a ty b ofs _ (v' & Eval & Rel).
    destruct (projected_pointer _ _ _ _ Blocks Rel) as (b' & -> & At).
    exists b'. split; [now constructor | exact At].
  - intros a id ty b ofs tag co attr delta bf _ (v' & Eval & Rel) Struct Layout Offset.
    destruct (projected_pointer _ _ _ _ Blocks Rel) as (b' & -> & At).
    exists b'. split; [eapply eval_Efield_struct; eassumption | exact At].
  - intros a id ty b ofs tag co attr delta bf _ (v' & Eval & Rel) Struct Layout Offset.
    destruct (projected_pointer _ _ _ _ Blocks Rel) as (b' & -> & At).
    exists b'. split; [eapply eval_Efield_union; eassumption | exact At].
Qed.

Local Lemma arguments_project es tys vs :
  eval_exprlist ge e te m es tys vs ->
  exists vs', eval_exprlist ge e' te' common es tys vs' /\ Val.inject_list j vs vs'.
Proof.
  induction 1 as [| a es ty tys v1 v vs Eval Cast Args (vs' & Args' & RelArgs)].
  - exists nil. split; constructor.
  - destruct (proj1 evaluation_projects _ _ Eval) as (v1' & Eval' & Rel).
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ Cast Rel Memories) as (v' & Cast' & RelCast).
    exists (v' :: vs'). split; [econstructor; eassumption | now constructor].
Qed.
End Evaluation.

Definition block_in_ranges (ranges : list (block * Z * Z)) (b : block) : Prop :=
  exists lo hi, In (b, lo, hi) ranges.

(* Only the assignment's lvalue and the current frame's freed blocks can
   change existing memory. Other blocks may retain writable permissions
   in the copied process memory, even when the program only reads them. *)
Definition edited_block ge s b : Prop :=
  match s with
  | State _ (Sassign lhs _) _ e te m => exists ofs bf, eval_lvalue ge e te m lhs b ofs bf
  | State _ (Sreturn _) _ e _ _ => block_in_ranges (blocks_of_env ge e) b
  | State _ Sskip k e _ _ => is_call_cont k /\ block_in_ranges (blocks_of_env ge e) b
  | _ => False
  end.

Definition writes_from (j : meminj) (m : mem) (edit : block -> Prop) (b : block) (ofs : Z) :=
  exists src, j src = Some (b, 0) /\ edit src /\ Mem.perm m src ofs Cur Writable.

Definition ordinary_write_footprint ge j s :=
  writes_from j (ProcessCore.state_mem s) (edited_block ge s).

Local Lemma enlarge_footprint j m P Q common after :
  Mem.unchanged_on (fun a z => ~ writes_from j m P a z) common after ->
  (forall b, P b -> Q b) ->
  Mem.unchanged_on (fun a z => ~ writes_from j m Q a z) common after.
Proof.
  intros Frame Include. eapply Mem.unchanged_on_implies; [exact Frame |].
  intros a z Protected _ (src & At & Edited & Write).
  apply Protected. exists src. split; [exact At | now split; [apply Include |]].
Qed.

Local Lemma scalar_projection_frame j m common b dst ofs ch v v' m' common' :
  j b = Some (dst, 0) -> Mem.storev ch m (Vptr b ofs) v = Some m' ->
  Mem.storev ch common (Vptr dst ofs) v' = Some common' ->
  Mem.unchanged_on (fun a z => ~ writes_from j m (fun src => src = b) a z) common common'.
Proof.
  cbn [Mem.storev]. intros At Store Store'.
  eapply Mem.store_unchanged_on; [exact Store' |]. intros z Range Protected.
  apply Protected. exists b. split; [exact At |]. split; [reflexivity |].
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ Store) as (Write & _). now apply Write.
Qed.

Local Lemma assignment_projects ge j ty m common b b' ofs bf v v' m' :
  blockwise j -> Mem.inject j m common -> j b = Some (b', 0) -> Val.inject j v v' ->
  assign_loc ge ty m b ofs bf v m' ->
  exists common', assign_loc ge ty common b' ofs bf v' common' /\ Mem.inject j m' common' /\
    Mem.unchanged_on (fun a z => ~ writes_from j m (fun src => src = b) a z) common common'.
Proof.
  intros Blocks Inj At Rel Write. pose proof (pointer_projects j b b' ofs At) as Addr.
  destruct Write as [v ch m' Mode Store | src src_ofs data m' Mode AlignSrc AlignDst Disjoint Load Store
    | sz sg pos width v m' result Field].
  - destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ Inj Store Addr Rel) as (common' & Store' & Inj').
    exists common'. split; [eapply assign_loc_value; eassumption |].
    split; [exact Inj' | eapply scalar_projection_frame; eassumption].
  - destruct (projected_pointer _ _ _ _ Blocks Rel) as (src' & -> & AtSrc).
    destruct (Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ Inj Load AtSrc) as (data' & Load' & Data).
    destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Inj Store At Data) as (common' & Store' & Inj').
    rewrite Z.add_0_r in Load', Store'. exists common'. split.
    + eapply assign_loc_copy; try eassumption.
      destruct Disjoint as [Other | Disjoint]; [left | now right].
      intro Same. subst src'. apply Other. eapply (proj2 Blocks); eassumption.
    + split; [exact Inj' |].
      eapply Mem.storebytes_unchanged_on; [exact Store' |]. intros z Range Protected.
      apply Protected. exists b. split; [exact At |]. split; [reflexivity |].
      eapply Mem.storebytes_range_perm; [exact Store |].
      now rewrite (list_forall2_length Data).
  - inversion Field; subst. inversion Rel; subst.
    match goal with Scalar : Mem.loadv _ _ _ = Some (Vint _) |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Inj Scalar Addr) as (word & Read' & Word)
    end.
    inversion Word; subst.
    match goal with Scalar : Mem.storev _ _ _ _ = Some _ |- _ =>
      destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ Inj Scalar Addr (Val.inject_int _ _))
        as (common' & Store' & Inj')
    end.
    exists common'. split; [eapply assign_loc_bitfield; econstructor; (eassumption || reflexivity) |].
    split; [exact Inj' | eapply scalar_projection_frame; eassumption].
Qed.

Local Lemma env_projects_incr j j' e e' :
  inject_incr j j' -> env_projects j e e' -> env_projects j' e e'.
Proof.
  intros Incr. apply tree_projects_impl. intros x y [Ty At]. split; [exact Ty | now apply Incr].
Qed.

Local Lemma temps_project_incr j j' te te' :
  inject_incr j j' -> temps_project j te te' -> temps_project j' te te'.
Proof. intros Incr. apply tree_projects_impl. intros v v' Rel. eapply val_inject_incr; eassumption. Qed.

Local Lemma arguments_project_incr j j' vs vs' :
  inject_incr j j' -> Val.inject_list j vs vs' -> Val.inject_list j' vs vs'.
Proof. intros Incr Rel. induction Rel; constructor; eauto using val_inject_incr. Qed.

Local Lemma globals_fixed_incr ge j j' :
  inject_incr j j' -> globals_fixed ge j -> globals_fixed ge j'.
Proof. intros Incr [Symbols Functions]. split; intros; apply Incr; eauto. Qed.

Local Lemma fresh_blockwise j j' source target m common :
  blockwise j -> Mem.inject j m common -> ~ Mem.valid_block common target ->
  j' source = Some (target, 0) -> (forall b, b <> source -> j' b = j b) -> blockwise j'.
Proof.
  intros [Zero Unique] Inj Fresh Added Old. split.
  - intros b b' delta. destruct (peq b source) as [-> | Other]; [rewrite Added | rewrite Old by exact Other].
    + congruence.
    + apply Zero.
  - intros b b' dst At At'. destruct (peq b source) as [-> | Other], (peq b' source) as [-> | Other']; auto.
    + rewrite Added in At. injection At as <-.
      rewrite Old in At' by exact Other'. exfalso. apply Fresh. eapply Mem.mi_mappedblocks; eauto.
    + rewrite Added in At'. injection At' as <-.
      rewrite Old in At by exact Other. exfalso. apply Fresh. eapply Mem.mi_mappedblocks; eauto.
    + rewrite Old in At, At' by assumption. eapply Unique; eassumption.
Qed.

Local Lemma alloc_projects ge e m vars e' after :
  alloc_variables ge e m vars e' after ->
  forall j e_image common,
    blockwise j -> env_projects j e e_image -> Mem.inject j m common ->
    exists j' e'_image common',
      alloc_variables ge e_image common vars e'_image common' /\
      env_projects j' e' e'_image /\ Mem.inject j' after common' /\
      blockwise j' /\ inject_incr j j'.
Proof.
  induction 1 as [e m | e m id ty vars m1 b1 after e' Alloc Rest IH]; intros j e_image common Blocks Env Injected.
  - exists j, e_image, common. split; [apply alloc_variables_nil |].
    split; [exact Env |]. split; [exact Injected |]. split; [exact Blocks |].
    intros b dst delta At. exact At.
  - destruct (Mem.alloc_parallel_inject _ _ _ _ _ _ _ 0 (sizeof ge ty) Injected Alloc
      (Z.le_refl _) (Z.le_refl _)) as (j1 & common1 & b' & Alloc' & Inj1 & Incr & At & Old).
    assert (blockwise j1) as Blocks1.
    { eapply fresh_blockwise with (m := m) (common := common); try eassumption.
      eapply Mem.fresh_block_alloc; exact Alloc'. }
    assert (env_projects j1 (PTree.set id (b1, ty) e) (PTree.set id (b', ty) e_image)) as Env1.
    { apply tree_projects_set; [eapply env_projects_incr; eassumption | now split]. }
    destruct (IH _ _ _ Blocks1 Env1 Inj1) as (j' & e'_image & common' & Rest' & Env' & Inj' & Blocks' & Incr').
    exists j', e'_image, common'. split; [econstructor; eassumption |].
    split; [exact Env' |]. split; [exact Inj' |]. split; [exact Blocks' |].
    eapply inject_incr_trans; eassumption.
Qed.

Local Lemma undef_temps_project j temps :
  temps_project j (create_undef_temps temps) (create_undef_temps temps).
Proof.
  induction temps as [|[id ty] temps IH]; cbn.
  - apply tree_projects_empty.
  - apply tree_projects_set; [exact IH | constructor].
Qed.

Local Lemma bind_temps_project j ps vs vs' :
  Val.inject_list j vs vs' ->
  forall te te' bound,
    bind_parameter_temps ps vs te = Some bound -> temps_project j te te' ->
    exists bound', bind_parameter_temps ps vs' te' = Some bound' /\ temps_project j bound bound'.
Proof.
  intro Args. revert ps. induction Args as [|v v' vs vs' Rel Args IH]; intros [|[id ty] ps] te te' bound Bound Temps;
    cbn in Bound |- *; try discriminate.
  - injection Bound as <-. eauto.
  - eapply IH; [exact Bound | now apply tree_projects_set].
Qed.

Local Lemma entry_projects ge j f vs vs' m common e te after :
  function_entry2 ge f vs m e te after -> Val.inject_list j vs vs' ->
  blockwise j -> Mem.inject j m common ->
  exists j' e' te' common',
    function_entry2 ge f vs' common e' te' common' /\
    env_projects j' e e' /\ temps_project j' te te' /\
    Mem.inject j' after common' /\ blockwise j' /\ inject_incr j j'.
Proof.
  intros Entry Args Blocks Inj. destruct Entry as [Vars Params Disjoint Allocate Bind].
  destruct (alloc_projects _ _ _ _ _ _ Allocate _ _ _ Blocks (tree_projects_empty _) Inj)
    as (j' & e' & common' & Alloc & Env & Inj' & Blocks' & Incr).
  destruct (bind_temps_project _ _ _ _ Args _ _ _ Bind (undef_temps_project j (fn_temps f)))
    as (te' & Bound & Temps).
  exists j', e', te', common'. split; [constructor; assumption |].
  split; [exact Env |]. split; [eapply temps_project_incr; eassumption |].
  split; [exact Inj' |]. now split.
Qed.

Local Definition block_range_projects j (r r' : block * Z * Z) :=
  let '(b, lo, hi) := r in let '(b', lo', hi') := r' in
  j b = Some (b', 0) /\ lo = lo' /\ hi = hi'.

Local Lemma env_ranges_project ge j e e' :
  env_projects j e e' -> list_forall2 (block_range_projects j) (blocks_of_env ge e) (blocks_of_env ge e').
Proof.
  intro Env. unfold blocks_of_env.
  assert (list_forall2 (fun x y => fst x = fst y /\ binding_projects j (snd x) (snd y))
    (PTree.elements e) (PTree.elements e')) as Parts.
  { apply PTree.elements_canonical_order; [intros; eapply tree_projects_lookup; eassumption |].
    intros id y At'. specialize (Env id). rewrite At' in Env.
    destruct (e ! id); [eauto | contradiction]. }
  induction Parts as [|[id [b ty]] xs [id' [b' ty']] ys (_ & TypeEq & At) Parts IH]; cbn in *; constructor; auto.
  now subst ty'.
Qed.

Local Lemma frees_project j rs rs' :
  list_forall2 (block_range_projects j) rs rs' ->
  forall m common after, Mem.inject j m common -> Mem.free_list m rs = Some after ->
  exists common', Mem.free_list common rs' = Some common' /\ Mem.inject j after common' /\
    Mem.unchanged_on (fun a z => ~ writes_from j m (block_in_ranges rs) a z) common common'.
Proof.
  induction 1 as [|[[b lo] hi] rs [[b' lo'] hi'] rs' (At & <- & <-) Ranges IH];
    cbn in *; intros m common after Inj Free.
  - injection Free as <-. exists common. split; [reflexivity |]. split; [exact Inj | apply Mem.unchanged_on_refl].
  - destruct (Mem.free m b lo hi) as [next|] eqn:First; [|discriminate].
    destruct (Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ Inj First At) as (common1 & First' & Inj1).
    rewrite !Z.add_0_r in First'. rewrite First'.
    destruct (IH _ _ _ Inj1 Free) as (common' & Tail & Patched & Frame).
    exists common'. split; [exact Tail |]. split; [exact Patched |].
    eapply Mem.unchanged_on_trans with (m2 := common1).
    + eapply Mem.free_unchanged_on; [exact First' |]. intros z Range Protected.
      apply Protected. exists b. split; [exact At |]. split.
      { exists lo, hi. now left. }
      eapply Mem.perm_implies; [eapply Mem.free_range_perm; [exact First | exact Range] | constructor].
    + eapply Mem.unchanged_on_implies; [exact Frame |]. intros a z Protected _ (src & Image & Edited & Perm).
      apply Protected. exists src. split; [exact Image |]. split.
      { destruct Edited as (start & stop & Range). exists start, stop. now right. }
      eapply Mem.perm_free_3; eassumption.
Qed.

Inductive cont_projects j : cont -> cont -> Prop :=
| ProjectStop : cont_projects j Kstop Kstop
| ProjectSeq s k k' : cont_projects j k k' -> cont_projects j (Kseq s k) (Kseq s k')
| ProjectLoop1 s t k k' : cont_projects j k k' -> cont_projects j (Kloop1 s t k) (Kloop1 s t k')
| ProjectLoop2 s t k k' : cont_projects j k k' -> cont_projects j (Kloop2 s t k) (Kloop2 s t k')
| ProjectSwitch k k' : cont_projects j k k' -> cont_projects j (Kswitch k) (Kswitch k')
| ProjectCall id f e e' te te' k k' :
    env_projects j e e' -> temps_project j te te' -> cont_projects j k k' ->
    cont_projects j (Kcall id f e te k) (Kcall id f e' te' k').

#[local] Hint Constructors cont_projects : projection.

Local Lemma cont_projects_incr j j' k k' : inject_incr j j' -> cont_projects j k k' -> cont_projects j' k k'.
Proof. intros Incr Rel. induction Rel; constructor; eauto using env_projects_incr, temps_project_incr. Qed.

Local Lemma call_cont_projects j k k' : cont_projects j k k' -> cont_projects j (call_cont k) (call_cont k').
Proof. induction 1; cbn; eauto with projection. Qed.

Local Lemma is_call_cont_projects j k k' : cont_projects j k k' -> is_call_cont k -> is_call_cont k'.
Proof. now destruct 1. Qed.

Local Lemma lookup_function_projects ge j vf vf' fd :
  globals_fixed ge j -> blockwise j ->
  Genv.find_funct ge vf = Some fd -> Val.inject j vf vf' -> Genv.find_funct ge vf' = Some fd.
Proof.
  intros [_ Functions] Blocks Lookup Rel.
  destruct (@Genv.find_funct_inv _ _ _ _ _ Lookup) as (b & ->).
  rewrite Genv.find_funct_find_funct_ptr in Lookup.
  destruct (projected_pointer _ _ _ _ Blocks Rel) as (b' & -> & At).
  assert (b' = b) as -> by (pose proof (Functions _ _ Lookup); congruence).
  now rewrite Genv.find_funct_find_funct_ptr.
Qed.

Local Lemma call_operands_project ge j e e' te te' m common target actual tys vf fd args :
  blockwise j -> globals_fixed ge j -> env_projects j e e' -> temps_project j te te' -> Mem.inject j m common ->
  eval_expr ge e te m target vf -> Genv.find_funct ge vf = Some fd ->
  eval_exprlist ge e te m actual tys args ->
  exists vf' args', eval_expr ge e' te' common target vf' /\ Genv.find_funct ge vf' = Some fd /\
    eval_exprlist ge e' te' common actual tys args' /\ Val.inject_list j args args'.
Proof.
  intros Blocks Globals Env Temps Inj Target Callee Operands.
  destruct (proj1 (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals Env Temps Inj) _ _ Target)
    as (vf' & Evaluated & Function).
  destruct (arguments_project _ _ _ _ _ _ _ _ Blocks Globals Env Temps Inj _ _ _ Operands)
    as (args' & Passed & Args).
  exists vf', args'. split; [exact Evaluated |].
  split; [eapply lookup_function_projects; eassumption | now split].
Qed.

Local Definition label_projection j (src dst : option (statement * cont)) :=
  match src, dst with
  | Some (s, k), Some (s', k') => s = s' /\ cont_projects j k k'
  | None, None => True
  | _, _ => False
  end.

Local Lemma label_projection_or_else j src dst src_rest dst_rest :
  label_projection j src dst -> label_projection j src_rest dst_rest ->
  label_projection j (match src with Some sk => Some sk | None => src_rest end)
                     (match dst with Some sk => Some sk | None => dst_rest end).
Proof. destruct src as [[s k]|], dst as [[s' k']|]; cbn; tauto. Qed.

Scheme statement_mutual_ind := Induction for statement Sort Prop
  with labels_mutual_ind := Induction for labeled_statements Sort Prop.
Combined Scheme label_search_ind from statement_mutual_ind, labels_mutual_ind.

Local Lemma label_search_projects j lbl :
  (forall s k k', cont_projects j k k' -> label_projection j (find_label lbl s k) (find_label lbl s k')) /\
  (forall ls k k', cont_projects j k k' -> label_projection j (find_label_ls lbl ls k) (find_label_ls lbl ls k')).
Proof.
  apply label_search_ind; cbn; intros; try exact I;
    try solve [apply label_projection_or_else; eauto with projection].
  - eauto with projection.
  - destruct (ident_eq lbl l); [cbn; auto | eauto].
Qed.

Inductive state_projects j : state -> state -> Prop :=
| ProjectState f s k k' e e' te te' m common :
    cont_projects j k k' -> env_projects j e e' -> temps_project j te te' -> Mem.inject j m common ->
    state_projects j (State f s k e te m) (State f s k' e' te' common)
| ProjectCallstate fd args args' k k' m common :
    Val.inject_list j args args' -> cont_projects j k k' -> Mem.inject j m common ->
    state_projects j (Callstate fd args k m) (Callstate fd args' k' common)
| ProjectReturnstate v v' k k' m common :
    Val.inject j v v' -> cont_projects j k k' -> Mem.inject j m common ->
    state_projects j (Returnstate v k m) (Returnstate v' k' common).

#[local] Hint Constructors state_projects : projection.
#[local] Hint Resolve tree_projects_set call_cont_projects : projection.

Local Lemma allocated_variables_keep_old_bytes ge e m vars e' after P :
  alloc_variables ge e m vars e' after -> Mem.unchanged_on P m after.
Proof.
  induction 1; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | assumption].
Qed.

Local Lemma entry_keeps_old_bytes ge f vs m e te after P :
  function_entry2 ge f vs m e te after -> Mem.unchanged_on P m after.
Proof. destruct 1. eapply allocated_variables_keep_old_bytes; eassumption. Qed.

Local Lemma free_list_preserves_surviving_permissions blocks m after b z k p :
  Mem.free_list m blocks = Some after -> Mem.perm after b z Cur Readable ->
  (Mem.perm m b z k p <-> Mem.perm after b z k p).
Proof.
  revert m k p. induction blocks as [|[[bb lo] hi] blocks IH]; intros m k p Free Read; cbn in Free.
  - now injection Free as <-.
  - destruct (Mem.free m bb lo hi) as [next|] eqn:First; [|discriminate].
    pose proof (IH _ k p Free Read) as Survives.
    assert (Mem.perm next b z Cur Readable) as ReadBefore by (apply (IH _ Cur Readable Free Read); exact Read).
    assert (b <> bb \/ z < lo \/ hi <= z) as Outside.
    { destruct (peq b bb) as [->|Other]; [right | now left].
      destruct (zlt z lo), (zlt z hi); try lia.
      exact (False_rect _ (Mem.perm_free_2 _ _ _ _ _ First z Cur Readable ltac:(lia) ReadBefore)). }
    rewrite <- Survives. split; [eapply Mem.perm_free_1 | eapply Mem.perm_free_3]; eassumption.
Qed.

(* Stores keep permissions. A return may free stack blocks, but every
   readable location of the post-state survived those frees. *)
Theorem ordinary_retains_readable_permissions ge s t :
  ClightLocal.ordinary_step ge s t ->
  forall b z k p, Mem.valid_block (ProcessCore.state_mem s) b ->
    Mem.perm (ProcessCore.state_mem t) b z Cur Readable ->
    (Mem.perm (ProcessCore.state_mem s) b z k p <-> Mem.perm (ProcessCore.state_mem t) b z k p).
Proof.
  intros Step. destruct Step; intros target z kind permission Valid Read; cbn [ProcessCore.state_mem] in *;
    try reflexivity; try solve [eapply free_list_preserves_surviving_permissions; eassumption].
  - match goal with Assign : assign_loc _ _ _ _ _ _ _ _ |- _ => destruct Assign end.
    + match goal with Store : Mem.storev _ _ (Vptr _ _) _ = _ |- _ =>
        cbn [Mem.storev] in Store; unfold Mem.perm; now rewrite (Mem.store_access _ _ _ _ _ _ Store) end.
    + match goal with Store : Mem.storebytes _ _ _ _ = _ |- _ =>
        unfold Mem.perm; now rewrite (Mem.storebytes_access _ _ _ _ _ Store) end.
    + match goal with Store : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Store; subst end.
      match goal with Store : Mem.storev _ _ (Vptr _ _) _ = _ |- _ =>
        cbn [Mem.storev] in Store; unfold Mem.perm; now rewrite (Mem.store_access _ _ _ _ _ _ Store) end.
  - eapply Mem.unchanged_on_perm with (P := fun _ _ => True);
      [eapply entry_keeps_old_bytes; eassumption | exact I | exact Valid].
Qed.

Lemma state_projects_dry_memory j s t :
  state_projects j s t -> Mem.inject j (ProcessCore.state_mem s) (ProcessCore.state_mem t).
Proof. now destruct 1. Qed.

Lemma replace_projected_memories j s t m common :
  state_projects j s t -> Mem.inject j m common ->
  state_projects j (ProcessCore.with_mem s m) (ProcessCore.with_mem t common).
Proof. destruct 1; intro Inj; cbn [ProcessCore.with_mem]; eauto with projection. Qed.

Local Lemma ordinary_projection_same ge j s image s' :
  globals_fixed ge j -> blockwise j ->
  (exists image', ClightLocal.ordinary_step ge image image' /\ state_projects j s' image' /\
    Mem.unchanged_on (fun a z => ~ ordinary_write_footprint ge j s a z)
      (ProcessCore.state_mem image) (ProcessCore.state_mem image')) ->
  exists j' image', inject_incr j j' /\ globals_fixed ge j' /\ blockwise j' /\
    ClightLocal.ordinary_step ge image image' /\ state_projects j' s' image' /\
    Mem.unchanged_on (fun a z => ~ ordinary_write_footprint ge j s a z)
      (ProcessCore.state_mem image) (ProcessCore.state_mem image').
Proof.
  intros Globals Blocks (image' & Step & Proj & Frame). exists j, image'.
  split; [intros b b' delta At; exact At |]. split; [exact Globals |].
  split; [exact Blocks |]. split; [exact Step | now split].
Qed.

Local Ltac frame_bytes := cbn [ProcessCore.state_mem]; first [assumption | apply Mem.unchanged_on_refl].

(* The same Clight rule runs on the projected state. Only stack allocation
   extends the injection, via CompCert's parallel allocation theorem. *)
Theorem ordinary_step_projects_frame ge j s s' image :
  globals_fixed ge j -> blockwise j -> state_projects j s image ->
  ClightLocal.ordinary_step ge s s' ->
  exists j' image', inject_incr j j' /\ globals_fixed ge j' /\ blockwise j' /\
    ClightLocal.ordinary_step ge image image' /\ state_projects j' s' image' /\
    Mem.unchanged_on (fun a z => ~ ordinary_write_footprint ge j s a z)
      (ProcessCore.state_mem image) (ProcessCore.state_mem image').
Proof.
  intros Globals Blocks Proj Step.
  destruct Step; inversion Proj; subst; clear Proj;
    try match goal with
        | K : cont_projects _ (Kseq _ _) _ |- _ => inversion K; subst; clear K
        | K : cont_projects _ (Kloop1 _ _ _) _ |- _ => inversion K; subst; clear K
        | K : cont_projects _ (Kloop2 _ _ _) _ |- _ => inversion K; subst; clear K
        | K : cont_projects _ (Kswitch _) _ |- _ => inversion K; subst; clear K
        end;
    try solve [eapply ordinary_projection_same; [exact Globals | exact Blocks |];
      eexists; split; [solve [econstructor; eassumption | constructor] | split; [eauto with projection | frame_bytes]]].
  - match goal with
    | Lvalue : eval_lvalue _ _ _ _ _ _ _ _, Expr : eval_expr _ _ _ _ _ _, Inj : Mem.inject _ _ _ |- _ =>
      pose proof (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals ltac:(eassumption) ltac:(eassumption) Inj)
        as (Eval & Lval);
      destruct (Lval _ _ _ _ Lvalue) as (at' & Lvalue' & At);
      destruct (Eval _ _ Expr) as (v2' & Expr' & Rel)
    end.
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ H1 Rel ltac:(eassumption)) as (v' & Cast & ValRel).
    destruct (assignment_projects _ _ _ _ _ _ _ _ _ _ _ _ Blocks ltac:(eassumption) At ValRel H2)
      as (common' & Assign & Proj' & Frame).
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_assign; eassumption | split; [eauto with projection |]].
    unfold ordinary_write_footprint; cbn [ProcessCore.state_mem edited_block].
    eapply enlarge_footprint; [exact Frame |]. intros src ->.
    exists ofs, bf. exact H.
  - match goal with Expr : eval_expr _ _ _ _ _ _, Inj : Mem.inject _ _ _ |- _ =>
      destruct (proj1 (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals ltac:(eassumption) ltac:(eassumption) Inj) _ _ Expr)
        as (v' & Eval & Rel)
    end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [now apply ClightLocal.step_set with (v := v') |].
    split; [|frame_bytes]. constructor; try assumption. now apply tree_projects_set.
  - destruct (call_operands_project _ _ _ _ _ _ _ _ _ _ _ _ _ _ Blocks Globals
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) H0 H2 H1)
      as (vf' & vs' & Eval & Lookup & Args & ArgsRel).
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_call; eassumption | split; [eauto with projection | frame_bytes]].
  - match goal with Expr : eval_expr _ _ _ _ _ _, Inj : Mem.inject _ _ _ |- _ =>
      destruct (proj1 (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals ltac:(eassumption) ltac:(eassumption) Inj) _ _ Expr)
        as (v' & Expr' & Rel)
    end.
    pose proof (bool_val_inject _ _ _ _ _ _ _ H0 Rel ltac:(eassumption)) as Guard.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_ifthenelse; eassumption | split; [eauto with projection | frame_bytes]].
  - match goal with Env : env_projects _ _ _, Free : Mem.free_list _ _ = _ |- _ =>
      destruct (frees_project _ _ _ (env_ranges_project ge _ _ _ Env) _ _ _ ltac:(eassumption) Free)
        as (common' & Free' & Inj' & Frame)
    end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_return_0; eassumption | split; [eauto with projection | exact Frame]].
  - match goal with Expr : eval_expr _ _ _ _ _ _, Cast : sem_cast _ _ _ _ = _, Inj : Mem.inject _ _ _,
      Env : env_projects _ _ _, Free : Mem.free_list _ _ = _ |- _ =>
      destruct (proj1 (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals Env ltac:(eassumption) Inj) _ _ Expr)
        as (v2' & Expr' & Rel);
      destruct (sem_cast_inject _ _ _ _ _ _ _ _ Cast Rel Inj) as (value_image & Cast' & ValRel);
      destruct (frees_project _ _ _ (env_ranges_project ge _ _ _ Env) _ _ _ Inj Free)
        as (common' & Free' & Inj' & Frame)
    end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_return_1; eassumption | split; [eauto with projection | exact Frame]].
  - match goal with Env : env_projects _ _ _, Free : Mem.free_list _ _ = _,
      K : cont_projects _ _ _, Call : is_call_cont _ |- _ =>
      destruct (frees_project _ _ _ (env_ranges_project ge _ _ _ Env) _ _ _ ltac:(eassumption) Free)
        as (common' & Free' & Inj' & Frame);
      pose proof (is_call_cont_projects _ _ _ K Call) as Call'
    end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_skip_call; eassumption | split; [eauto with projection |]].
    unfold ordinary_write_footprint; cbn [ProcessCore.state_mem edited_block].
    eapply enlarge_footprint; [exact Frame | now split].
  - match goal with Expr : eval_expr _ _ _ _ _ _, Inj : Mem.inject _ _ _ |- _ =>
      destruct (proj1 (evaluation_projects _ _ _ _ _ _ _ _ Blocks Globals ltac:(eassumption) ltac:(eassumption) Inj) _ _ Expr)
        as (v' & Expr' & Rel)
    end.
    assert (sem_switch_arg v' (typeof a) = Some n) as Arg.
    { unfold sem_switch_arg in H0 |- *. destruct (classify_switch (typeof a)); inversion Rel; subst; try discriminate; exact H0. }
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_switch; eassumption | split; [eauto with projection | frame_bytes]].
  - match goal with K : cont_projects _ ?k ?k', Find : find_label ?lbl ?body (call_cont ?k) = _ |- _ =>
      pose proof (proj1 (label_search_projects j lbl) body _ _ (call_cont_projects _ _ _ K)) as Found;
      rewrite Find in Found;
      destruct (find_label lbl body (call_cont k')) as [[body' kk']|] eqn:Find';
      [destruct Found as [<- K'] | contradiction]
    end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [eapply ClightLocal.step_goto; eassumption | split; [eauto with projection | frame_bytes]].
  - destruct (entry_projects _ _ _ _ _ _ _ _ _ _ H ltac:(eassumption) Blocks ltac:(eassumption))
      as (j' & e' & te' & common' & Entry & Env & Temps & Inj & Blocks' & Incr).
    exists j'. eexists. split; [exact Incr |].
    split; [eapply globals_fixed_incr; eassumption |]. split; [exact Blocks' |].
    split; [eapply ClightLocal.step_internal_function; exact Entry |].
    split; [eauto using cont_projects_incr with projection |].
    cbn [ProcessCore.state_mem]. eapply entry_keeps_old_bytes; exact Entry.
  - match goal with K : cont_projects _ (Kcall _ _ _ _ _) _ |- _ => inversion K; subst end.
    eapply ordinary_projection_same; [exact Globals | exact Blocks |].
    eexists. split; [apply ClightLocal.step_returnstate |].
    split; [|frame_bytes]. constructor; try assumption.
    destruct optid; cbn; [apply tree_projects_set; assumption | assumption].
Qed.

Theorem ordinary_step_projects ge j s s' image :
  globals_fixed ge j -> blockwise j -> state_projects j s image ->
  ClightLocal.ordinary_step ge s s' ->
  exists j' image', inject_incr j j' /\ globals_fixed ge j' /\ blockwise j' /\
    ClightLocal.ordinary_step ge image image' /\ state_projects j' s' image'.
Proof.
  intros Globals Blocks Proj Step.
  destruct (ordinary_step_projects_frame _ _ _ _ _ Globals Blocks Proj Step)
    as (k & image' & Incr & Fixed & Blockwise & Lifted & Projected & _).
  exists k, image'. now split.
Qed.

Theorem ordinary_path_projects ge j s s' image :
  Relation_Operators.clos_refl_trans_1n state (ClightLocal.ordinary_step ge) s s' ->
  globals_fixed ge j -> blockwise j -> state_projects j s image ->
  exists j' image', inject_incr j j' /\ globals_fixed ge j' /\ blockwise j' /\
    Relation_Operators.clos_refl_trans_1n state (ClightLocal.ordinary_step ge) image image' /\
    state_projects j' s' image'.
Proof.
  intro Path. revert j image.
  induction Path as [s |s mid s' Step Tail IH]; intros j image Globals Blocks Proj.
  - exists j, image. split; [intros b b' delta At; exact At |].
    split; [exact Globals |]. split; [exact Blocks |]. split; [apply Relation_Operators.rt1n_refl | exact Proj].
  - destruct (ordinary_step_projects _ _ _ _ _ Globals Blocks Proj Step)
      as (k & image_mid & Incr & GlobalsMid & BlocksMid & Step' & ProjMid).
    destruct (IH _ _ GlobalsMid BlocksMid ProjMid) as (j' & image' & Incr' & Globals' & Blocks' & Tail' & Proj').
    exists j', image'. split; [eapply inject_incr_trans; eassumption |].
    split; [exact Globals' |]. split; [exact Blocks' |].
    split; [eapply Relation_Operators.rt1n_trans; eassumption | exact Proj'].
Qed.

(* The selected process uses the imported bytes for the same ordinary
   step. The per-step projection leaves peer preservation to the shared
   and private store invariants. *)
Theorem ordinary_view_step_projects ge j s region t region' synced image :
  ProcessSequential.ordinary_view_step ge (s, region) Events.E0 (t, region') ->
  ProcessCore.import_shared region (ProcessCore.state_mem s) = Some synced ->
  globals_fixed ge j -> blockwise j -> state_projects j (ProcessCore.with_mem s synced) image ->
  exists j' image', inject_incr j j' /\ globals_fixed ge j' /\ blockwise j' /\
    ClightLocal.ordinary_step ge image image' /\ state_projects j' t image'.
Proof.
  intros View Imported Globals Blocks Proj.
  inversion View as [before after old new current Import Step Export]; subst.
  assert (current = synced) as -> by congruence.
  eapply ordinary_step_projects; eassumption.
Qed.

(* The extension for variadic externals uses the same evaluation and
   conversion lemmas as an ordinary call. Argument types are determined by
   the generated Clight expressions, so relocation cannot change them. *)
Theorem variadic_call_projects ge pid p w j f dst target actual k e te m image fixed rty cc ptr ef args :
  globals_fixed ge j -> blockwise j ->
  state_projects j (State f (Scall dst target actual) k e te m) image ->
  classify_fun (typeof target) = fun_case_f fixed rty cc ->
  cc_vararg cc = Some (Z.of_nat (List.length fixed)) ->
  (List.length fixed < List.length actual)%nat ->
  eval_expr ge e te m target ptr -> Genv.find_funct ge ptr = Some (Ctypes.External ef fixed rty cc) ->
  eval_exprlist ge e te m actual
    (fixed ++ map (fun x => default_argument_conversion (typeof x)) (skipn (List.length fixed) actual)) args ->
  exists after,
    ProcessCore.reduce ProcessCore.clight_internal_step ge pid p w image ProcessCore.CStep
      (ProcessCore.Running after) w /\
    state_projects j (Callstate (Ctypes.External ef fixed rty cc) args (Kcall dst f e te k) m) after /\
    ProcessCore.state_mem after = ProcessCore.state_mem image.
Proof.
  intros Globals Blocks Proj Class Vararg More Expr Lookup Args.
  inversion Proj as [f' s k0 k' e0 e' te0 te' m0 common Cont Env Temps Memory | |]; subst.
  destruct (call_operands_project _ _ _ _ _ _ _ _ _ _ _ _ _ _ Blocks Globals Env Temps Memory Expr Lookup Args)
    as (ptr' & args' & Expr' & Lookup' & Args' & Rel).
  eexists (Callstate (Ctypes.External ef fixed rty cc) args' (Kcall dst f e' te' k') common). split.
  - eapply ProcessCore.ReduceVararg; eassumption.
  - split; [|reflexivity]. constructor; [exact Rel | now constructor | exact Memory].
Qed.
