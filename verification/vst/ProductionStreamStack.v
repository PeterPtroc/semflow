From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Cop Clight Coqlib Integers Maps Memory Values.
From SemFlow Require Import ProcessCore.
From SemFlow Require ClightLocal ClightProjection.
Local Open Scope Z_scope.

(* The loader only promises Nonempty at the opaque FILE pointer. It may
   point into a global. Preserve that permission independently of the
   readable slices used to verify parser loads. *)
Definition live b m := Mem.perm m b 0 Cur Nonempty.
Definition separate b (e : env) := forall id ty, PTree.get id e <> Some (b,ty).
Fixpoint frames b k : Prop := match k with
  | Kstop => True
  | Kcall _ _ e _ tail => separate b e /\ frames b tail
  | Kseq _ tail | Kloop1 _ _ tail | Kloop2 _ _ tail | Kswitch tail => frames b tail
  end.
Definition held b st := match st with
  | State _ _ k e _ m => live b m /\ separate b e /\ frames b k
  | Callstate _ _ k m | Returnstate _ k m => live b m /\ frames b k
  end.
Local Lemma unwind b k : frames b k -> frames b (call_cont k).
Proof. induction k; cbn; auto. Qed.
Local Definition found b (hit : option (statement * cont)) := match hit with
  | Some (_,k) => frames b k | None => True end.
Local Lemma search_other b x y : found b x -> found b y ->
  found b (match x with Some hit => Some hit | None => y end).
Proof. destruct x; auto. Qed.
Local Lemma search b lbl :
  (forall s k, frames b k -> found b (find_label lbl s k)) /\
  (forall ls k, frames b k -> found b (find_label_ls lbl ls k)).
Proof.
  apply ClightProjection.label_search_ind; cbn; intros; try exact I;
    try solve [apply search_other; auto]; try solve [auto].
  destruct (ident_eq lbl l); cbn; auto.
Qed.
Local Lemma enter b ge e m vars e' m' : alloc_variables ge e m vars e' m' ->
  live b m -> separate b e -> live b m' /\ separate b e'.
Proof.
  induction 1; intros Access Fresh; [auto|]. apply IHalloc_variables.
  - eapply Mem.perm_alloc_1; eassumption.
  - intros name t. rewrite PTree.gsspec. destruct (peq name id); [|apply Fresh].
    intros [= Eq _]. subst b1. eapply Mem.fresh_block_alloc; [eassumption|].
    eapply Mem.perm_valid_block. exact Access.
Qed.
Local Lemma release b ge e m m' : Mem.free_list m (blocks_of_env ge e) = Some m' ->
  live b m -> separate b e -> live b m'.
Proof.
  unfold blocks_of_env. intros Free Access Fresh.
  assert (Apart : forall name ty, ~ In (name,(b,ty)) (PTree.elements e)).
  { intros name ty Hit. apply (Fresh name ty), PTree.elements_complete, Hit. }
  revert m Free Access Apart. generalize (PTree.elements e).
  induction l as [|[name [slot ty]] tail IH]; intros m Free Access Apart; cbn in Free.
  - now injection Free as <-.
  - destruct Mem.free eqn:F; [|discriminate Free]. eapply IH; [exact Free| |].
    + eapply Mem.perm_free_1; [exact F| |exact Access]. left. intros ->. apply (Apart name ty). now left.
    + intros id t Listed. apply (Apart id t). now right.
Qed.
Theorem ordinary_preserves_stream b ge st after :
  ClightLocal.ordinary_step ge st after -> held b st -> held b after.
Proof.
  destruct 1; cbn [held frames]; intros Hkeep; try tauto;
    try solve [destruct Hkeep as (Access & Fresh & Stack); split;
      [eapply release; eassumption|first [exact Stack|apply unwind; exact Stack]]].
  - destruct Hkeep as [Access Stack]. split; [|exact Stack]. unfold live,Mem.perm in *.
    match goal with Assign : assign_loc _ _ _ _ _ _ _ _ |- _ => destruct Assign end.
    + match goal with Store : Mem.storev _ _ (Vptr _ _) _ = _ |- _ =>
        cbn [Mem.storev] in Store; now rewrite (Mem.store_access _ _ _ _ _ _ Store) end.
    + match goal with Store : Mem.storebytes _ _ _ _ = _ |- _ => now rewrite (Mem.storebytes_access _ _ _ _ _ Store) end.
    + match goal with Store : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Store; subst end.
      match goal with Store : Mem.storev _ _ (Vptr _ _) _ = _ |- _ =>
        cbn [Mem.storev] in Store; now rewrite (Mem.store_access _ _ _ _ _ _ Store) end.
  - destruct Hkeep as (Access & Fresh & Stack). split; [exact Access|]. split; [exact Fresh|].
    match goal with Find : find_label ?lbl ?body _ = _ |- _ =>
      pose proof (proj1 (search b lbl) body _ (unwind _ _ Stack)) as OK; rewrite Find in OK; exact OK end.
  - destruct Hkeep as [Access Stack]. inversion H; subst.
    match goal with Allocate : alloc_variables _ _ _ _ _ _ |- _ =>
      destruct (enter _ _ _ _ _ _ _ Allocate Access) as [Live Apart];
      [intros id ty; rewrite PTree.gempty; discriminate|auto] end.
Qed.
