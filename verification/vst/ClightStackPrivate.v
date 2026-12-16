From Coq Require Import List.
From compcert Require Import AST Clight Coqlib Maps Memory Values.
From SemFlow Require ClightLocal ClightProjection MmapGuard ProcessCore.

(* The outermost caller can own the public configuration. The predicate
   selects frames whose locals must stay disjoint from a given old block. *)
Section Stack.
Context (select : function -> Prop) (a : block).
Definition apart_env (e : env) := forall id x ty, PTree.get id e = Some (x,ty) -> x <> a.
Fixpoint apart_cont k := match k with
  | Kstop => True
  | Kseq _ k | Kloop1 _ _ k | Kloop2 _ _ k | Kswitch k => apart_cont k
  | Kcall _ f e _ k => (select f -> apart_env e) /\ apart_cont k end.
Definition apart_stack st := match st with
  | State f _ k e _ _ => (select f -> apart_env e) /\ apart_cont k
  | Callstate _ _ k _ | Returnstate _ k _ => apart_cont k end.

Lemma apart_alloc ge e m vars e' after : alloc_variables ge e m vars e' after ->
  Mem.valid_block m a -> apart_env e -> apart_env e'.
Proof.
  induction 1; intros Valid Env; [exact Env|].
  apply IHalloc_variables; [eapply Mem.valid_block_alloc; eassumption|].
  intros id' x ty' At. rewrite PTree.gsspec in At. destruct (peq id' id).
  - injection At as <- <-. intro Eq. subst. eapply Mem.fresh_block_alloc; eassumption.
  - exact (Env _ _ _ At).
Qed.

Local Lemma unwind k : apart_cont k -> apart_cont (call_cont k).
Proof. induction k; cbn; auto. Qed.

Local Definition label_safe (result : option (statement * cont)) := match result with
  | Some (_,tail) => apart_cont tail | None => True end.
Local Lemma search_cases first second : label_safe first -> label_safe second ->
  label_safe (match first with Some sk => Some sk | None => second end).
Proof. destruct first; auto. Qed.
Local Lemma label_safe_search lbl :
  (forall s k, apart_cont k -> label_safe (find_label lbl s k)) /\
  (forall ls k, apart_cont k -> label_safe (find_label_ls lbl ls k)).
Proof.
  apply ClightProjection.label_search_ind; cbn; intros; try exact I;
    try solve [apply search_cases; auto | auto].
  destruct (ident_eq lbl l); [exact H0|auto].
Qed.

Local Lemma ordinary_stack ge st next : ClightLocal.ordinary_step ge st next ->
  Mem.valid_block (ProcessCore.state_mem st) a -> apart_stack st -> apart_stack next.
Proof.
  destruct 1; cbn [ProcessCore.state_mem apart_stack apart_cont]; intros Valid Safe;
    try exact Safe; try exact (proj2 Safe); try exact (unwind _ (proj2 Safe)).
  - pose proof (proj1 (label_safe_search lbl) (fn_body f) _ (unwind _ (proj2 Safe))) as Tail.
    rewrite H in Tail. exact (conj (proj1 Safe) Tail).
  - split; [|exact Safe]. intro Selected.
    match goal with Entry : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Entry; subst end.
    eapply apart_alloc; [eassumption|exact Valid|]. intros id x ty At. rewrite PTree.gempty in At. discriminate At.
Qed.

Theorem linux_stack ge st next : MmapGuard.linux_step ge st next -> Mem.valid_block (ProcessCore.state_mem st) a ->
  apart_stack st -> apart_stack next.
Proof. destruct 1; [now apply ordinary_stack with (ge:=ge)|intros _ Hstack; exact Hstack]. Qed.
End Stack.
