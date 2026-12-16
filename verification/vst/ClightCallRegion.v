From Coq Require Import Bool List PArith Strings.String.
From compcert Require Import AST Ctypes Clight Globalenvs Integers Maps Values.
From SemFlow Require ClightLocal MmapGuard.

(* A finite certificate for a region of the linked call graph. Depth
   bounds nested calls only. Neither loops nor scheduler steps consume it.
   A straight-line suffix can end in _exit even when its syntactic
   continuation (the parent's fork loop) is outside the region. *)
Definition no_labels (_ : ident) := false.
Definition unshadowed f (e : env) := forall id,
  ~ In id (var_names (fn_vars f)) -> PTree.get id e = None.

Definition direct (ge : genv) (test : bool -> Clight.fundef -> bool) f last a :=
  match a with
  | Evar id (Tfunction _ _ _) =>
      if in_dec Pos.eq_dec id (var_names (fn_vars f)) then false else
      match Genv.find_symbol ge id with
      | Some b => match Genv.find_funct_ptr ge b with Some fd => test last fd | _ => false end
      | None => false end
  | _ => false end.

Fixpoint check_statement (calls : bool -> expr -> bool) (labels : ident -> bool)
    (flat last : bool) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ => negb last
  | Scall _ a _ => calls last a
  | Ssequence x y => check_statement calls labels flat false x && check_statement calls labels flat last y
  | Sifthenelse _ x y => check_statement calls labels flat last x && check_statement calls labels flat last y
  | Sloop x y => negb flat && negb last && check_statement calls labels false false x &&
      check_statement calls labels false false y
  | Scontinue | Sbreak | Sreturn _ => negb flat && negb last
  | Slabel _ x => check_statement calls labels flat last x
  | Sgoto id => negb flat && negb last && labels id
  | _ => false end.

Fixpoint check_function (ge : genv) (depth : nat) (last : bool) (fd : Clight.fundef) : bool :=
  match fd with
  | External EF_free _ _ _ => negb last
  | External (EF_external name _) _ _ _ =>
      if last then String.eqb name "_exit" else negb (String.eqb name "fork")
  | Internal f => match depth with
      | O => false
      | S d => negb last && check_statement (direct ge (check_function ge d) f) no_labels false false (fn_body f)
      end
  | _ => false end.

Definition checked ge f labels flat last s := exists d,
  check_statement (direct ge (check_function ge d) f) labels flat last s = true.
Definition handlers ge f labels k := forall id, labels id = true -> exists s tail,
  find_label id (fn_body f) k = Some (s,Kseq tail k) /\
  checked ge f labels false false s /\ checked ge f labels false false tail.

Inductive stack (ge : genv) : function -> env -> (ident -> bool) -> bool -> bool -> cont -> Prop :=
| Top f e l : handlers ge f l Kstop -> stack ge f e l false false Kstop
| Caller f e l dst g vars te k jumps mode :
    handlers ge f l (Kcall dst g vars te k) -> unshadowed g vars ->
    stack ge g vars jumps mode false k -> stack ge f e l false false (Kcall dst g vars te k)
| Pending f e l mode last s k : checked ge f l mode last s -> stack ge f e l mode last k ->
    stack ge f e l mode false (Kseq s k)
| First f e l x y k : checked ge f l false false (Sloop x y) ->
    stack ge f e l false false k -> stack ge f e l false false (Kloop1 x y k)
| Next f e l x y k : checked ge f l false false (Sloop x y) ->
    stack ge f e l false false k -> stack ge f e l false false (Kloop2 x y k)
| Unreachable f e l k : stack ge f e l true true k.

Definition return_site ge k := match k with
  | Kstop => True
  | Kcall _ f e _ rest => unshadowed f e /\ exists l mode, stack ge f e l mode false rest
  | _ => False end.

Definition in_region ge st := match st with
  | State f s k e _ _ => unshadowed f e /\ exists l mode last,
      stack ge f e l mode last k /\ checked ge f l mode last s
  | Callstate fd _ k _ => exists d last, check_function ge d last fd = true /\ (last = false -> return_site ge k)
  | Returnstate _ k _ => return_site ge k end.

Local Lemma direct_sound ge test f last a e te m v fd : unshadowed f e ->
  direct ge test f last a = true -> eval_expr ge e te m a v -> Genv.find_funct ge v = Some fd -> test last fd = true.
Proof.
  intros Vars Good Eval Find. destruct a; try discriminate Good.
  match goal with t : type |- _ => destruct t; try discriminate Good end.
  cbn [direct] in Good. destruct (in_dec Pos.eq_dec i (var_names (fn_vars f))) as [Bad|Free]; [discriminate Good|].
  specialize (Vars i Free). inversion Eval; subst.
  match goal with V : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion V; subst; [congruence|] end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inversion D; subst; try discriminate end.
  match goal with H : Genv.find_symbol _ _ = _ |- _ => rewrite H in Good end.
  change (Genv.find_funct_ptr ge loc = Some fd) in Find. now rewrite Find in Good.
Qed.

Local Lemma allocated_names ge vars e m next after : alloc_variables ge e m vars next after ->
  forall id, ~ In id (var_names vars) -> PTree.get id next = PTree.get id e.
Proof.
  induction 1; intros name Fresh; [reflexivity|]. cbn in Fresh.
  rewrite IHalloc_variables by tauto. apply PTree.gso. congruence || intuition congruence.
Qed.

Local Lemma unwind ge f e l mode last k : stack ge f e l mode last k ->
  mode = false -> return_site ge (call_cont k) /\ stack ge f e l false false (call_cont k) /\
    handlers ge f l (call_cont k).
Proof.
  induction 1; intro Eq; cbn [call_cont return_site] in *; try discriminate;
    try (apply IHstack; reflexivity); eauto 9 using Top, Caller.
Qed.

Theorem region_call ge f dst a args k e te m v fd actual :
  in_region ge (State f (Scall dst a args) k e te m) -> eval_expr ge e te m a v ->
  Genv.find_funct ge v = Some fd -> in_region ge (Callstate fd actual (Kcall dst f e te k) m).
Proof.
  intros (Vars & l & mode & last & K & d & Good) Eval Find.
  exists d,last. split; [exact (direct_sound _ _ _ _ _ _ _ _ _ _ Vars Good Eval Find)|].
  intros ->. exact (conj Vars (ex_intro _ l (ex_intro _ mode K))).
Qed.

Local Lemma enter_region ge f args k m e te after :
  function_entry2 ge f args m e te after -> in_region ge (Callstate (Internal f) args k m) ->
  in_region ge (State f (fn_body f) k e te after).
Proof.
  intros Entry ([|d] & last & Test & Ret); [discriminate Test|].
  cbn [check_function] in Test. apply andb_true_iff in Test as [Off Body].
  apply negb_true_iff in Off. specialize (Ret Off). split.
  - intros id Fresh. inversion Entry; subst.
    match goal with A : alloc_variables _ _ _ _ _ _ |- _ => rewrite (allocated_names _ _ _ _ _ _ A id Fresh) end.
    apply PTree.gempty.
  - exists no_labels,false,false. split; [|now exists d].
    destruct k; cbn [return_site] in Ret; try contradiction.
    + apply Top. intros id Bad. discriminate Bad.
    + destruct Ret as (Names & l & mode & K). eapply Caller; [|exact Names|exact K]. intros id Bad. discriminate Bad.
Qed.

Local Ltac region_state :=
  split; [assumption|]; do 3 eexists; split; [eassumption|unfold checked; exists O; reflexivity].

Local Lemma ordinary_region ge st next : ClightLocal.ordinary_step ge st next -> in_region ge st -> in_region ge next.
Proof.
  destruct 1; try solve [intro Hreg; eapply region_call; eassumption | eapply enter_region; eassumption].
  all: cbn [in_region return_site].
  21: { intros (Vars & l & mode & K). region_state. }
  all: intros (Vars & l & mode & last & K & d & Good); cbn [check_statement] in Good;
    repeat rewrite andb_true_iff in Good; repeat rewrite negb_true_iff in Good; try discriminate Good.
  - subst last. region_state.
  - subst last. region_state.
  - destruct Good as [X Y]. split; [exact Vars|]. exists l,mode,false. split; [|now exists d].
    eapply Pending; [|exact K]. now exists d.
  - subst last. inversion K; subst. split; [exact Vars|]. do 3 eexists. split; eassumption.
  - destruct Good as [-> ->]. inversion K; subst. destruct last; [inversion H6|region_state].
  - destruct Good as [-> ->]. inversion K; subst. destruct last; [inversion H6|region_state].
  - split; [exact Vars|]. exists l,mode,last. split; [exact K|]. exists d. destruct b; tauto.
  - destruct Good as [[[-> ->] X] Y]. split; [exact Vars|]. exists l,false,false. split; [|now exists d].
    apply First; [exists d; cbn [check_statement]; now rewrite X,Y|exact K].
  - destruct H as [->| ->]; cbn [check_statement] in Good; destruct mode,last; try discriminate Good;
      inversion K; subst; split; [exact Vars| |exact Vars|]; exists l,false,false; split;
      try solve [apply Next; assumption];
      match goal with T : checked _ _ _ _ _ (Sloop _ _) |- _ => destruct T as [depth T]; exists depth;
        cbn [check_statement] in T; now apply andb_true_iff in T as [_ T] end.
  - destruct Good as [-> ->]. inversion K; subst. region_state.
  - subst last. inversion K; subst. split; [exact Vars|]. exists l,false,false. split; assumption.
  - destruct Good as [-> ->]. inversion K; subst. region_state.
  - destruct Good as [-> ->]. exact (proj1 (unwind _ _ _ _ _ _ _ K eq_refl)).
  - destruct Good as [-> ->]. exact (proj1 (unwind _ _ _ _ _ _ _ K eq_refl)).
  - subst last. destruct k; try contradiction; inversion K; subst; cbn [return_site]; eauto.
  - destruct H as [->| ->]; destruct mode,last; inversion K; subst; discriminate Good.
  - destruct Good as [-> ->]. inversion K.
  - split; [exact Vars|]. exists l,mode,last. split; [exact K|now exists d].
  - destruct Good as [[-> ->] Allowed]. destruct (unwind _ _ _ _ _ _ _ K eq_refl) as (_ & Base & Labels).
    destruct (Labels lbl Allowed) as (body & tail & Where & Safe & Rest). rewrite Where in H. injection H as <- <-.
    split; [exact Vars|]. exists l,false,false. split; [eapply Pending; eassumption|exact Safe].
Qed.

Theorem region_step ge st next : MmapGuard.linux_step ge st next -> in_region ge st -> in_region ge next.
Proof.
  destruct 1; [now apply ordinary_region|]. intros (Vars & l & mode & last & K & d & Good).
  split; [exact Vars|]. exists l,mode,last. split; [exact K|]. exists d.
  cbn [MmapGuard.guard_stmt check_statement] in Good. apply andb_true_iff in Good. destruct test_failed; tauto.
Qed.
