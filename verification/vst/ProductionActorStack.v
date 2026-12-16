From Coq Require Import Bool List PArith Strings.String ZArith.
From compcert Require Import AST Ctypes Clight Coqlib Globalenvs Integers Maps Values.
From SemFlow Require Import ClightCallRegion MainClight MainForkEntry.
From SemFlow Require ClightLocal ClightProjection MmapGuard ProcessCore.

(* Count calls from the bottom. The main frame is followed by run_children,
   regardless of the depth of a worker's current helper call. *)
Inductive Caller := NoCall | MainOnly | ChildFrame (te : temp_env).
Fixpoint caller_at k := match k with
  | Kstop => NoCall
  | Kcall _ _ _ te r => match caller_at r with
    | NoCall => MainOnly | MainOnly => ChildFrame te | frame => frame end
  | Kseq _ r | Kloop1 _ _ r | Kloop2 _ _ r | Kswitch r => caller_at r end.
Definition stack_at st := match st with
  | State _ _ k _ _ _ | Callstate _ _ k _ | Returnstate _ k _ => caller_at k end.
Definition saved cfg i te := PTree.get _config te = Some (Vptr cfg Ptrofs.zero) /\ PTree.get _i te = Some (counter i).
Definition has_worker cfg i frame := match frame with ChildFrame te => saved cfg i te | _ => False end.

(* Only the straight-line suffix between the return from worker_run and
   _exit executes in run_children itself. Check all writes to its temps. *)
Definition untouched dst := match dst with
  | Some x => negb (Pos.eqb x _config || Pos.eqb x _i) | None => true end.
Definition exiting (fd : Clight.fundef) := match fd with
  | External (EF_external name _) _ _ _ => String.eqb name "_exit" | _ => false end.
Fixpoint finish ge f last s := match s with
  | Sskip => negb last
  | Sset x _ => negb last && untouched (Some x)
  | Scall dst a _ => if last then direct ge (fun _ => exiting) f true a else untouched dst
  | Ssequence x y => finish ge f false x && finish ge f last y
  | Sifthenelse _ x y => finish ge f last x && finish ge f last y
  | _ => false end.
Inductive suffix ge f : bool -> cont -> Prop :=
| Terminal k : suffix ge f true k
| More s last k : finish ge f last s = true -> suffix ge f last k -> suffix ge f false (Kseq s k).
Section Stack.
Context (ge : genv) (cfg : block) (i : Z).
Definition returning f e te k := caller_at k = MainOnly /\ saved cfg i te /\ unshadowed f e /\ suffix ge f false k.
Fixpoint anchored k : Prop := match k with
  | Kstop => False
  | Kcall dst f e te r => anchored r \/ (untouched dst = true /\ returning f e te r)
  | Kseq _ r | Kloop1 _ _ r | Kloop2 _ _ r | Kswitch r => anchored r end.
Definition framed st := match st with
  | State f s k e te _ => anchored k \/ (caller_at k = MainOnly /\ saved cfg i te /\ unshadowed f e /\
      exists last, suffix ge f last k /\ finish ge f last s = true)
  | Callstate fd _ k _ => anchored k \/ (exiting fd = true /\ has_worker cfg i (caller_at k))
  | Returnstate _ k _ => anchored k end.

Lemma anchored_saved k : anchored k -> has_worker cfg i (caller_at k).
Proof.
  induction k; cbn [caller_at anchored]; auto. intros [Anchor|(_ & Tail & Saved & _)].
  - specialize (IHk Anchor). destruct (caller_at k); exact IHk || contradiction.
  - rewrite Tail. exact Saved.
Qed.
Lemma framed_call st : framed st -> (match st with State _ _ _ _ _ _ => False | _ => True end) ->
  has_worker cfg i (stack_at st).
Proof. destruct st; cbn [framed stack_at]; [tauto|intros [A|[_ A]] _; [apply anchored_saved|]; exact A|auto using anchored_saved]. Qed.
Local Lemma keep dst v te : untouched dst = true -> saved cfg i te -> saved cfg i (set_opttemp dst v te).
Proof.
  destruct dst as [x|]; [|auto]. unfold untouched. rewrite negb_true_iff, orb_false_iff, !Pos.eqb_neq.
  intros [A B]. unfold saved, set_opttemp. rewrite !PTree.gso by congruence. auto.
Qed.
Local Lemma unwind k : anchored k -> anchored (call_cont k).
Proof. induction k; cbn; auto. Qed.
Local Definition label_safe (result : option (statement * cont)) := match result with
  | Some (_,tail) => anchored tail | None => True end.
Local Lemma search_cases first second : label_safe first -> label_safe second ->
  label_safe (match first with Some sk => Some sk | None => second end).
Proof. destruct first; auto. Qed.
Local Lemma label_safe_search lbl :
  (forall s k, anchored k -> label_safe (find_label lbl s k)) /\
  (forall ls k, anchored k -> label_safe (find_label_ls lbl ls k)).
Proof.
  apply ClightProjection.label_search_ind; cbn; intros; try exact I;
    try solve [apply search_cases; auto | auto].
  destruct (ident_eq lbl l); [exact H0|auto].
Qed.

Lemma frame_call f dst a args k e te m v fd actual : framed (State f (Scall dst a args) k e te m) ->
  eval_expr ge e te m a v -> Genv.find_funct ge v = Some fd -> framed (Callstate fd actual (Kcall dst f e te k) m).
Proof.
  intros [A|(Tail & Saved & Vars & [|] & K & Check)] Eval Find.
  - left. now left.
  - right. split; [exact (ClightCallRegion.direct_sound _ (fun _ => exiting) _ _ _ _ _ _ _ _ Vars Check Eval Find)|].
    cbn [caller_at]. rewrite Tail. exact Saved.
  - left. right. exact (conj Check (conj Tail (conj Saved (conj Vars K)))).
Qed.
Local Lemma ordinary_frame st next : ClightLocal.ordinary_step ge st next -> framed st -> framed next.
Proof.
  destruct 1; try solve [intro Hreg; eapply frame_call; eassumption].
  all: cbn [framed anchored caller_at].
  22: { intros [A|(Keep & Tail & Saved & Vars & K)]; [now left|right].
    refine (conj Tail (conj (keep _ _ _ Keep Saved) (conj Vars _))). exists false. auto. }
  21: { intros [A|[E _]]; [now left|discriminate E]. }
  all: intros [A|(Tail & Saved & Vars & last & K & Check)];
    try solve [left; exact A | exact A | exact (unwind _ A)] ;
    try (destruct H as [-> | ->]); try (cbn [finish] in Check; discriminate Check).
  all: try (cbn [finish] in Check).
  - apply andb_true_iff in Check as [Off Keep]. apply negb_true_iff in Off. subst last. right.
    refine (conj Tail (conj (keep (Some id) v _ Keep Saved) (conj Vars _))). exists false. auto.
  - apply andb_true_iff in Check as [X Y]. right. refine (conj Tail (conj Saved (conj Vars _))).
    exists false. split; [eapply More; eassumption|exact X].
  - apply negb_true_iff in Check. subst last. inversion K; subst. right.
    refine (conj Tail (conj Saved (conj Vars _))). eexists. split; eassumption.
  - apply andb_true_iff in Check as [X Y]. right. refine (conj Tail (conj Saved (conj Vars _))).
    exists last. split; [exact K|destruct b; assumption].
  - apply negb_true_iff in Check. subst last. inversion K.
  - apply negb_true_iff in Check. subst last. inversion K.
  - apply negb_true_iff in Check. subst last. inversion K; subst. contradiction.
  - apply negb_true_iff in Check. subst last. inversion K.
  - left. pose proof (proj1 (label_safe_search lbl) (fn_body f) _ (unwind _ A)) as Found.
    rewrite H in Found. exact Found.
Qed.
Theorem frame_step st next : MmapGuard.linux_step ge st next -> framed st -> framed next.
Proof.
  destruct 1; [now apply ordinary_frame|]. intros [A|(Tail & Saved & Vars & last & K & Check)]; [now left|right].
  refine (conj Tail (conj Saved (conj Vars _))). exists last. split; [exact K|].
  cbn [MmapGuard.guard_stmt finish] in Check. apply andb_true_iff in Check. destruct test_failed; tauto.
Qed.
End Stack.
