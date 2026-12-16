(* The ordinary rules below are adapted from CompCert 3.15 cfrontend/Clight.v.
   Copyright Institut National de Recherche en Informatique et en Automatique.
   Distributed under the GNU LGPL version 2.1 or later. *)
From Coq Require Import List.
From compcert Require Import AST Ctypes Clight Values Memory Events Globalenvs Maps Cop.

Definition local_c_state (s : Clight.state) : Prop :=
  match s with
  | Callstate (External _ _ _ _) _ _ _ | State _ (Sbuiltin _ _ _ _) _ _ _ _ => False
  | _ => True
  end.

(* Extract the exact ordinary steps used by the scheduler. Evaluation,
   memory access, and function entry use the CompCert definitions. External
   calls and builtins are handled at the execution model's external boundary. *)
Inductive ordinary_step (ge : genv) : state -> state -> Prop :=

  | step_assign: forall f a1 a2 k e le m loc ofs bf v2 v m',
      eval_lvalue ge e le m a1 loc ofs bf ->
      eval_expr ge e le m a2 v2 ->
      sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
      assign_loc ge (typeof a1) m loc ofs bf v m' ->
      ordinary_step ge (State f (Sassign a1 a2) k e le m)
        (State f Sskip k e le m')

  | step_set:   forall f id a k e le m v,
      eval_expr ge e le m a v ->
      ordinary_step ge (State f (Sset id a) k e le m)
        (State f Sskip k e (PTree.set id v le) m)

  | step_call:   forall f optid a al k e le m tyargs tyres cconv vf vargs fd,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
      eval_expr ge e le m a vf ->
      eval_exprlist ge e le m al tyargs vargs ->
      Genv.find_funct ge vf = Some fd ->
      type_of_fundef fd = Tfunction tyargs tyres cconv ->
      ordinary_step ge (State f (Scall optid a al) k e le m)
        (Callstate fd vargs (Kcall optid f e le k) m)

  | step_seq:  forall f s1 s2 k e le m,
      ordinary_step ge (State f (Ssequence s1 s2) k e le m)
        (State f s1 (Kseq s2 k) e le m)
  | step_skip_seq: forall f s k e le m,
      ordinary_step ge (State f Sskip (Kseq s k) e le m)
        (State f s k e le m)
  | step_continue_seq: forall f s k e le m,
      ordinary_step ge (State f Scontinue (Kseq s k) e le m)
        (State f Scontinue k e le m)
  | step_break_seq: forall f s k e le m,
      ordinary_step ge (State f Sbreak (Kseq s k) e le m)
        (State f Sbreak k e le m)

  | step_ifthenelse:  forall f a s1 s2 k e le m v1 b,
      eval_expr ge e le m a v1 ->
      bool_val v1 (typeof a) m = Some b ->
      ordinary_step ge (State f (Sifthenelse a s1 s2) k e le m)
        (State f (if b then s1 else s2) k e le m)

  | step_loop: forall f s1 s2 k e le m,
      ordinary_step ge (State f (Sloop s1 s2) k e le m)
        (State f s1 (Kloop1 s1 s2 k) e le m)
  | step_skip_or_continue_loop1:  forall f s1 s2 k e le m x,
      x = Sskip \/ x = Scontinue ->
      ordinary_step ge (State f x (Kloop1 s1 s2 k) e le m)
        (State f s2 (Kloop2 s1 s2 k) e le m)
  | step_break_loop1:  forall f s1 s2 k e le m,
      ordinary_step ge (State f Sbreak (Kloop1 s1 s2 k) e le m)
        (State f Sskip k e le m)
  | step_skip_loop2: forall f s1 s2 k e le m,
      ordinary_step ge (State f Sskip (Kloop2 s1 s2 k) e le m)
        (State f (Sloop s1 s2) k e le m)
  | step_break_loop2: forall f s1 s2 k e le m,
      ordinary_step ge (State f Sbreak (Kloop2 s1 s2 k) e le m)
        (State f Sskip k e le m)

  | step_return_0: forall f k e le m m',
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      ordinary_step ge (State f (Sreturn None) k e le m)
        (Returnstate Vundef (call_cont k) m')
  | step_return_1: forall f a k e le m v v' m',
      eval_expr ge e le m a v ->
      sem_cast v (typeof a) f.(fn_return) m = Some v' ->
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      ordinary_step ge (State f (Sreturn (Some a)) k e le m)
        (Returnstate v' (call_cont k) m')
  | step_skip_call: forall f k e le m m',
      is_call_cont k ->
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      ordinary_step ge (State f Sskip k e le m)
        (Returnstate Vundef k m')

  | step_switch: forall f a sl k e le m v n,
      eval_expr ge e le m a v ->
      sem_switch_arg v (typeof a) = Some n ->
      ordinary_step ge (State f (Sswitch a sl) k e le m)
        (State f (seq_of_labeled_statement (select_switch n sl)) (Kswitch k) e le m)
  | step_skip_break_switch: forall f x k e le m,
      x = Sskip \/ x = Sbreak ->
      ordinary_step ge (State f x (Kswitch k) e le m)
        (State f Sskip k e le m)
  | step_continue_switch: forall f k e le m,
      ordinary_step ge (State f Scontinue (Kswitch k) e le m)
        (State f Scontinue k e le m)

  | step_label: forall f lbl s k e le m,
      ordinary_step ge (State f (Slabel lbl s) k e le m)
        (State f s k e le m)

  | step_goto: forall f lbl k e le m s' k',
      find_label lbl f.(fn_body) (call_cont k) = Some (s', k') ->
      ordinary_step ge (State f (Sgoto lbl) k e le m)
        (State f s' k' e le m)

  | step_internal_function: forall f vargs k m e le m1,
      function_entry2 ge f vargs m e le m1 ->
      ordinary_step ge (Callstate (Internal f) vargs k m)
        (State f f.(fn_body) k e le m1)

  | step_returnstate: forall v optid f e le k m,
      ordinary_step ge (Returnstate v (Kcall optid f e le k) m)
        (State f Sskip k e (set_opttemp optid v le) m).

Theorem ordinary_step_has_local_source ge before after :
  ordinary_step ge before after -> local_c_state before.
Proof. destruct 1; try exact I; destruct H as [-> | ->]; exact I. Qed.

(* This comparison is kernel-checked. Its statement mentions CompCert's
   full relation and therefore its external semantic parameters. The local
   scheduler and its proof obligations use ordinary_step directly. *)
Lemma ordinary_step_compcert ge before after :
  ordinary_step ge before after <-> local_c_state before /\ Clight.step2 ge before E0 after.
Proof.
  split.
  - intro Step. split; [eapply ordinary_step_has_local_source; exact Step |].
    unfold Clight.step2. destruct Step; solve [econstructor; eassumption | constructor].
  - intros [Local Step]. unfold Clight.step2 in Step.
    inversion Step; subst; try contradiction;
      solve [econstructor; eassumption | constructor].
Qed.
