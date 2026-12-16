From Coq Require Import ZArith Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import MainClight WaitStatus.
From SemFlow Require KernelCalls ProcessCore.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition exit_status_spec :=
  DECLARE _exit_status
  WITH why : Termination
  PRE [ tint ] PROP (valid_termination why) PARAMS (Vint (wait_word why)) SEP ()
  POST [ tint ] PROP () RETURN (Vint (report_code why)) SEP ().

Definition status_Gprog : funspecs := ltac:(with_library prog [exit_status_spec]).

Theorem body_exit_status : semax_body Vprog status_Gprog f_exit_status exit_status_spec.
Proof.
  start_function. forward_if (temp _t'1 (Vint (linux_status_code (wait_word why)))).
  - forward. entailer!. unfold linux_status_code.
    match goal with Eq : Int.and _ _ = Int.repr 0 |- _ =>
      change (Int.and (wait_word why) (Int.repr 127) = Int.zero) in Eq;
      now rewrite Eq, Int.eq_true end.
  - forward.
    { entailer!.
      pose proof (Int.and_le (Int.repr 127) (wait_word why)) as MaskBound.
      rewrite Int.and_commut in MaskBound.
      change (Int.unsigned (Int.repr 127)) with 127 in MaskBound.
      pose proof (Int.unsigned_range (Int.and (wait_word why) (Int.repr 127))).
      rewrite Int.signed_zero, Int.signed_eq_unsigned by rep_lia. rep_lia. }
    entailer!. unfold linux_status_code.
    change (Int.and (wait_word why) (Int.repr 127) <> Int.zero) in H0.
    now rewrite (Int.eq_false _ _ H0).
  - forward. entailer!. now rewrite linux_status_decodes.
Qed.

Definition valid_wait_target wanted := wanted = Int.mone \/ 0 < Int.signed wanted.
Definition WaitResult := KernelCalls.WaitResult.
Definition pid_of (r : WaitResult) :=
  match r with Some (child, _) => Int.repr (Z.pos child) | None => Int.mone end.
Definition result_status (r : WaitResult) old :=
  match r with Some (_, why) => Vint (wait_word why) | None => old end.
Definition wait_reply wanted (r : WaitResult) err :=
  match r with
  | Some (child, why) => Z.pos child <= Int.max_signed /\
      ProcessCore.child_waits_for wanted child /\ valid_termination why
  | None => err = Int.repr 4 \/ err = Int.repr 10
  end.

Definition WaitAttempt := KernelCalls.WaitAttempt.
Definition wait_attempt := KernelCalls.wait_attempt.
Definition wait_history (h : list WaitAttempt) := has_ext (KernelCalls.wait_only h).
Definition errno_at ep err := data_at Tsh tint (Vint err) ep.
Definition eintr := Int.repr 4.
Definition wait_interrupted wanted := wait_attempt wanted None eintr.
Definition attempts wanted attempts_count r err h :=
  wait_attempt wanted r err :: repeat (wait_interrupted wanted) attempts_count ++ h.

Definition errno_location_spec :=
  DECLARE ___errno_location
  WITH ep : val, e : int
  PRE [] PROP () PARAMS () SEP (errno_at ep e)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_at ep e).

Definition waitpid_spec :=
  DECLARE _waitpid
  WITH wanted : int, ptr : val, old : val, ep : val, err : int, h : list WaitAttempt
  PRE [ tint, tptr tint, tint ]
    PROP (valid_wait_target wanted) PARAMS (Vint wanted; ptr; Vint Int.zero)
    SEP (data_at Tsh tint old ptr; errno_at ep err; wait_history h)
  POST [ tint ] EX r : WaitResult, EX e : int,
    PROP (wait_reply wanted r e) RETURN (Vint (pid_of r))
    SEP (data_at Tsh tint (result_status r old) ptr; errno_at ep e;
         wait_history (wait_attempt wanted r e :: h)).

Definition reap_spec :=
  DECLARE _reap
  WITH wanted : int, ptr : val, old : val, ep : val, err : int, h : list WaitAttempt
  PRE [ tint, tptr tint ]
    PROP (valid_wait_target wanted) PARAMS (Vint wanted; ptr)
    SEP (data_at Tsh tint old ptr; errno_at ep err; wait_history h)
  POST [ tint ] EX r : WaitResult, EX e : int, EX n : nat,
    PROP (wait_reply wanted r e; r = None -> e = Int.repr 10) RETURN (Vint (pid_of r))
    SEP (data_at Tsh tint (result_status r old) ptr; errno_at ep e;
         wait_history (attempts wanted n r e h)).

Definition wait_Gprog : funspecs := ltac:(with_library prog [errno_location_spec; waitpid_spec; reap_spec]).

Definition reap_inv wanted ptr old ep h :=
  EX n : nat, EX e : int,
    PROP (valid_wait_target wanted) LOCAL (temp _expected (Vint wanted); temp _status ptr)
    SEP (data_at Tsh tint old ptr; errno_at ep e; wait_history (repeat (wait_interrupted wanted) n ++ h)).
Definition reap_exit wanted ptr old ep h :=
  EX r : WaitResult, EX n : nat, EX e : int,
    PROP (wait_reply wanted r e; r = None -> e = Int.repr 10)
    LOCAL (temp _pid (Vint (pid_of r)))
    SEP (data_at Tsh tint (result_status r old) ptr; errno_at ep e;
         wait_history (attempts wanted n r e h)).

Lemma pids_distinguish_error wanted r e : wait_reply wanted r e ->
  (pid_of r = Int.mone <-> r = None).
Proof.
  destruct r as [[child why] |]; cbn [wait_reply pid_of].
  - intros [Bound _]; split; [intros Same | discriminate].
    apply (f_equal Int.signed) in Same. rewrite Int.signed_repr, Int.signed_mone in Same by rep_lia.
    pose proof (Pos2Z.is_pos child). lia.
  - intros _. split; intros _; reflexivity.
Qed.

Theorem body_reap : semax_body Vprog wait_Gprog f_reap reap_spec.
Proof.
  start_function.
  forward_loop (reap_inv wanted ptr old ep h)
    continue: (EX r : WaitResult, EX n : nat, EX e : int,
      PROP (wait_reply wanted r e)
      LOCAL (temp _expected (Vint wanted); temp _status ptr; temp _pid (Vint (pid_of r)))
      SEP (data_at Tsh tint (result_status r old) ptr; errno_at ep e;
           wait_history (attempts wanted n r e h)))
    break: (reap_exit wanted ptr old ep h).
  - unfold reap_inv. Exists O err. entailer!; cbn [repeat app]; try apply derives_refl.
  - unfold reap_inv. Intros n e.
    forward_call (wanted, ptr, old, ep, e, repeat (wait_interrupted wanted) n ++ h).
    Intros reply. destruct reply as [r next]. Intros. forward.
    Exists r n next. entailer!; unfold attempts; try apply derives_refl.
  - Intros r n e.
    forward_if (PROP (wait_reply wanted r e)
      LOCAL (temp _expected (Vint wanted); temp _status ptr; temp _pid (Vint (pid_of r));
             temp _t'1 (Val.of_bool (Int.eq (pid_of r) Int.mone && Int.eq e eintr)))
      SEP (data_at Tsh tint (result_status r old) ptr; errno_at ep e;
           wait_history (attempts wanted n r e h))).
    + forward_call (ep, e). unfold errno_at. forward. forward.
      change (pid_of r = Int.mone) in H1. rewrite H1, Int.eq_true.
      unfold errno_at, eintr. entailer!.
      destruct (Int.eq e (Int.repr 4)); reflexivity.
    + forward.
      change (pid_of r <> Int.mone) in H1. rewrite (Int.eq_false _ _ H1).
      entailer!.
    + pose proof (Int.eq_spec (pid_of r) Int.mone) as Pid.
      pose proof (Int.eq_spec e eintr) as Errno.
      forward_if.
      * assert (r = None /\ e = eintr) as [-> ->].
        { destruct (Int.eq (pid_of r) Int.mone), (Int.eq e eintr);
            try solve [match goal with H : typed_true _ _ |- _ => discriminate H end].
          split; [eapply pids_distinguish_error; eassumption | exact Errno]. }
        forward. unfold reap_inv. Exists (S n) eintr. entailer!; unfold attempts, wait_interrupted;
          cbn [repeat]; try apply derives_refl.
      * assert (r = None -> e = Int.repr 10) as NoChild.
        { intros ->. rewrite Int.eq_true in *.
          destruct (Int.eq e eintr); try solve [match goal with H : typed_false _ _ |- _ => discriminate H end].
          match goal with H : wait_reply _ None _ |- _ => cbn [wait_reply] in H end.
          unfold eintr in Errno. intuition congruence. }
        forward. unfold reap_exit. Exists r n e. entailer!.
  - unfold reap_exit. Intros r n e. forward. Exists r e n. entailer!.
Qed.
