From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import MainClight MainWait Protocol SysV.
From SemFlow Require Ipc.

#[local] Existing Instance MainWait.CompSpecs.

Definition t_config := Tstruct _Config noattr.
Definition t_shared := Tstruct _Shared noattr.
Definition t_run := Tstruct _Run noattr.
Definition vint n := Vint (Int.repr n).
Definition run_args sh run shared sid := data_at sh t_run (shared, Vint sid) run.
Definition counts_at sh cfg pa pb ca cb :=
  field_at sh t_config [StructField _group_count] (map vint [pa; pb; ca; cb]) cfg.
Definition flags_at p a b :=
  field_at Tsh t_shared [StructField _closed] [Val.of_bool a; Val.of_bool b] p.
Definition consumer_count t (ca cb : Z) := match t with A => ca | B => cb end.
Definition closed_a t (a changed : bool) := match t with A => orb a changed | B => a end.
Definition closed_b t (b changed : bool) := match t with A => b | B => orb b changed end.

Inductive close_reply sid t count past : Z -> int -> list Ipc.Attempt -> bool -> Prop :=
| CloseLockFailed e n : Ipc.final_result (-1) e ->
    close_reply sid t count past (-1) e (Ipc.after_apply sid lock_batch n (-1) e past) false
| CloseFlagSet e n r e' m : Ipc.final_result r e' ->
    close_reply sid t count past r e'
      (Ipc.after_apply sid (publish_batch t count) m r e'
        (Ipc.after_apply sid lock_batch n 0 e past)) true.

(* On a publish failure the flag is already stored. Its relation to the
   remaining mutex adjustment belongs to the scheduler invariant. *)
Definition close_type_spec := DECLARE _close_type
  WITH sh : share, run : val, p : val, cfg : val, sid : int, t : Kind,
       pa : Z, pb : Z, ca : Z, cb : Z, a : bool, b : bool,
       ep : val, e : int, past : list Ipc.Attempt
  PRE [ tptr t_run, tptr t_config, tint ]
    PROP (readable_share sh; 1 <= ca <= 8; 1 <= cb <= 8)
    PARAMS (run; cfg; vint (Ipc.lane_number t))
    SEP (run_args sh run p sid; counts_at sh cfg pa pb ca cb; flags_at p a b;
         Ipc.errno_at ep e; Ipc.history past)
  POST [ tint ] EX r : Z, EX final_error : int, EX hist : list Ipc.Attempt, EX changed : bool,
    PROP (close_reply sid t (consumer_count t ca cb) past r final_error hist changed)
    RETURN (vint r)
    SEP (run_args sh run p sid; counts_at sh cfg pa pb ca cb;
         flags_at p (closed_a t a changed) (closed_b t b changed);
         Ipc.errno_at ep final_error; Ipc.history hist).

Definition Gprog : funspecs := ltac:(with_library prog [Ipc.lock_spec; Ipc.publish_spec; close_type_spec]).

Theorem body_close_type : semax_body Vprog Gprog f_close_type close_type_spec.
Proof.
  start_function. unfold run_args. forward.
  forward_call (sid, ep, e, past).
  Intros reply. destruct reply as [[lr le] ln]. Intros. cbn [fst snd] in *.
  match goal with H : Ipc.final_result _ _ |- _ => rename H into LockReply end.
  forward_if.
  - assert (lr = -1) as ->.
    { destruct LockReply as [[-> | ->] _]; try reflexivity; discriminate. }
    forward. Exists (-1) le (Ipc.after_apply sid lock_batch ln (-1) le past) false.
    unfold run_args, flags_at, closed_a, closed_b, vint. destruct t, a, b; entailer!; now constructor.
  - assert (lr = 0) as ->.
    { destruct LockReply as [[-> | ->] _]; try reflexivity;
        exfalso; match goal with H : ?x <> ?y |- _ => apply H; reflexivity end. }
    set (locked := Ipc.after_apply sid lock_batch ln 0 le past).
    unfold counts_at, flags_at. destruct t; cbn [vint Ipc.lane_number consumer_count map];
      forward; forward; forward; forward.
    + forward_call (sid, A, ca, ep, le, locked).
      Intros reply. destruct reply as [[r err] n]. Intros. cbn [fst snd] in *.
      forward. Exists r err (Ipc.after_apply sid (publish_batch A ca) n r err locked) true.
      unfold run_args, flags_at, counts_at, closed_a, closed_b, vint. destruct a; entailer!; now constructor.
    + forward_call (sid, B, cb, ep, le, locked).
      Intros reply. destruct reply as [[r err] n]. Intros. cbn [fst snd] in *.
      forward. Exists r err (Ipc.after_apply sid (publish_batch B cb) n r err locked) true.
      unfold run_args, flags_at, counts_at, closed_a, closed_b, vint. destruct b; entailer!; now constructor.
Qed.

Theorem close_success_publishes sid t count past err hist changed :
  close_reply sid t count past 0 err hist changed ->
  changed = true /\ exists lock_err lock_retries publish_retries,
    hist = Ipc.after_apply sid (publish_batch t count) publish_retries 0 err
      (Ipc.after_apply sid lock_batch lock_retries 0 lock_err past).
Proof. intro Reply. inversion Reply; subst; split; eauto. Qed.
