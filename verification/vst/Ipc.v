From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_extspec.
From SemFlow Require Import IpcClight Protocol SysV.
From SemFlow Require KernelCalls.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_sembuf := Tstruct _sembuf noattr.
Definition repr_change (c : SemOp) : reptype t_sembuf :=
  (Vint (Int.repr (sem_index c)), (Vint (Int.repr (sem_delta c)), Vint (Int.repr (sem_flags c)))).
Definition batch_at sh batch p : mpred :=
  match batch with
  | [c] => data_at sh t_sembuf (repr_change c) p
  | _ => data_at sh (tarray t_sembuf (Zlength batch)) (map repr_change batch) p
  end.

Definition lane_number t := match t with A => 0 | B => 1 end.
Definition request_good (batch : list SemOp) := 1 <= Zlength batch <= 3.
Definition semop_result r := r = 0 \/ r = -1.
Definition final_result r err := semop_result r /\ (r = -1 -> err <> Int.repr 4).

(* The external state records completed calls, newest first. The syscall spec
   exposes arguments, batch immutability and the thread-local errno value.
   Linking these events to Linux semaphore state requires an external semantics. *)
Definition Attempt := KernelCalls.Attempt.
Definition attempt := KernelCalls.attempt.
Definition history (h : list Attempt) := has_ext (KernelCalls.semop_only h).
Definition errno_at ep e := data_at Tsh tint (Vint e) ep.
Definition retried sid batch := attempt sid batch (-1) (Int.repr 4).
Definition after_apply sid batch n r e h := attempt sid batch r e :: repeat (retried sid batch) n ++ h.

Definition errno_location_spec :=
  DECLARE ___errno_location
  WITH ep : val, error : int
  PRE [] PROP () PARAMS () SEP (errno_at ep error)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_at ep error).

Definition semop_spec :=
  DECLARE _semop
  WITH sh : share, sid : int, p : val, batch : list SemOp,
       ep : val, error : int, past : list Attempt
  PRE [ tint, tptr t_sembuf, tulong ]
    PROP (readable_share sh; request_good batch)
    PARAMS (Vint sid; p; Vlong (Int64.repr (Zlength batch)))
    SEP (batch_at sh batch p; errno_at ep error; history past)
  POST [ tint ] EX r : Z, EX e : int,
    PROP (semop_result r) RETURN (Vint (Int.repr r))
    SEP (batch_at sh batch p; errno_at ep e; history (attempt sid batch r e :: past)).

Definition apply_spec :=
  DECLARE _apply
  WITH sh : share, sid : int, p : val, batch : list SemOp,
       ep : val, error : int, past : list Attempt
  PRE [ tint, tptr t_sembuf, tulong ]
    PROP (readable_share sh; request_good batch)
    PARAMS (Vint sid; p; Vlong (Int64.repr (Zlength batch)))
    SEP (batch_at sh batch p; errno_at ep error; history past)
  POST [ tint ] EX r : Z, EX e : int, EX n : nat,
    PROP (final_result r e) RETURN (Vint (Int.repr r))
    SEP (batch_at sh batch p; errno_at ep e; history (after_apply sid batch n r e past)).

Definition one_batch_spec op batch :=
  DECLARE op
  WITH sid : int, ep : val, error : int, past : list Attempt
  PRE [ tint ]
    PROP () PARAMS (Vint sid) SEP (errno_at ep error; history past)
  POST [ tint ] EX r : Z, EX e : int, EX n : nat,
    PROP (final_result r e) RETURN (Vint (Int.repr r))
    SEP (errno_at ep e; history (after_apply sid batch n r e past)).

Definition by_lane_spec op choose_batch :=
  DECLARE op
  WITH sid : int, t : Kind, ep : val, error : int, past : list Attempt
  PRE [ tint, tint ]
    PROP () PARAMS (Vint sid; Vint (Int.repr (lane_number t))) SEP (errno_at ep error; history past)
  POST [ tint ] EX r : Z, EX e : int, EX n : nat,
    PROP (final_result r e) RETURN (Vint (Int.repr r))
    SEP (errno_at ep e; history (after_apply sid (choose_batch t) n r e past)).

Definition publish_spec :=
  DECLARE _ipc_publish
  WITH sid : int, t : Kind, count : Z, ep : val, error : int, past : list Attempt
  PRE [ tint, tint, tuint ]
    PROP (1 <= count <= 8)
    PARAMS (Vint sid; Vint (Int.repr (lane_number t)); Vint (Int.repr count)) SEP (errno_at ep error; history past)
  POST [ tint ] EX r : Z, EX e : int, EX n : nat,
    PROP (final_result r e) RETURN (Vint (Int.repr r))
    SEP (errno_at ep e; history (after_apply sid (publish_batch t count) n r e past)).

Definition lock_spec := one_batch_spec _ipc_lock lock_batch.
Definition unlock_spec := one_batch_spec _ipc_unlock unlock_batch.
Definition begin_put_spec := by_lane_spec _ipc_begin_put begin_put_batch.
Definition begin_get_spec := by_lane_spec _ipc_begin_get begin_get_batch.
Definition finish_get_spec := by_lane_spec _ipc_finish_get finish_get_batch.

Definition Gprog : funspecs :=
  ltac:(with_library prog [errno_location_spec; semop_spec; apply_spec;
    lock_spec; unlock_spec; begin_put_spec; publish_spec; begin_get_spec; finish_get_spec]).

Definition apply_inv sh sid p batch ep past :=
  EX n : nat, EX e : int,
  PROP () LOCAL (temp _semid (Vint sid); temp _changes p; temp _count (Vlong (Int64.repr (Zlength batch))))
  SEP (batch_at sh batch p; errno_at ep e; history (repeat (retried sid batch) n ++ past)).

Definition apply_exit sh sid p batch ep past :=
  EX r : Z, EX n : nat, EX e : int,
  PROP (final_result r e) LOCAL (temp _result (Vint (Int.repr r)))
  SEP (batch_at sh batch p; errno_at ep e; history (after_apply sid batch n r e past)).

Theorem body_apply : semax_body Vprog Gprog f_apply apply_spec.
Proof.
  start_function.
  forward_loop (apply_inv sh sid p batch ep past)
    continue: (EX r : Z, EX n : nat, EX e : int,
      PROP (semop_result r)
      LOCAL (temp _semid (Vint sid); temp _changes p; temp _count (Vlong (Int64.repr (Zlength batch)));
             temp _result (Vint (Int.repr r)))
      SEP (batch_at sh batch p; errno_at ep e; history (after_apply sid batch n r e past)))
    break: (apply_exit sh sid p batch ep past).
  - unfold apply_inv. Exists O error. entailer!. cbn [repeat app]. apply derives_refl.
  - unfold apply_inv. Intros n e.
    forward_call (sh, sid, p, batch, ep, e, repeat (retried sid batch) n ++ past).
    Intros ret. destruct ret as [r err]. Intros. forward. Exists r n err. entailer!. unfold after_apply. apply derives_refl.
  - Intros r n e.
    forward_if (PROP (semop_result r)
      LOCAL (temp _semid (Vint sid); temp _changes p; temp _count (Vlong (Int64.repr (Zlength batch)));
        temp _result (Vint (Int.repr r));
        temp _t'1 (Val.of_bool (Int.eq (Int.repr r) Int.mone && Int.eq e (Int.repr 4))))
      SEP (batch_at sh batch p; errno_at ep e; history (after_apply sid batch n r e past))).
    + forward_call (ep, e). unfold errno_at. forward. forward.
      change (Int.repr r = Int.mone) in H1. rewrite H1, Int.eq_true.
      unfold errno_at. entailer!.
      destruct (Int.eq e (Int.repr 4)); reflexivity.
    + forward. change (Int.repr r <> Int.mone) in H1.
      rewrite (Int.eq_false _ _ H1). entailer!.
    + forward_if.
      * assert (r = -1 /\ e = Int.repr 4) as [-> ->].
        { destruct H0 as [-> | ->]; [discriminate H1 |].
          change (typed_true tint (Val.of_bool (Int.eq e (Int.repr 4)))) in H1.
          pose proof (Int.eq_spec e (Int.repr 4)) as E.
          destruct (Int.eq e (Int.repr 4)); [auto | discriminate H1]. }
        forward. unfold apply_inv. Exists (S n) (Int.repr 4). entailer!.
        unfold after_apply, retried. cbn [repeat]. apply derives_refl.
      * assert (final_result r e).
        { split; [exact H0 | intros ->].
          change (typed_false tint (Val.of_bool (Int.eq e (Int.repr 4)))) in H1.
          pose proof (Int.eq_spec e (Int.repr 4)) as E.
          destruct (Int.eq e (Int.repr 4)); [discriminate H1 | exact E]. }
        forward. unfold apply_exit. Exists r n e. entailer!.
  - unfold apply_exit. Intros r n e. forward. Exists r e n. entailer!.
Qed.

Ltac batch_return ptr batch sid ep error past :=
  forward_call (Tsh, sid, ptr, batch, ep, error, past);
  [ unfold request_good; rewrite Zlength_correct; cbn [lock_batch unlock_batch begin_put_batch publish_batch begin_get_batch finish_get_batch length]; lia | ];
  let ret := fresh "ret" in let r := fresh "r" in let e := fresh "e" in let n := fresh "n" in
  Intros ret; destruct ret as [[r e] n]; Intros;
  forward; Exists r e n; entailer!;
  cbn [batch_at lock_batch unlock_batch begin_put_batch publish_batch begin_get_batch finish_get_batch];
  apply data_at_data_at_.

Theorem body_ipc_lock : semax_body Vprog Gprog f_ipc_lock lock_spec.
Proof. start_function. do 3 forward. batch_return v_change lock_batch sid ep error past. Qed.

Theorem body_ipc_unlock : semax_body Vprog Gprog f_ipc_unlock unlock_spec.
Proof. start_function. do 3 forward. batch_return v_change unlock_batch sid ep error past. Qed.

Definition unused_slot : reptype t_sembuf := (Vundef, (Vundef, Vundef)).

(* Normalize the small initializer after each field write, not after
   expanding nested updates and lookups over an unreduced representation. *)
Ltac normalize_batch_array :=
  try change (default_val (tarray (Tstruct _sembuf noattr) 2))
      with [unused_slot; unused_slot];
  try change (default_val (tarray (Tstruct _sembuf noattr) 3))
      with [unused_slot; unused_slot; unused_slot];
  repeat first
    [ rewrite upd_Znth0
    | rewrite Znth_0_cons
    | rewrite upd_Znth_cons by lia
    | rewrite Znth_pos_cons by lia
    | progress cbn [fst snd unused_slot] ].

Theorem body_ipc_begin_put : semax_body Vprog Gprog f_ipc_begin_put begin_put_spec.
Proof.
  start_function. destruct t; cbv beta iota delta [lane_number]; do 9 (forward; normalize_batch_array).
  - batch_return v_changes (begin_put_batch A) sid ep error past.
  - batch_return v_changes (begin_put_batch B) sid ep error past.
Qed.

Lemma publish_fits_short n : 1 <= n <= 8 -> Int.sign_ext 16 (Int.repr n) = Int.repr n.
Proof.
  intro Bounds.
  assert (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8) by lia.
  intuition subst; reflexivity.
Qed.

Theorem body_ipc_publish : semax_body Vprog Gprog f_ipc_publish publish_spec.
Proof.
  start_function. destruct t; cbv beta iota delta [lane_number]; do 6 (forward; normalize_batch_array).
  - rewrite !publish_fits_short by lia. batch_return v_changes (publish_batch A count) sid ep error past.
  - rewrite !publish_fits_short by lia. batch_return v_changes (publish_batch B count) sid ep error past.
Qed.

Theorem body_ipc_begin_get : semax_body Vprog Gprog f_ipc_begin_get begin_get_spec.
Proof.
  start_function. destruct t; cbv beta iota delta [lane_number]; do 6 (forward; normalize_batch_array).
  - batch_return v_changes (begin_get_batch A) sid ep error past.
  - batch_return v_changes (begin_get_batch B) sid ep error past.
Qed.

Theorem body_ipc_finish_get : semax_body Vprog Gprog f_ipc_finish_get finish_get_spec.
Proof.
  start_function. destruct t; cbv beta iota delta [lane_number]; do 9 (forward; normalize_batch_array).
  - batch_return v_changes (finish_get_batch A) sid ep error past.
  - batch_return v_changes (finish_get_batch B) sid ep error past.
Qed.
