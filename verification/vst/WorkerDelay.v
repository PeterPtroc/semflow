From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_extspec.
From SemFlow Require Import WorkerClight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_timespec := Tstruct _timespec noattr.
Definition clock_ns (time : Z) := has_ext time.
Definition errno_cell ep e := data_at Tsh tint (Vint e) ep.
Definition ts_repr s ns : reptype t_timespec := (Vlong (Int64.repr s), Vlong (Int64.repr ns)).
Definition ts_norm s ns := 0 <= s <= Int64.max_signed /\ 0 <= ns < 1000000000.
Definition ts_duration s ns := 1000000000 * s + ns.
Definition ns_ms ms := 1000000 * ms.

Definition sleep_call r e s ns s' ns' start stop :=
  start <= stop /\ (r = 0 \/ r = -1) /\
  (r = 0 -> ts_duration s ns <= stop - start) /\
  (r = -1 -> e = Int.repr 4 -> ts_norm s' ns' /\ ts_duration s ns <= stop - start + ts_duration s' ns').

Definition nanosleep_spec :=
  DECLARE _nanosleep
  WITH ptr : val, s : Z, ns : Z, ep : val, e : int, now : Z
  PRE [ tptr t_timespec, tptr t_timespec ]
    PROP (ts_norm s ns) PARAMS (ptr; ptr)
    SEP (data_at Tsh t_timespec (ts_repr s ns) ptr; errno_cell ep e; clock_ns now)
  POST [ tint ] EX r : Z, EX err : int, EX s' : Z, EX ns' : Z, EX later : Z,
    PROP (sleep_call r err s ns s' ns' now later) RETURN (Vint (Int.repr r))
    SEP (data_at Tsh t_timespec (ts_repr s' ns') ptr; errno_cell ep err; clock_ns later).

Definition errno_location_spec :=
  DECLARE ___errno_location
  WITH ep : val, e : int
  PRE [] PROP () PARAMS () SEP (errno_cell ep e)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_cell ep e).

Definition delay_result ms start now r e :=
  start <= now /\ (r = 0 /\ ns_ms ms <= now - start \/ r = -1 /\ e <> Int.repr 4).
Definition delay_spec :=
  DECLARE _delay_ms
  WITH ms : Z, ep : val, e : int, start : Z
  PRE [ tint ] PROP (0 <= ms <= 3000) PARAMS (Vint (Int.repr ms))
    SEP (errno_cell ep e; clock_ns start)
  POST [ tint ] EX r : Z, EX err : int, EX now : Z,
    PROP (delay_result ms start now r err) RETURN (Vint (Int.repr r))
    SEP (errno_cell ep err; clock_ns now).

Definition Gprog : funspecs := ltac:(with_library prog [nanosleep_spec; errno_location_spec; delay_spec]).

Lemma convert_delay ms : 0 <= ms <= 3000 ->
  ts_norm (ms / 1000) ((ms mod 1000) * 1000000) /\
  ts_duration (ms / 1000) ((ms mod 1000) * 1000000) = ns_ms ms.
Proof.
  intro H. pose proof (Z.div_mod ms 1000 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound ms 1000 ltac:(lia)) as R.
  unfold ts_norm, ts_duration, ns_ms. split; [split; rep_lia | lia].
Qed.

Definition delay_loop ptr ep ms start :=
  EX s : Z, EX ns : Z, EX now : Z, EX e : int,
  PROP (ts_norm s ns; start <= now; ns_ms ms <= now - start + ts_duration s ns)
  LOCAL (lvar _remaining t_timespec ptr)
  SEP (data_at Tsh t_timespec (ts_repr s ns) ptr; errno_cell ep e; clock_ns now).
Definition delay_exit ptr ep ms start :=
  EX s : Z, EX ns : Z, EX now : Z, EX e : int,
  PROP (start <= now; ns_ms ms <= now - start)
  LOCAL (lvar _remaining t_timespec ptr)
  SEP (data_at Tsh t_timespec (ts_repr s ns) ptr; errno_cell ep e; clock_ns now).

Theorem body_delay_ms : semax_body Vprog Gprog f_delay_ms delay_spec.
Proof.
  start_function.
  forward_if.
  - subst ms. forward. Exists 0 e start. unfold delay_result, ns_ms. entailer!.
  - forward. { entailer!. match goal with Hbad : _ /\ Int.repr 1000 = Int.mone |- _ =>
        destruct Hbad as [_ Bad]; vm_compute in Bad; discriminate Bad end. }
    forward. { entailer!. try match goal with Hbad : _ /\ Int.repr 1000 = Int.mone |- _ =>
        destruct Hbad as [_ Bad]; vm_compute in Bad; discriminate Bad end. }
    unfold Int.divs, Int.mods.
    pose proof (Z.div_mod ms 1000 ltac:(lia)).
    pose proof (Z.mod_pos_bound ms 1000 ltac:(lia)).
    rewrite !(Int.signed_repr ms) by rep_lia.
    change (Int.signed (Int.repr 1000)) with 1000.
    rewrite Z.quot_div_nonneg, Z.rem_mod_nonneg by lia.
    rewrite !Int.signed_repr by rep_lia.
    rewrite mul64_repr.
    forward_loop (delay_loop v_remaining ep ms start) break: (delay_exit v_remaining ep ms start).
    + unfold delay_loop. Exists (ms / 1000) (ms mod 1000 * 1000000) start e.
      destruct (convert_delay ms H) as [Valid Duration].
      entailer!; rewrite Duration; lia.
    + unfold delay_loop. Intros s ns now error.
      forward_call (v_remaining, s, ns, ep, error, now).
      Intros ret. destruct ret as [[[[r err] s'] ns'] later]. Intros.
      cbn [fst snd] in *.
      match goal with S : sleep_call r err s ns s' ns' now later |- _ =>
        destruct S as (Monotone & Code & Slept & Remaining) end.
      forward_if.
      * assert (r = -1) as InterruptedOrFailed.
        { destruct Code as [-> | ->]; [|reflexivity].
          exfalso. match goal with Bad : Int.repr 0 = Int.neg (Int.repr 1) |- _ =>
            vm_compute in Bad; discriminate Bad end. }
        forward_call (ep, err).
        unfold errno_cell. forward.
        fold (errno_cell ep err).
        forward_if.
        -- forward. Exists (-1) err later. unfold delay_result. entailer!.
        -- forward. unfold delay_loop. Exists s' ns' later err.
           destruct (Remaining InterruptedOrFailed ltac:(assumption)) as [Valid Budget].
           entailer!; lia.
      * assert (r = 0) as Success.
        { destruct Code as [-> | ->]; [reflexivity | exfalso; intuition congruence]. }
        forward. unfold delay_exit. Exists s' ns' later err.
        specialize (Slept Success). entailer!; lia.
    + unfold delay_exit. Intros s ns now err. forward. Exists 0 err now.
      unfold delay_result. entailer!.
Qed.
