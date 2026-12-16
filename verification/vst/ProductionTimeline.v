From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import Input Observation ProductionCast ProductionDrain ProductionExecution ProductionResults
  ProductionSleepSchedule ProductionWorkerLog.
From SemFlow Require ProductionProgress.
Import ListNotations.
Local Open Scope nat_scope.

Definition Samples := nat -> list Point.
Definition interval (f : Samples) lo hi := flat_map f (seq lo (hi-lo)).
Definition merge (f g : Samples) : Samples := fun t => f t ++ g t.

Lemma interval_split f lo mid hi : lo <= mid <= hi -> interval f lo hi = interval f lo mid ++ interval f mid hi.
Proof.
  intro Range. unfold interval. replace (hi-lo) with ((mid-lo)+(hi-mid)) by lia.
  rewrite seq_app, flat_map_app. replace (lo+(mid-lo)) with mid by lia. reflexivity.
Qed.

Lemma interval_step f lo hi : lo < hi -> interval f lo hi = f lo ++ interval f (S lo) hi.
Proof. intro Range. unfold interval. replace (hi-lo) with (S (hi-S lo)) by lia. reflexivity. Qed.

Lemma interval_members f lo hi e : In e (interval f lo hi) <-> exists t, lo <= t < hi /\ In e (f t).
Proof. unfold interval. rewrite in_flat_map. split; intros (t & T & H); exists t; rewrite ?in_seq in *; split; auto; lia. Qed.

Local Lemma interval_empty f lo hi : (forall t e, In e (f t) -> ~ lo <= t < hi) -> interval f lo hi = [].
Proof.
  intros None. destruct (interval f lo hi) as [|e es] eqn:Eq; [reflexivity|].
  assert (Member : In e (interval f lo hi)) by (rewrite Eq; now left).
  apply interval_members in Member as (t & T & H). contradiction (None t e H T).
Qed.

Local Lemma interval_same f g lo hi : (forall t, lo <= t < hi -> f t = g t) -> interval f lo hi = interval g lo hi.
Proof.
  intro Same. unfold interval. rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros t T.
  apply in_seq in T. apply Same. lia.
Qed.

Definition located run a child (R : nat -> Milestone -> Prop) (f : Samples) lo hi :=
  forall t e, In e (f t) -> lo <= t < hi /\ who e = a /\ pid e = Z.pos child /\
    at_ns e = run_time run t /\ R t (event e).

Theorem schedule_samples run a child R lo hi h : sampled run a child R lo hi h ->
  lo <= hi /\ exists f, located run a child R f lo hi /\ interval f lo hi = h /\ forall t, length (f t) <= 1.
Proof.
  induction 1 as [lo hi Range|lo hi t op rest Early At Tail [Late [f [Located [Eq One]]]]].
  - split; [exact Range|]. exists (fun _ => []). split; [intros t e H; contradiction|].
    split; [apply interval_empty; intros t e H; contradiction|intro t; exact (Nat.le_0_l _)].
  - set (e := stamp a (Z.pos child) (run_time run t) op).
    set (g := fun j => if Nat.eq_dec j t then [e] else f j).
    split; [lia|]. exists g. split.
    + intros j p H. unfold g in H. destruct (Nat.eq_dec j t) as [->|Other].
      * destruct H as [<-|[]]. split; [lia|]. exact (conj eq_refl (conj eq_refl (conj eq_refl At))).
      * destruct (Located j p H) as (T & Rest). split; [lia|exact Rest].
    + split.
      2: { intro j. unfold g. destruct (Nat.eq_dec j t); [reflexivity|apply One]. }
      rewrite (interval_split g lo t hi ltac:(lia)), (interval_step g t hi ltac:(lia)).
      rewrite (interval_empty g lo t).
      2: { intros j p H. unfold g in H. destruct (Nat.eq_dec j t); [lia|].
           pose proof (proj1 (Located j p H)). lia. }
      rewrite (interval_same g f (S t) hi), Eq.
      * unfold g. destruct (Nat.eq_dec t t); [reflexivity|contradiction].
      * intros j Range. unfold g. destruct (Nat.eq_dec j t); [lia|reflexivity].
Qed.

Lemma filter_interval f lo hi a : track (interval f lo hi) a = interval (fun t => track (f t) a) lo hi.
Proof.
  unfold track, interval. induction (seq lo (hi-lo)) as [|t ts IH]; [reflexivity|].
  cbn [flat_map]. now rewrite filter_app, IH.
Qed.

Local Lemma track_yes h a : (forall e, In e h -> who e = a) -> track h a = h.
Proof.
  intro Same. unfold track. induction h as [|e es IH]; [reflexivity|]. cbn [filter].
  rewrite (Same e (or_introl eq_refl)), IH by (intros p P; exact (Same p (or_intror P))).
  unfold actor_key_eqb. now rewrite String.eqb_refl.
Qed.

Local Lemma track_no h a : (forall e, In e h -> actor_name (who e) <> actor_name a) -> track h a = [].
Proof.
  intro Diff. unfold track. induction h as [|e es IH]; [reflexivity|]. cbn [filter].
  unfold actor_key_eqb at 1. rewrite (proj2 (String.eqb_neq _ _) (Diff e (or_introl eq_refl))).
  apply IH. intros p P. exact (Diff p (or_intror P)).
Qed.

Definition annotated run key (R : positive -> nat -> Milestone -> Prop) ids (f : Samples) lo hi :=
  forall t e, In e (f t) -> lo <= t < hi /\ at_ns e = run_time run t /\
    exists child, In child ids /\ who e = key child /\ pid e = Z.pos child /\ R child t (event e).

Theorem merge_samples run key R ids lo hi (P : positive -> list Point -> Prop) : NoDup (map (fun p => actor_name (key p)) ids) ->
  (forall p, In p ids -> exists h, sampled run (key p) p (R p) lo hi h /\ P p h) ->
  exists f, annotated run key R ids f lo hi /\ (forall t, NoDup (map who (f t))) /\
    forall p, In p ids -> P p (track (interval f lo hi) (key p)).
Proof.
  induction ids as [|p ids IH]; intros Unique Logs.
  - exists (fun _ => []). split; [intros t e H; contradiction|]. split; [intro t; constructor|intros p H; contradiction].
  - inversion Unique as [|? ? Fresh Rest]; subst.
    destruct (IH Rest (fun q H => Logs q (or_intror H))) as (g & Others & Distinct & Scripts).
    destruct (Logs p (or_introl eq_refl)) as (h & Local & History).
    destruct (schedule_samples _ _ _ _ _ _ _ Local) as (_ & f & Here & Eq & One).
    assert (Apart : forall q, In q ids -> actor_name (key q) <> actor_name (key p)).
    { intros q InQ Same. apply Fresh. apply in_map_iff. exists q. now split. }
    exists (merge f g). split.
    + intros t e Member. apply in_app_iff in Member as [F|G].
      * destruct (Here t e F) as (Bounds & A & Pid & Clock & PointAt).
        split; [exact Bounds|]. split; [exact Clock|]. exists p. exact (conj (or_introl eq_refl) (conj A (conj Pid PointAt))).
      * destruct (Others t e G) as (Bounds & Clock & q & InQ & Event).
        split; [exact Bounds|]. split; [exact Clock|]. exists q. exact (conj (or_intror InQ) Event).
    + split.
      1: { intro t. unfold merge. rewrite map_app. apply NoDup_app.
           - specialize (One t). destruct (f t) as [|e [|p2 es]]; cbn [length] in One;
               [constructor|constructor; [intro H; contradiction|constructor]|lia].
           - exact (Distinct t).
           - intros a F G. apply in_map_iff in F as (e & <- & F). apply in_map_iff in G as (x & Same & G).
             destruct (Others t x G) as (_ & _ & q & InQ & A & _).
             rewrite (proj1 (proj2 (Here t e F))), A in Same. apply (Apart q InQ). now rewrite Same. }
      intros q [<-|InQ].
      * rewrite filter_interval. replace (interval _ lo hi) with h; [exact History|].
        rewrite <- Eq. apply interval_same. intros t T. unfold merge, track. rewrite filter_app.
        fold (track (f t) (key p)) (track (g t) (key p)). rewrite track_yes, track_no, app_nil_r; [reflexivity| |].
        -- intros e G. destruct (Others t e G) as (_ & _ & q & InQ & -> & _). exact (Apart q InQ).
        -- intros e F. exact (proj1 (proj2 (Here t e F))).
      * specialize (Scripts q InQ). rewrite filter_interval in Scripts |- *.
        assert (Same : forall t, track (merge f g t) (key q) = track (g t) (key q)).
        { intro t. unfold merge, track. rewrite filter_app. fold (track (f t) (key q)).
          rewrite track_no; [reflexivity|]. intros e F. rewrite (proj1 (proj2 (Here t e F))).
          exact (not_eq_sym (Apart q InQ)). }
        rewrite (interval_same _ _ lo hi (fun t _ => Same t)). exact Scripts.
Qed.

Local Lemma prepend_time h rest time : (forall e, In e h -> at_ns e = time) ->
  (forall e, In e rest -> (time <= at_ns e)%Z) -> ordered_times rest -> ordered_times (h ++ rest).
Proof.
  intros Here Later Tail. induction h as [|e es IH]; [exact Tail|].
  cbn [app]. specialize (IH (fun p H => Here p (or_intror H))).
  destruct (es ++ rest) as [|p ps] eqn:Eq; [constructor|]. apply NextTime; [|exact IH].
  rewrite (Here e (or_introl eq_refl)). assert (H : In p (es ++ rest)) by (rewrite Eq; now left).
  apply in_app_iff in H as [H|H]; [rewrite (Here p (or_intror H)); lia|exact (Later p H)].
Qed.

Theorem interval_ordered program ext call run key R ids f lo hi : execution program ext call run ->
  annotated run key R ids f lo hi -> ordered_times (interval f lo hi).
Proof.
  intros Exec Source. unfold interval. generalize (hi-lo). clear -Exec Source.
  assert (Clock : forall t e, In e (f t) -> at_ns e = run_time run t) by
    (intros t e H; exact (proj1 (proj2 (Source t e H)))).
  clear Source. intro n. revert lo. induction n as [|n IH]; intro lo; [constructor|].
  cbn [seq flat_map]. apply (prepend_time _ _ (run_time run lo)); [apply Clock| |apply IH].
  intros e InE. apply in_flat_map in InE as (t & T & H). apply in_seq in T.
  rewrite (Clock _ _ H). exact (ProductionProgress.execution_clock_monotone _ _ _ _ lo t Exec ltac:(lia)).
Qed.
