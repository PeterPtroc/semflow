From Coq Require Import List ZArith Lia.
From SemFlow Require Import Protocol Safety Liveness.
Import ListNotations.
Local Open Scope Z_scope.

Lemma split_or_forall {T : Type} (P : T -> Prop) (dec : forall x, {P x} + {~ P x}) xs :
  Forall P xs \/ exists pre x tail, xs = pre ++ x :: tail /\ ~ P x.
Proof.
  induction xs as [|x tail IH]; [left; constructor |].
  destruct (dec x) as [Hx|Hx].
  - destruct IH as [H|[pre [y [after [E H]]]]].
    + left; now constructor.
    + right; exists (x :: pre), y, after; split; [now rewrite E | exact H].
  - right; now exists [], x, tail.
Qed.

Lemma tally_forall_zero {T : Type} (f : T -> Z) (P : T -> Prop) xs :
  (forall x, P x -> f x = 0) -> Forall P xs -> tally f xs = 0.
Proof. intros H F; apply tally_zero; rewrite Forall_forall in F; auto. Qed.

Section Progress.
Context {Job : Type}.

Definition select_quota t m := match t with A => quota_a m | B => quota_b m end.
Definition select_ready t m := match t with A => ready_a m | B => ready_b m end.
Definition guard (t : Kind) m (a : @Action Job) : Prop :=
  match a with
  | PutAcquire _ => mutex m = 1 /\ 0 < empty m /\ 0 < select_quota t m
  | GetAcquire _ => mutex m = 1 /\ 0 < select_ready t m
  | CloseAcquire | Done _ _ | ProducerReap _ | ConsumerReap _ => mutex m = 1
  | _ => True
  end.
Definition enabled (s : @State Job) := exists t a s', Step s t a s'.

Lemma enable_step t m a : nonnegative m -> guard t m a ->
  (needs_log_lock a -> mutex m = 1) /\ nonnegative (apply_batch t a m).
Proof.
  unfold guard, needs_log_lock, apply_batch, lock_delta, slot_delta, ready_delta, nonnegative.
  destruct t, a; cbn [effect fst snd select_quota select_ready mutex empty quota_a quota_b ready_a ready_b];
    intros; repeat split; lia.
Qed.

Lemma enable_local (s : @State Job) t a l : nonnegative (permits s) ->
  LocalStep (select t s) a l -> guard t (permits s) a -> enabled s.
Proof.
  intros N L G. destruct (enable_step _ _ _ N G) as [G' N'].
  do 3 eexists. exact (Advance _ _ _ _ L G' N').
Qed.

Definition p_free (p : @Producer Job) : Prop :=
  match p with PReserved _ _ _ | PStored _ _ => False | _ => True end.
Definition c_free (c : @Consumer Job) : Prop :=
  match c with CReserved | CTaken _ | CExitPermit => False | _ => True end.
Lemma p_free_dec (p : @Producer Job) : {p_free p} + {~ p_free p}.
Proof. destruct p; cbn [p_free]; tauto. Defined.
Lemma c_free_dec (c : @Consumer Job) : {c_free c} + {~ c_free c}.
Proof. destruct c; cbn [c_free]; tauto. Defined.

Ltac tally_nonneg := apply tally_nonnegative;
  intros []; cbn [p_reserved p_stored c_reserved c_taken c_exiting c_burned]; lia.

Lemma free_tallies (l : @Lane Job) : owners l = 0 ->
  tally p_reserved (ps l) = 0 /\ tally p_stored (ps l) = 0 /\
  tally c_reserved (cs l) = 0 /\ tally c_taken (cs l) = 0 /\
  tally c_exiting (cs l) = 0 /\ parent_lock (closure l) = 0.
Proof.
  unfold owners.
  assert (0 <= tally p_reserved (ps l)) by tally_nonneg.
  assert (0 <= tally p_stored (ps l)) by tally_nonneg.
  assert (0 <= tally c_reserved (cs l)) by tally_nonneg.
  assert (0 <= tally c_taken (cs l)) by tally_nonneg.
  assert (0 <= tally c_exiting (cs l)) by tally_nonneg.
  destruct (closure l); cbn [parent_lock]; intros; repeat split; lia.
Qed.

Ltac worker_step pre tail := first
  [ apply (LPutAcquire pre tail) | apply (LPutCommit pre tail) | apply (LPutPublish pre tail)
  | apply (LProducerExit pre tail) | apply (LProducerReap pre tail)
  | apply (LGetAcquire pre tail) | apply (LGetCommit pre tail) | apply (LGetRelease pre tail)
  | apply (LDone pre tail) | apply (LExitCommit pre tail)
  | apply (LConsumerExit pre tail) | apply (LConsumerReap pre tail) ].

Lemma locked_progress (l : @Lane Job) : 0 < owners l -> 0 <= ready l ->
  exists a l', LocalStep l a l' /\ (forall t m, guard t m a).
Proof.
  intros M R. destruct l as [p c f q put_log get_log completed].
  destruct f; try solve [do 2 eexists; split; [constructor | intros; exact I]].
  all: (destruct (split_or_forall p_free p_free_dec p) as [P|[pre [actor [tail [-> P]]]]];
       [|destruct actor; cbn [p_free] in P; try contradiction;
         (do 2 eexists; split; [worker_step pre tail | intros; exact I])]).
  all: destruct (split_or_forall c_free c_free_dec c) as [C|[pre [actor [tail [-> C]]]]].
  all: try solve [exfalso; unfold owners in M; cbn [ps cs closure parent_lock] in M;
                  assert (tally p_reserved p = 0) by (apply (tally_forall_zero _ p_free); [intros []; easy | exact P]);
                  assert (tally p_stored p = 0) by (apply (tally_forall_zero _ p_free); [intros []; easy | exact P]);
                  assert (tally c_reserved c = 0) by (apply (tally_forall_zero _ c_free); [intros []; easy | exact C]);
                  assert (tally c_taken c = 0) by (apply (tally_forall_zero _ c_free); [intros []; easy | exact C]);
                  assert (tally c_exiting c = 0) by (apply (tally_forall_zero _ c_free); [intros []; easy | exact C]); lia].
  all: destruct actor; cbn [c_free] in C; try contradiction;
       try solve [do 2 eexists; split; [worker_step pre tail | intros; exact I]].
  all: destruct q as [|j q]; try solve [do 2 eexists; split; [worker_step pre tail | intros; exact I]].
  unfold ready, issued in R; cbn [queue ps cs closure length] in R.
  rewrite (tally_app c_reserved) in R; cbn [tally c_reserved] in R.
  assert (0 <= tally c_reserved pre) by tally_nonneg.
  assert (0 <= tally c_reserved tail) by tally_nonneg.
  assert (0 <= tally p_stored p) by tally_nonneg.
  assert (0 <= tally c_burned (pre ++ CReserved :: tail)) by tally_nonneg.
  lia.
Qed.

Definition p_quiet (p : @Producer Job) : Prop :=
  match p with PWait _ (_ :: _) | PReaped _ => True | _ => False end.
Definition c_quiet (c : @Consumer Job) : Prop :=
  match c with CWait | CReaped => True | _ => False end.
Lemma p_quiet_dec (p : @Producer Job) : {p_quiet p} + {~ p_quiet p}.
Proof. destruct p; try destruct todo; cbn [p_quiet]; tauto. Defined.
Lemma c_quiet_dec (c : @Consumer Job) : {c_quiet c} + {~ c_quiet c}.
Proof. destruct c; cbn [c_quiet]; tauto. Defined.
Lemma p_reaped_dec (p : @Producer Job) : {reaped_p p} + {~ reaped_p p}.
Proof. destruct p; cbn [reaped_p]; tauto. Defined.
Lemma c_reaped_dec (c : @Consumer Job) : {reaped_c c} + {~ reaped_c c}.
Proof. destruct c; cbn [reaped_c]; tauto. Defined.

Definition can_without_space (l : @Lane Job) (a : @Action Job) : Prop :=
  match a with PutAcquire _ => False | GetAcquire _ => 0 < ready l | _ => True end.
Definition can_put (l : @Lane Job) := exists i l', LocalStep l (PutAcquire i) l'.
Definition can_advance (l : @Lane Job) := exists a l', LocalStep l a l' /\ can_without_space l a.

Lemma published_has_ready (l : @Lane Job) pre tail : owners l = 0 -> closure l = Published ->
  cs l = pre ++ CWait :: tail -> 0 < ready l.
Proof.
  intros M F C; destruct (free_tallies l M) as [_ [P [R _]]].
  unfold ready, issued; rewrite F, P, R, C, tally_app, length_app.
  cbn [length tally c_burned]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ.
  pose proof (tally_ones c_burned pre ltac:(intros []; cbn [c_burned]; lia)).
  pose proof (tally_ones c_burned tail ltac:(intros []; cbn [c_burned]; lia)). lia.
Qed.

Lemma free_lane_options (l : @Lane Job) : owners l = 0 -> closure_safe l -> cs l <> [] ->
  can_advance l \/ (queue l = [] /\ (finished_lane l \/ can_put l)).
Proof.
  intros M Safe Has. destruct (free_tallies l M) as [PR [PS [CR [CT [CE CL]]]]].
  destruct l as [p c f q put_log get_log completed].
  cbn [ps cs closure queue] in *.
  destruct (split_or_forall p_quiet p_quiet_dec p) as [P|[pre [actor [tail [-> P]]]]].
  2: { destruct actor; try destruct todo; cbn [p_quiet] in P; try contradiction;
       try solve [left; do 2 eexists; split; [worker_step pre tail | exact I]];
       repeat rewrite tally_app in *; cbn [tally p_reserved p_stored] in *;
       assert (0 <= tally p_reserved pre) by tally_nonneg;
       assert (0 <= tally p_reserved tail) by tally_nonneg;
       assert (0 <= tally p_stored pre) by tally_nonneg;
       assert (0 <= tally p_stored tail) by tally_nonneg; lia. }
  destruct (split_or_forall c_quiet c_quiet_dec c) as [C|[pre [actor [tail [-> C]]]]].
  2: { destruct actor; cbn [c_quiet] in C; try contradiction;
       try solve [left; do 2 eexists; split; [worker_step pre tail | exact I]];
       repeat rewrite tally_app in *; cbn [tally c_reserved c_taken c_exiting] in *;
       assert (0 <= tally c_reserved pre) by tally_nonneg;
       assert (0 <= tally c_reserved tail) by tally_nonneg;
       assert (0 <= tally c_taken pre) by tally_nonneg;
       assert (0 <= tally c_taken tail) by tally_nonneg;
       assert (0 <= tally c_exiting pre) by tally_nonneg;
       assert (0 <= tally c_exiting tail) by tally_nonneg; lia. }
  destruct q as [|j q].
  - destruct (split_or_forall reaped_p p_reaped_dec p) as [P'|[pre [actor [tail [-> P']]]]].
    2: { apply Forall_app in P as [_ H]; inversion H as [|? ? Ha ?].
         destruct actor; try destruct todo; cbn [p_quiet reaped_p] in *; try contradiction.
         right; split; [reflexivity | right]. do 2 eexists. worker_step pre tail. }
    destruct f; cbn [parent_lock] in CL; try lia.
    + left. do 2 eexists. split; [now constructor | exact I].
    + destruct (split_or_forall reaped_c c_reaped_dec c) as [C'|[pre [actor [tail [-> C']]]]].
      * right. split; [reflexivity | left]. repeat split; auto.
      * apply Forall_app in C as [_ H]; inversion H as [|? ? Ha ?].
        destruct actor; cbn [c_quiet reaped_c] in *; try contradiction.
        left; do 2 eexists; split; [worker_step pre tail |].
        eapply published_has_ready; [exact M | reflexivity | reflexivity].
  - destruct (split_or_forall reaped_c c_reaped_dec c) as [C'|[pre [actor [tail [-> C']]]]].
    + exfalso. destruct c as [|actor tail]; [contradiction |].
      inversion C' as [|? ? HC ?]; destruct actor; try contradiction.
      destruct Safe as [_ E]; unfold burns in E; cbn [cs tally c_burned] in E.
      assert (0 <= tally c_burned tail) by tally_nonneg.
      assert (One : 0 < 1 + tally c_burned tail) by lia.
      destruct (E One) as [_ Contra]. discriminate.
    + apply Forall_app in C as [_ H]; inversion H as [|? ? Ha ?].
      destruct actor; cbn [c_quiet reaped_c] in *; try contradiction.
      left; do 2 eexists; split; [worker_step pre tail |].
      unfold can_without_space, ready, issued; cbn [queue ps cs closure length].
      rewrite PS, CR, Nat2Z.inj_succ.
      assert (T : tally c_burned (pre ++ CWait :: tail) = 0).
      { assert (0 <= tally c_burned (pre ++ CWait :: tail)) by tally_nonneg.
        destruct Safe as [_ E]; unfold burns in E; cbn [cs queue] in E.
        assert (NB : ~ 0 < tally c_burned (pre ++ CWait :: tail)).
        { intros Hburn. destruct (E Hburn) as [_ Contra]. discriminate. } lia. }
      rewrite T. destruct f; lia.
Qed.

Lemma get_account k (s : @State Job) t : accounts k s ->
  select_ready t (permits s) = ready (select t s) /\
  select_quota t (permits s) = k - 1 - used_slots (select t s).
Proof. intro H; unfold accounts in H; rewrite H; destruct t; split; reflexivity. Qed.

Lemma idle_candidate k (s : @State Job) t : accounts k s -> nonnegative (permits s) ->
  mutex (permits s) = 1 -> can_advance (select t s) -> enabled s.
Proof.
  intros H N M [a [l [S G]]].
  eapply enable_local; [exact N | exact S |].
  destruct (get_account k s t H) as [R _].
  destruct a; cbn [can_without_space guard] in *; try contradiction; auto.
  now rewrite R.
Qed.

Lemma idle_empty_slots (l : @Lane Job) : owners l = 0 -> queue l = [] -> used_slots l = 0.
Proof. intros M E; destruct (free_tallies l M) as [PR [_ [_ [CT _]]]]. unfold used_slots; rewrite PR, CT, E; reflexivity. Qed.

Lemma idle_put k (s : @State Job) t : 2 <= k -> accounts k s -> nonnegative (permits s) ->
  mutex (permits s) = 1 -> used_slots (lane_a s) = 0 -> used_slots (lane_b s) = 0 ->
  can_put (select t s) -> enabled s.
Proof.
  intros K H N M EA EB [i [l S]].
  eapply enable_local; [exact N | exact S |].
  split; [exact M |].
  unfold accounts in H. rewrite H; destruct t; cbn [empty select_quota quota_a quota_b]; rewrite EA, EB; lia.
Qed.

Theorem no_nonterminal_deadlock k (s : @State Job) : 2 <= k -> accounts k s ->
  nonnegative (permits s) -> closure_safe (lane_a s) -> closure_safe (lane_b s) ->
  cs (lane_a s) <> [] -> cs (lane_b s) <> [] -> terminal s \/ enabled s.
Proof.
  intros K Acc N SA SB CA CB.
  pose proof (mutual_exclusion k s Acc N) as [[M0 M1] M].
  pose proof (owners_nonnegative (lane_a s)) as OA.
  pose proof (owners_nonnegative (lane_b s)) as OB.
  assert (Test : mutex (permits s) = 1 \/ 0 < owners (lane_a s) \/ 0 < owners (lane_b s)) by lia.
  destruct Test as [Free|[Ahold|Bhold]].
  - assert (ZA : owners (lane_a s) = 0) by lia.
    assert (ZB : owners (lane_b s) = 0) by lia.
    destruct (free_lane_options _ ZA SA CA) as [PA|[EA PA]].
    + right; exact (idle_candidate k s A Acc N Free PA).
    + destruct (free_lane_options _ ZB SB CB) as [PB|[EB PB]].
      * right; exact (idle_candidate k s B Acc N Free PB).
      * pose proof (idle_empty_slots _ ZA EA) as UA.
        pose proof (idle_empty_slots _ ZB EB) as UB.
        destruct PA as [FA|PA], PB as [FB|PB]; try (left; split; assumption); right.
        -- exact (idle_put k s B K Acc N Free UA UB PB).
        -- exact (idle_put k s A K Acc N Free UA UB PA).
        -- exact (idle_put k s A K Acc N Free UA UB PA).
  - destruct (get_account k s A Acc) as [R _].
    unfold nonnegative in N. assert (0 <= ready (lane_a s)) by (change (ready_a (permits s) = ready (lane_a s)) in R; lia).
    destruct (locked_progress _ Ahold H) as [a [l [L G]]].
    right; exact (enable_local s A a l N L (G A _)).
  - destruct (get_account k s B Acc) as [R _].
    unfold nonnegative in N. assert (0 <= ready (lane_b s)) by (change (ready_b (permits s) = ready (lane_b s)) in R; lia).
    destruct (locked_progress _ Bhold H) as [a [l [L G]]].
    right; exact (enable_local s B a l N L (G B _)).
Qed.

End Progress.
