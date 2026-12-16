From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import Input Observation ProductionDrain ProductionResults.
Import ListNotations.
Local Open Scope Z_scope.

(* waitpid consumes the child before the parent's REAP record is made.
   Place the visible milestone at the publication of that record. *)
Definition report_time time e := match event e with
  | Reaped status => stamp (who e) (pid e) time (Reaped status)
  | _ => e end.

Definition script rs a p piece := let d := effective_delay rs a in
  exists birth h, piece = stamp a p birth Spawn :: h /\
  match role a with
  | Produces => producer_history a p d (birth + nanos (startup_ms d)) (tasks_for (kind a) (ordinal a) rs) h
  | Consumes => consumer_history a p d (birth + nanos (startup_ms d)) h
  end.

Lemma report_script time rs a p piece : script rs a p piece -> script rs a p (map (report_time time) piece).
Proof.
  intros (birth & h & -> & Life). exists birth, (map (report_time time) h). split; [reflexivity|].
  destruct (role a); induction Life; cbn [map report_time stamp event who pid]; econstructor; eassumption.
Qed.

Definition cast_pid (ids : list positive) (key : positive -> ActorKey) a :=
  match find (fun child => actor_key_eqb (key child) a) ids with Some child => Z.pos child | None => 0 end.

Theorem cast_lookup bytes conf rs ids key a : valid_input bytes conf rs ->
  map key ids = roster conf -> actor_exists conf a ->
  exists child, In child ids /\ key child = a /\ cast_pid ids key a = Z.pos child.
Proof.
  intros Valid Table Member. unfold cast_pid.
  destruct (find (fun child => actor_key_eqb (key child) a) ids) as [child|] eqn:Found.
  - apply find_some in Found as (InIds & Match). exists child. split; [exact InIds|]. split; [|reflexivity].
    apply (name_unique _ _ _ Valid); [apply roster_spec; rewrite <- Table; now apply in_map|exact Member|].
    now apply String.eqb_eq.
  - apply roster_spec in Member. rewrite <- Table in Member. apply in_map_iff in Member as (child & <- & InIds).
    pose proof (find_none _ _ Found child InIds) as Bad. unfold actor_key_eqb in Bad. rewrite String.eqb_refl in Bad.
    discriminate Bad.
Qed.

Theorem cast_of_workers bytes conf rs ids key events : valid_input bytes conf rs ->
  map key ids = roster conf -> (forall e, In e events -> exists child, In child ids /\ who e = key child) ->
  (forall child, In child ids -> script rs (key child) (Z.pos child) (track events (key child))) ->
  cast_history conf rs events (cast_pid ids key).
Proof.
  intros Valid Table Known Workers. split.
  - intros e H. destruct (Known e H) as (child & Member & ->). apply roster_spec. rewrite <- Table. now apply in_map.
  - split.
    + intros a Member. destruct (cast_lookup _ _ _ _ _ _ Valid Table Member) as (child & InIds & <- & ->).
      split; [lia|exact (Workers _ InIds)].
    + intros a b A B Eq. destruct (cast_lookup _ _ _ _ _ _ Valid Table A) as (p & _ & P & X).
      destruct (cast_lookup _ _ _ _ _ _ Valid Table B) as (q & _ & Q & Y). congruence.
Qed.
