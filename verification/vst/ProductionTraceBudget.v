From Coq Require Import Lia List ZArith.
From SemFlow Require Import Protocol Input Observation.
From SemFlow Require TraceRecordProof.

Import ListNotations.
Local Open Scope Z_scope.

(* The next request in a consumer loop is paid for by the task just
   finished. Its initial request is paid for by the consumer itself. *)
Inductive Charge :=
| Asked (j : Task) | PutRow (j : Task) | Got (j : Task) | DoneRow (j : Task) | Again (j : Task)
| FirstGet (a : ActorKey) | Report (a : ActorKey).

Definition task_rows j := [Asked j; PutRow j; Got j; DoneRow j; Again j].
Definition members conf r t := map (fun n => actor_key r t (Z.of_nat n))
  (seq 1 (Z.to_nat (group_size conf r t))).
Definition team conf r := members conf r A ++ members conf r B.
Definition credits conf rs := flat_map task_rows (tasks rs) ++ map Report (team conf Produces) ++
  map Report (team conf Consumes) ++ map FirstGet (team conf Consumes).

Lemma team_member conf a : actor_exists conf a -> In a (team conf (role a)).
Proof.
  destruct a as [r t n]. unfold actor_exists, team, members. cbn [ordinal role kind].
  intro Range. apply in_or_app. destruct t; [left|right]. all: apply in_map_iff;
    exists (Z.to_nat n); split; [now rewrite Z2Nat.id by lia|apply in_seq; lia].
Qed.

Local Lemma team_size conf r : length (team conf r) =
  (Z.to_nat (group_size conf r A) + Z.to_nat (group_size conf r B))%nat.
Proof. unfold team, members. now rewrite app_length, !map_length, !length_seq. Qed.

Theorem credit_bound bytes conf rs : valid_input bytes conf rs ->
  Z.of_nat (length (credits conf rs)) <= TraceRecordProof.trace_cap.
Proof.
  intro Valid. destruct (valid_input_bounds _ _ _ Valid) as (_ & Pa & Pb & Ca & Cb & Size & _).
  assert (Rows : forall js, length (flat_map task_rows js) = (5 * length js)%nat).
  { induction js as [|j rest IH]; [reflexivity|]. cbn [flat_map]. rewrite app_length, IH.
    change (5 + 5 * length rest = 5 * S (length rest))%nat. lia. }
  unfold credits. rewrite !app_length, !map_length, Rows.
  pose proof (course_trace_capacity _ (length (team conf Produces)) (length (team conf Consumes)) Size
    ltac:(rewrite team_size; cbn [group_size]; lia) ltac:(rewrite team_size; cbn [group_size]; lia)) as Limit.
  unfold event_count in Limit. unfold TraceRecordProof.trace_cap. lia.
Qed.

(* Only milestones which generate a CSV row can consume a charge. *)
Inductive charged conf rs : ActorKey -> Milestone -> Charge -> Prop :=
| charge_request a j : In j (tasks rs) -> charged conf rs a (RequestPut j) (Asked j)
| charge_put a j na nb : In j (tasks rs) -> charged conf rs a (Enqueue j na nb) (PutRow j)
| charge_get a j na nb : In j (tasks rs) -> charged conf rs a (Dequeue j na nb) (Got j)
| charge_done a j v : In j (tasks rs) -> charged conf rs a (Result j v) (DoneRow j)
| charge_again a j : In j (tasks rs) -> charged conf rs a RequestGet (Again j)
| charge_first a : actor_exists conf a -> role a = Consumes -> charged conf rs a RequestGet (FirstGet a)
| charge_reap a status : actor_exists conf a -> charged conf rs a (Reaped status) (Report a).

Lemma charged_member conf rs a op token : charged conf rs a op token -> In token (credits conf rs).
Proof.
  intro C. unfold credits. destruct C;
    try solve [apply in_or_app; left; apply in_flat_map; exists j; split; [assumption|simpl; tauto]].
  - apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_map.
    rewrite <- H0. now apply team_member.
  - apply in_or_app. right. pose proof (team_member _ _ H) as Member. destruct (role a).
    + apply in_or_app. left. now apply in_map.
    + apply in_or_app. right. apply in_or_app. left. now apply in_map.
Qed.

Definition accounted conf rs index used := index = Z.of_nat (length used) /\
  NoDup used /\ incl used (credits conf rs).

Lemma empty_account conf rs : accounted conf rs 0 [].
Proof. split; [reflexivity|]. split; [constructor|intros x []]. Qed.

Theorem next_charge bytes conf rs index used a op token : valid_input bytes conf rs ->
  accounted conf rs index used -> charged conf rs a op token -> ~ In token used ->
  0 <= index < TraceRecordProof.trace_cap /\ accounted conf rs (index+1) (token :: used).
Proof.
  intros Valid (-> & Unique & All) Charged Fresh.
  assert (New : NoDup (token :: used)) by now constructor.
  assert (Inside : incl (token :: used) (credits conf rs)).
  { apply incl_cons; [eapply charged_member; exact Charged|exact All]. }
  pose proof (NoDup_incl_length New Inside) as Bound. pose proof (credit_bound _ _ _ Valid) as Max.
  cbn [length] in Bound. split; [lia|]. split; [cbn [length]; lia|now split].
Qed.
