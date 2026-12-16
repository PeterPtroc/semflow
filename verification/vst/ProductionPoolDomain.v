From Coq Require Import Lia List PArith ZArith.
From compcert Require Import Clight Ctypes Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClightFrame ProductionExecution
  ProductionMutexInterval ProductionPrivateReply ProductionPrivateSchedule ProductionReplyFrame
  ProductionTimedFrame ScalarImage.

(* The imported backing may be changed by the selected process. Only
   the other blocks of the common image must stay private to the reader. *)
Definition readonly (j : meminj) b (P : block -> Prop) := forall a, j a <> None -> a <> b -> P a.

Lemma readonly_arg j b v : readonly j b (fun a => away a v) -> writable_arg j b v.
Proof.
  destruct v; cbn [writable_arg away]; auto. intro H.
  destruct (j b0) eqn:E; [|now left]. right. destruct (Pos.eq_dec b0 b); auto.
  exfalso. apply (H b0 ltac:(congruence) n). reflexivity.
Qed.

Lemma readonly_args j b op s : readonly j b (fun a => private_reply a op s) -> reply_args j b op s.
Proof.
  destruct op, s; cbn [reply_args]; try solve [auto].
  all: repeat match goal with
  | |- context [match ?v with _ => _ end] => destruct v; cbn [reply_args]; try solve [auto]
  end; intro H; apply readonly_arg; exact H.
Qed.

Lemma readonly_request ge j b w pid op :
  readonly j b (fun a => private_request ge a w pid op) -> permitted_request ge j b w pid op.
Proof.
  intros Private p st synced Here Live Import next reduced Reduce Active a In Away.
  exact (Private a In Away p st synced Here Live Import next reduced Reduce Active).
Qed.

Lemma readonly_timer program j b rt op :
  readonly j b (fun a => private_timer program a rt op) -> timer_permit program (fun _ => j) b rt op.
Proof.
  destruct op; cbn [timer_permit private_timer]; auto.
  - apply readonly_request.
  - intros Private req p Wait Here. split; apply readonly_arg; intros a In Away;
      destruct (Private a In Away req p Wait Here); assumption.
Qed.

Definition readonly_interval program j b run start stop := forall t op,
  (start <= t < stop)%nat -> action_at run t = Some (KernelEvent op) ->
  readonly j b (fun a => private_timer program a (runtime (at_state run t)) op).

Theorem client_projection program j b run start stop :
  client_interval program b run start stop -> readonly_interval program j b run start stop ->
  kernel_interval program (fun _ => j) b run start stop.
Proof.
  intros Client Immutable t event Range Act. destruct (Client t event Range Act) as (op & -> & _).
  exists op. split; [reflexivity|]. split; [apply readonly_timer; eapply Immutable; eassumption|reflexivity].
Qed.

Theorem backing_projection program b run start stop :
  client_interval program b run start stop ->
  kernel_interval program (fun _ => image_injection (fun a => Pos.eqb a b)) b run start stop.
Proof.
  intro Client. apply client_projection; [exact Client|]. intros t op Range Act a In Away.
  apply Pos.eqb_neq in Away. unfold image_injection in In. rewrite Away in In. contradiction.
Qed.
