From Coq Require Import Lia List.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionMutexInterval ProductionSpawn
  ProductionRootKernel.

Lemma kernel_ready call fd tasks ext s op local : output_ready call fd tasks s ->
  output_ready call fd tasks (project_kernel ext s op local).
Proof. exact (fun H => H). Qed.

Lemma attached_ready call fd tasks s after : attached_resources s after -> output_ready call fd tasks s ->
  output_ready call fd tasks after.
Proof.
  intros (Writer & Disk & Out & Lib & _ & Handle & Signal & _). unfold output_ready.
  now rewrite Writer, Disk, Out, Lib, Handle, Signal.
Qed.

Theorem client_ready program ext call run start stop fd tasks b :
  execution program ext call run -> client_interval program b run start stop -> start <= stop ->
  output_ready call fd tasks (at_state run start) -> output_ready call fd tasks (at_state run stop).
Proof.
  intros Exec Client Range Ready. induction Range as [|t Past IH]; [exact Ready|].
  assert (Before : output_ready call fd tasks (at_state run t)).
  { apply IH. intros j e B A. exact (Client j e ltac:(lia) A). }
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Act.
  - destruct (Client t event ltac:(lia) Act) as (op & -> & _). destruct Step as [_ Move].
    inversion Move; subst. exact Before.
  - rewrite (proj1 Step). exact Before.
Qed.
