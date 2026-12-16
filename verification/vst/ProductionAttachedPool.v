From Coq Require Import Arith Lia.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBackingStep ProductionExecution ProductionTimedFrame.
From SemFlow Require ProductionDiagnostics.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* Attachment is a property of the concrete execution. It does not
   depend on choosing a target memory or a family of injections. *)
Lemma attached_kernel_backing points program s op after b n :
  production_step program (linux points) s (KernelEvent op) after ->
  attached_backing s b n -> attached_backing after b n.
Proof.
  intros Move (Attached & Pool). inversion Move as [before event next Step| | |]; subst.
  assert (Visible : uses_shared_view s (timed_actor op) = true)
    by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
  unfold runtime_for in Step. rewrite Visible in Step.
  destruct (timed_backing _ _ _ _ _ Step Pool) as ((bytes & Map & Len) & Full).
  split; [exact Attached|]. split; [|exact Full]. exists bytes. split; [|exact Len].
  cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping mapping].
  now rewrite Attached.
Qed.

Theorem attached_interval_backing points program call run start stop b n :
  execution program (linux points) call run -> start <= stop -> attached_backing (at_state run start) b n ->
  (forall t e, start <= t < stop -> action_at run t = Some e -> exists op, e = KernelEvent op) ->
  attached_backing (at_state run stop) b n.
Proof.
  intros Exec Le First. induction Le as [|t Le IH]; intros Range; [exact First|].
  assert (Before : attached_backing (at_state run t) b n) by (apply IH; intros i e Bound; apply Range; lia).
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
  - destruct (Range _ _ (conj Le (Nat.lt_succ_diag_r t)) Action) as (op & ->).
    eapply attached_kernel_backing; [exact (proj2 Step)|exact Before].
  - now rewrite (proj1 Step).
Qed.
