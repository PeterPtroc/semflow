From Coq Require Import Arith Lia List.
From SemFlow Require Import ProcessSleep ProductionExecution ProductionTimeline ProductionDiagnostics.
From SemFlow Require ProductionInput ProductionUnmap ProductionKill ProductionSignalSetup ProductionLibc
  ProductionOutputFile ProductionFileOpen Observation.
Import ListNotations.
Local Open Scope nat_scope.

Definition kernel_sample (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) run : Samples :=
  fun n => match action_at run n with
    | Some (KernelEvent Tick) => []
    | Some (KernelEvent event) => points (runtime (at_state run n)) event (runtime (at_state run (S n)))
    | _ => []
    end.

Lemma external_timeline points program pid reply s s' :
  external_call (linux_integration points) program pid reply s s' -> timeline s' = timeline s.
Proof.
  cbn [linux_integration integrate_diagnostics ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print; reflexivity.
  - destruct Unmap; reflexivity.
  - destruct Kill; reflexivity.
  - destruct Signal; reflexivity.
  - destruct Libc; reflexivity.
  - destruct Output; reflexivity.
  - destruct Input; reflexivity.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.project_reader. destruct next; reflexivity.
  - contradiction.
Qed.

Lemma step_timeline points program call run n :
  execution program (linux_integration points) call run ->
  timeline (at_state run (S n)) = timeline (at_state run n) ++ kernel_sample points run n.
Proof.
  intros [_ Steps]. specialize (Steps n). unfold kernel_sample.
  destruct (action_at run n) as [event|].
  - destruct Steps as [_ Step]. inversion Step; subst.
    + destruct event0; try reflexivity. now rewrite app_nil_r.
    + now rewrite app_nil_r.
    + rewrite app_nil_r. eapply external_timeline; eassumption.
    + now rewrite app_nil_r.
  - rewrite (proj1 Steps), app_nil_r. reflexivity.
Qed.

Theorem execution_timeline points program call run n :
  execution program (linux_integration points) call run ->
  timeline (at_state run n) = interval (kernel_sample points run) 0 n.
Proof.
  intro Exec. induction n as [|n IH].
  - destruct Exec as [[_ Init] _]. repeat match type of Init with
    | ex _ => destruct Init as [? Init]
    | timeline _ = [] /\ _ => exact (proj1 Init)
    | _ /\ _ => destruct Init as [_ Init]
    end.
  - rewrite (step_timeline _ _ _ _ n Exec), IH, (interval_split _ 0 n (S n) ltac:(lia)).
    unfold interval at 3. replace (S n - n) with 1 by lia. now simpl; rewrite app_nil_r.
Qed.

(* If every sampled point pays for one distinct counter increment, and the
   whole interval is accounted for, there is no slack at any individual step. *)
Definition measured tag events := length (filter (tag : Observation.Point -> bool) events).

Theorem saturated_samples f tag (meter : nat -> nat) lo hi :
  (forall j, lo <= j < hi -> meter j + measured tag (f j) <= meter (S j)) ->
  meter hi = meter lo + measured tag (interval f lo hi) ->
  forall j, lo <= j < hi -> meter (S j) = meter j + measured tag (f j).
Proof.
  intros Step Total j Range.
  assert (Bound : forall x y, lo <= x -> x <= y -> y <= hi ->
    meter x + measured tag (interval f x y) <= meter y).
  { intros x y L T. induction T as [|y T IH]; intro R.
    - unfold interval, measured. rewrite Nat.sub_diag. cbn. lia.
    - rewrite (interval_split _ x y (S y) ltac:(lia)). unfold measured. rewrite filter_app, app_length.
      replace (interval f y (S y)) with (f y) by
        (unfold interval; replace (S y-y) with 1 by lia; cbn; now rewrite app_nil_r).
      specialize (IH ltac:(lia)). specialize (Step y ltac:(lia)). unfold measured in *. lia. }
  pose proof (Bound lo j ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (Bound (S j) hi ltac:(lia) ltac:(lia) ltac:(lia)).
  specialize (Step j Range).
  rewrite (interval_split _ lo j hi ltac:(lia)), (interval_step _ j hi ltac:(lia)) in Total.
  unfold measured in *. rewrite !filter_app, !app_length in Total. lia.
Qed.
