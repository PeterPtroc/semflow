From Coq Require Import Relation_Operators.
From compcert Require Import Clight Maps Events.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev MmapGuard.
From SemFlow Require ClightLocal ClightStepDeterminism MainMmap ProcessSequential ProgramLink.

(* The MAP_FAILED comparison and the established timed and file events
   use the same scheduler, with a different local Clight relation. *)
Definition linux_file_step := production_file_step linux_step.

Theorem stock_fragment_is_linux_fragment w pid event w' :
  clight_production_fragment w pid event w' -> production_fragment_step linux_step w pid event w'.
Proof.
  intros (program & Linked & Step). exists program. split; [exact Linked |].
  now apply stock_schedule_is_linux_schedule.
Qed.

Theorem stock_timer_is_linux_timer w event w' :
  timed_clight_fragment w event w' -> timed_step linux_step w event w'.
Proof.
  destruct 1; try solve [econstructor; eassumption].
  apply ScheduleOrdinary; [assumption | now apply stock_fragment_is_linux_fragment].
Qed.

Theorem stock_output_is_linux_output w event w' :
  output_clight_fragment w event w' -> linux_file_step w event w'.
Proof.
  destruct 1.
  - apply ScheduledTimed. now apply stock_timer_is_linux_timer.
  - econstructor; eassumption.
Qed.

Definition linux_file_c_steps pid :=
  clos_refl_trans_1n FileHost (fun w w' =>
    linux_file_step w (FileTimedEvent (ProcessAction pid CStep)) w').

(* Embed an existing same-process path into a timed file host. The path
   leaves time, the sleep queue, and the open file's state unchanged. *)
Theorem linux_c_steps_schedule_with_file program pid w w' now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  MainMmap.linux_c_steps (globalenv program) pid w w' ->
  linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host w' now sleeps) out).
Proof.
  intros Linked Idle Path. induction Path as [w | w next w' Step Tail IH].
  - apply rt1n_refl.
  - eapply rt1n_trans; [|exact IH].
    apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
    exists program. now split.
Qed.

Theorem ordinary_c_steps_schedule_with_file program pid w w' now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  ProcessSequential.scheduled_c_steps (globalenv program) pid w w' ->
  linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host w' now sleeps) out).
Proof.
  intros Linked Idle Path. apply (linux_c_steps_schedule_with_file program); try assumption.
  induction Path as [w | w next w' Step Tail IH]; [apply rt1n_refl |].
  eapply rt1n_trans with (y := next); [exact (stock_schedule_is_linux_schedule _ _ _ _ _ Step) | exact IH].
Qed.

(* The added branch is disjoint from the stock evaluator. Its source
   syntax and local pointer determine the target independently of the
   address word that witnesses Linux ABI compatibility. *)
Local Lemma mapped_guard_has_no_ordinary_step ge f k le te m b test_failed tmp ty yes no t :
  PTree.get tmp te = Some (Values.Vptr b Integers.Ptrofs.zero) ->
  ~ ClightLocal.ordinary_step ge (State f (guard_stmt test_failed tmp ty yes no) k le te m) t.
Proof.
  intros Loaded Ordinary. unfold guard_stmt in Ordinary. inversion Ordinary; subst;
    try solve [match goal with H : _ \/ _ |- _ => destruct H; discriminate end].
  eapply stock_map_comparison_undefined; eassumption.
Qed.

Theorem linux_step_deterministic ge s a b :
  linux_step ge s a -> linux_step ge s b -> a = b.
Proof.
  intros First Second.
  destruct First as [s a Ordinary | f k le te m blk test tmp ty yes no Loaded Ptr].
  - destruct Second as [s b Ordinary' | f k le te m blk test tmp ty yes no Loaded Ptr].
    + eapply ClightStepDeterminism.ordinary_step_deterministic; eassumption.
    + exfalso. eapply mapped_guard_has_no_ordinary_step; eassumption.
  - inversion Second as [s b' Ordinary' | f' k' le' te' m' blk' test' tmp' ty' yes' no' Loaded' Ptr']; subst.
    + exfalso. eapply mapped_guard_has_no_ordinary_step; eassumption.
    + destruct test, test'; cbn [guard_stmt guard_expr guard_operator] in *; congruence.
Qed.

Local Lemma linux_step_has_local_source ge s t : linux_step ge s t -> local_c_state s.
Proof. destruct 1; [eapply ClightLocal.ordinary_step_has_local_source; eassumption | exact I]. Qed.

Theorem linux_enabled_reduction_forced ge pid p w s t event l w' :
  linux_step ge s t -> reduce linux_step ge pid p w s event l w' ->
  event = CStep /\ l = Running t /\ w' = w.
Proof.
  intros Local Reduction. pose proof (linux_step_has_local_source _ _ _ Local) as IsLocal.
  inversion Reduction; subst;
    try solve [cbn [syscall local_c_state ClightLocal.local_c_state] in IsLocal; contradiction].
  - assert (t = s') by (eapply linux_step_deterministic; eassumption). now subst t.
  - match type of Local with
    | linux_step ?env ?source _ =>
        eapply ClightStepDeterminism.ordinary_reduction_forced with (ge := env) (pid := pid) (p := p) (s := source)
    end.
    + now inversion Local.
    + eapply ReduceVararg; eassumption.
Qed.

(* If an enabled local step and the corresponding export have been
   established, every next action scheduled for this process agrees.
   Other processes and timer actions still have their original rules. *)
Theorem linux_local_schedule_forced ge w pid p s imported t region event w' :
  PTree.get pid (processes w) = Some p -> life p = Running s ->
  import_shared (mapping w) (state_mem s) = Some imported ->
  linux_step ge (with_mem s imported) t -> export_shared (mapping w) (state_mem t) = Some region ->
  schedule linux_step ge w pid event w' ->
  event = CStep /\ w' = ProcessSequential.install_view w pid p (t, region).
Proof.
  intros Present Live Imported Enabled Exported ScheduledStep.
  inversion ScheduledStep as [host changed who proc state synchronized op lifetime out Found RunningState Import Reduced Export]; subst.
  assert (proc = p) as -> by congruence.
  assert (state = s) as -> by congruence.
  assert (synchronized = imported) as -> by congruence.
  destruct (linux_enabled_reduction_forced _ _ _ _ _ _ _ _ _ Enabled Reduced) as (-> & -> & <-).
  cbn [reconcile] in Export. assert (out = region) as -> by congruence.
  split; reflexivity.
Qed.

(* Control-only paths execute against one synchronized snapshot. This
   covers argument evaluation and calls with no stack allocation. *)
Definition unchanged_c_steps ge := clos_refl_trans_1n Clight.state
  (fun s t => ClightLocal.ordinary_step ge s t /\ state_mem s = state_mem t).

Theorem unchanged_c_steps_view ge s t region :
  unchanged_c_steps ge s t -> import_shared region (state_mem s) = Some (state_mem s) ->
  Smallstep.star ProcessSequential.ordinary_view_step ge (s, region) E0 (t, region).
Proof.
  induction 1 as [s |s mid t (Step & Same) Tail IH]; intro Import.
  - apply Smallstep.star_refl.
  - eapply Smallstep.star_left with (s2 := (mid, region)) (t1 := E0) (t2 := E0).
    + apply ProcessSequential.OrdinaryViewStep with (synchronized := state_mem s).
      * exact Import.
      * replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
      * rewrite <- Same. exact (shared_snapshot_round_trip _ _ _ Import).
    + apply IH. now rewrite <- Same.
    + reflexivity.
Qed.
