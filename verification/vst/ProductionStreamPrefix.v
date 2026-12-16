From Coq Require Import List Arith Lia ZArith.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot
  ProductionStreamKernel ProductionStreamReader ProductionStreamStack ProductionDiagnosticFrame
  ProductionSoloSafety ProductionRejection ProductionMainOutput.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionReadStat ProductionRuntimeInvariant.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma no_ipc_prefix points program call run n :
  execution program (linux points) call run -> output_phase_ledger (acquired_resources (at_state run n)) ->
  forall j, j <= n -> ProductionComposition.no_ipc_acquisition call (at_state run j).
Proof.
  intros Exec Ledger j Earlier r Listed Kind. apply (Ledger r); [|exact Kind].
  destruct (linux_run_acquisition_suffix _ _ _ _ _ _ Exec Earlier) as [added Extended].
  rewrite Extended. apply in_or_app. left. apply in_app_or in Listed as [Already|Live]; [exact Already|].
  eapply ProductionRuntimeInvariant.linux_reachable_registers_live_ipc;
    [exact (execution_reaches_states _ _ _ _ Exec j)|exact Live|exact Kind].
Qed.

Lemma run_channel points program call run n : execution program (linux points) call run ->
  current_channel (at_state run n) = current_channel (at_state run O).
Proof.
  intro Exec. induction n as [|i IH]; [reflexivity|]. pose proof (proj2 Exec i) as Step.
  destruct (action_at run i); [rewrite (step_channel _ _ _ _ _ (proj2 Step))|rewrite (proj1 Step)]; exact IH.
Qed.

Theorem output_stream_valid points program call run n ep st writer :
  execution program (linux points) call run -> single_root_with_writer output_phase_ledger writer call ep st (at_state run n) ->
  exists b, current_channel (at_state run n) = Some (root_pid call,Vptr b Ptrofs.zero) /\
    Mem.valid_pointer (state_mem st) b 0 = true.
Proof.
  intros Exec Root. pose proof (no_ipc_prefix _ _ _ _ _ Exec (root_input_ledger _ _ _ _ Root)) as Prefix.
  destruct (proj1 Exec) as [_ (globals & m & main & fn & argv & addr & cell & H)].
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Processes & _ & _ & _ & Empty & H).
  repeat match type of H with _ /\ _ => destruct H as [_ H] end.
  destruct H as (b & text & _ & Valid & Libc & _).
  exists b. split.
  - rewrite (run_channel _ _ _ _ _ Exec). unfold current_channel. rewrite Libc. reflexivity.
  - assert (Keep : forall j, j <= n -> solo_requests (at_state run j) /\ stream_at b (root_pid call) (at_state run j)).
    { induction j as [|i IH]; intro Earlier.
      - split.
        + intros pid req At. rewrite Empty,PTree.gempty in At. discriminate At.
        + intros p s At Life. rewrite Processes,PTree.gss in At. injection At as <-. injection Life as <-.
          split; [split; [now apply Mem.valid_pointer_nonempty_perm|exact I]|rewrite Libc; constructor].
      - destruct (IH ltac:(lia)) as [Requests Held]. pose proof (proj2 Exec i) as Step.
        destruct (action_at run i) as [event|]; [|rewrite (proj1 Step); now split].
        destruct (no_ipc_state_shape _ _ (Prefix i ltac:(lia))) as (Only & Map & _).
        split.
        + exact (solo_requests_step _ _ _ _ _ _ (proj2 Step) (or_intror Map) Only
            (proj1 (no_ipc_state_shape _ _ (Prefix _ Earlier)))
            (ProductionRuntimeInvariant.linux_reachable_sleepers_live _ _ _ _ (execution_reaches_states _ _ _ _ Exec _)) Requests).
        + exact (step_preserves_stream _ _ _ _ _ _ _ (proj2 Step) Map Only Requests Held). }
    pose proof (proj1 (proj2 (Keep n (le_n n)) _ st (ProductionReadStat.single_root_current_present _ _ _ _ Root) eq_refl)) as Held.
    apply Mem.valid_pointer_nonempty_perm. destruct st; exact (proj1 Held).
Qed.
