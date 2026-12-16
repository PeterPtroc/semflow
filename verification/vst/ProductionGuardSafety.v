From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionGuardHistory ProductionRejection ProductionFailureInput ProductionSingleProcessSafety ProductionEmptyCleanup
  ProductionFailureOpen ProductionStatChoice ProductionOpenChoice ProductionGuardClose ProductionGuardReturn
  ProductionLiteralSchedule ProductionReportSites ProductionGuardReport.
From SemFlow Require ProductionDiagnostics ProductionMainMap ProductionOutputFile ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma extend_closed_window run i j : (i <= j)%nat -> acquired_resources (at_state run j) = acquired_resources (at_state run i) ->
  closed_window run i -> closed_window run j.
Proof.
  intros Later Same (close & End & Saved & Held & Shut & Resources & Start). exists close. split; [lia|].
  rewrite Same. exact (conj Saved (conj Held (conj Shut (conj Resources Start)))).
Qed.

Lemma guard_exit_safe points program call run ep j :
  execution program (linux points) call run -> closed_window run j -> empty_output_exit output_phase_ledger call run ep j ->
  failure_result program (linux points) call run.
Proof.
  intros Exec Window (finish & final & Later & Exit & At & _ & _ & Closed & NoOutput & Empty & Opened & Same).
  assert (Returned : returned call (at_state run finish)) by now exists Int.one.
  pose proof (linux_run_no_ipc_from_final_ledger _ _ _ _ _ Exec Returned (root_input_ledger _ _ _ _ At)) as NoIPC.
  pose proof (no_guard_writer _ _ _ _ _ Exec Returned Opened (extend_closed_window _ _ _ Later Same Window)) as NoWriter.
  assert (Image : forall n, disk_input (at_state run n) = input_image call).
  { induction n as [|n IH].
    - destruct (proj1 Exec) as (_ & globals & mem & main & fn & argv & err & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & _ & _ & In & _). exact In.
    - pose proof (proj2 Exec n) as Step. destruct (action_at run n) as [event|].
      + exact (eq_trans (proj2 (uninitialized_predecessor _ _ _ _ _ (proj2 Step)) (NoWriter n) (NoWriter (S n))) IH).
      + now rewrite (proj1 Step). }
  eapply failed_return; [exact Exec| |exact Exit|intro; exact (no_ipc_or_open_resources_left _ _ (NoIPC finish) NoOutput Closed Empty)].
  intro pos. eapply linux_single_process_returning_run_safe; [exact Exec|exact Returned|]. intro n.
  destruct (no_ipc_state_shape _ _ (NoIPC n)) as (Only & Map & _). exact (conj Only (conj Map (conj (NoWriter n) (Image n)))).
Qed.

Definition guard_closed call run ep slot k m n := exists finish last after,
  (n < finish)%nat /\ output_root call ep (Returnstate (Vint Int.mone) k after) (at_state run finish) /\
  closed_frame (at_state run n) (at_state run finish) /\ closed_window run finish /\
  errno_effect ep m last /\ Mem.free last slot 0 128 = Some after.

Lemma extend_output_window run i j : (i <= j)%nat -> acquired_resources (at_state run j) = acquired_resources (at_state run i) ->
  output_window run i -> output_window run j.
Proof.
  intros Later Same (opened & End & Rest). exists opened. split; [lia|]. now rewrite Same.
Qed.

Theorem reported_guard_closed points program call run ep slot fd te k m n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  PTree.get _fd te = Some (Vint fd) -> reported program call run ep n (report_k slot te k) m ->
  output_window run n -> is_call_cont k -> Mem.range_perm m slot 0 128 Cur Freeable ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) -> input_stream (libc (at_state run n)) = None ->
  guard_closed call run ep slot k m n.
Proof.
  intros Link Exec Fair Fd (i & ret & reported_mem & Later & At & Frame & Eff & Diag) Window Call Perm Handle Closed.
  pose proof (report_reaches_close program slot te k ret reported_mem fd Link Fd) as Steps.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps i At) as (q & More & Root & F).
  pose proof (join_report_frame _ _ _ Frame (ordinary_report_frame _ _ F)) as Before.
  destruct Before as (_ & _ & Stream & _ & Acq & Desc & _).
  destruct (fair_guard_close points program call run ep fd (close_k slot te k) reported_mem q Link Exec Fair Root
    (eq_trans Stream Closed) (eq_trans Desc Handle) Diag) as (j & result & memory & Next & Present & Off & Resources &
      _ & Returned & Reply & Effect & Saved).
  pose proof (errno_join _ _ _ _ Eff Effect) as Mem.
  assert (Free : Mem.range_perm memory slot 0 128 Cur Freeable).
  { unfold Mem.range_perm, Mem.perm in *. rewrite (proj1 Mem). exact Perm. }
  destruct (fair_guard_return _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Returned Saved Call Free)
    as (finish & last & after & End & Done & Post & Update & Freed).
  exists finish,last,after. split; [lia|]. split; [exact Done|]. split.
  - eapply close_suffix; [eapply close_prefix; [exact (join_report_frame _ _ _ Frame (ordinary_report_frame _ _ F))|exact Reply]|exact Post].
  - split; [|exact (conj (errno_join _ _ _ _ Mem Update) Freed)].
    destruct Reply as (_ & _ & _ & _ & Equal & Shut & _). destruct Post as (_ & _ & _ & _ & Same & _).
    exists j. split; [lia|]. rewrite Same,Equal. split; [exact Resources|]. split; [exact (conj Present Off)|].
    split; [exact (conj Shut (root_no_output _ _ _ _ Returned))|]. split; [reflexivity|].
    exact (extend_output_window run n j ltac:(lia) (eq_trans Resources Acq) Window).
Qed.
