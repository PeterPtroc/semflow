From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionFailureInput ProductionFailureOpen ProductionStatChoice ProductionOpenChoice ProductionGuardSafety
  ProductionLiteralSchedule ProductionReportSites ProductionGuardReport ProductionOutputMemory.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionMainMap ProductionOutputGuard ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma reported_guard_safe points program call conf records run ep le regs ready info n path ofs slot fd m finish te :
  let k := main_output_cont le (PTree.set _t'29 (Vptr path ofs) regs) in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  output_pending program call run ep ready n slot fd m finish ->
  PTree.get _fd te = Some (Vint fd) -> reported program call run ep finish (report_k slot te k) m ->
  failure_result program (linux points) call run.
Proof.
  intros k Link Exec Fair Context (Early & Handle & Positive & Perm & (allocated & Alloc & Stat) & Diag & Disk & Output & Lib & Signal & Window) Fd Report.
  destruct (signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context) as (_ & _ & _ & Closed).
  destruct (reported_guard_closed points program call run ep slot fd te k m finish Link Exec Fair Fd Report Window I Perm Handle
    ltac:(now rewrite Lib)) as (j & last & after & Later & At & (Input & _ & Shut & Ids & _ & Clear & _) & History & Effect & Freed).
  eapply guard_exit_safe; [exact Exec|exact History|].
  eapply (output_rejection_exit points program call conf records run ep le regs ready info n path ofs j after
    Link Exec Fair Context At (eq_trans Input Disk) ltac:(now rewrite Shut,Lib) ltac:(now rewrite Ids,Lib) Clear).
  - eapply Mem.unchanged_on_implies with (P := fun b pos => outside_errno_bytes ep b pos /\ b <> slot).
    + eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc|].
      eapply Mem.unchanged_on_trans; [exact (proj2 (proj2 Stat))|].
      eapply Mem.unchanged_on_trans with (m2 := last).
      * eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 Effect))|]. tauto.
      * eapply Mem.free_unchanged_on; [exact Freed|]. intros pos Range [_ Apart]. exact (Apart eq_refl).
    + intros b pos Outside Live. split; [exact Outside|]. intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc Live).
  - exact (ProductionMainMap.temporary_slot_access _ _ _ _ _ Alloc (eq_trans (proj1 Effect) (proj1 Stat)) Freed).
Qed.

Definition truncate_entry program call conf records run :=
  exists ep le regs ready info n path ofs slot fd m finish,
    let k := main_output_cont le (PTree.set _t'29 (Vptr path ofs) regs) in
    output_context program call conf records run ep le regs ready info n /\
    output_pending program call run ep ready n slot fd m finish /\
    dispatch_at call run ep k slot fd m finish ProductionOutputGuard.truncate_output /\
    ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true /\ aliased_paths call = false.

Theorem stat_choice_safe points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  stat_entry program call conf records run -> failure_result program (linux points) call run \/ truncate_entry program call conf records run.
Proof.
  intros Link Exec Fair (ep & le & regs & ready & info & n & path & ofs & Context & _ & _ & At).
  destruct (fair_stat_choice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Context At)
    as (slot & fd & m & finish & target & Pending & Dispatch & [Guard|(-> & Good)]).
  - left. pose proof Pending as (_ & _ & _ & _ & _ & Diag & _ & _ & Lib & _).
    destruct (signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context) as (_ & _ & _ & Closed).
    destruct (fair_guard_report _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Dispatch Guard Diag ltac:(now rewrite Lib))
      as (te & Fd & Report).
    exact (reported_guard_safe points program call conf records run ep le regs ready info n path ofs slot fd m finish te Link Exec Fair Context Pending Fd Report).
  - right. exists ep,le,regs,ready,info,n,path,ofs,slot,fd,m,finish. exact (conj Context (conj Pending (conj Dispatch Good))).
Qed.

Theorem failures_after_guard points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    truncate_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Next. apply failures_after_open. intros program call conf records run Link Exec Allowed Failed Valid At.
  destruct (stat_choice_safe _ _ _ _ _ _ Link Exec (proj1 Allowed) At) as [Done|Truncate].
  - exact Done.
  - exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid Truncate).
Qed.
