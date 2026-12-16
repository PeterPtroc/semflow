From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionFailureInput ProductionFailureOpen ProductionStatChoice ProductionOpenChoice ProductionGuardSafety
  ProductionLiteralSchedule ProductionReportSites ProductionGuardReport ProductionOutputMemory ProductionFailureGuard.
From SemFlow Require ProductionConfigImage ClightLocal ClightStackInit ProductionComposition ProductionDiagnostics ProductionMainMap ProductionMainRead
  ProductionMainSignal ProductionOutputGuard ProductionFileOpen ProgramLink MainMapRequest ProcessWritev.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := ProductionOutputGuard.output_code.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Lemma truncate_failure_site program slot te k m :
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate (Vint Int.mone) (truncate_cont slot te k) m)
    (State code (error_site ___stringlit_4 18) (output_after_stat k) (output_env slot) (PTree.set _t'2 (Vint Int.mone) te) m).
Proof.
  unfold truncate_cont. eapply next; [apply ClightLocal.step_returnstate|]. eapply next; [apply ClightLocal.step_skip_seq|].
  unfold ProductionMainOutput.truncate_check. eapply next; [|apply done].
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq Int.mone Int.mone)) (b := true).
  - apply ProductionMainOutput.eval_failed_fd, PTree.gss.
  - reflexivity.
Qed.

Lemma truncate_failure_report points program call run ep slot te k m n j after :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  (n <= j)%nat -> output_root call ep (Returnstate (Vint Int.mone) (truncate_cont slot te k) after) (at_state run (S j)) ->
  single_root_resources (at_state run n) (at_state run (S j)) -> errno_effect ep m after ->
  ProductionFileOpen.input_memory_frame ep (fun _ => False) m after -> output_diagnostics program run ep m ->
  reported program call run ep n (report_k slot (PTree.set _t'2 (Vint Int.mone) te) k) m.
Proof.
  intros Link Exec Fair Later At Frame Effect Mem Diag.
  pose proof (diagnostic_frame _ _ _ _ _ _ Diag Mem ltac:(tauto)) as New.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair (truncate_failure_site _ _ _ _ _) (S j) At)
    as (q & End & Here & Second).
  destruct (fair_error_site _ _ _ _ _ _ _ _ _ _ _ ___stringlit_4 18 "initialize output"%string Link Exec Fair Here New
    eq_refl eq_refl ltac:(left; reflexivity)) as (finish & ret & last & Final & Done & Post & Update & Saved).
  exists finish,ret,last. split; [lia|]. exact (conj Done (conj (join_report_frame _ _ _
    (ordinary_report_frame _ _ (single_root_resources_trans _ _ _ Frame Second)) Post)
    (conj (ProductionGuardClose.errno_join _ _ _ _ Effect Update) Saved))).
Qed.

Definition mmap_entry program call conf records run :=
  exists ep le regs ready info n path ofs fd finish after,
    let te := main_output_regs (PTree.set _t'29 (Vptr path ofs) regs) fd in
    output_context program call conf records run ep le regs ready info n /\
    aliased_paths call = false /\ (0 <= Int.signed fd)%Z /\
    single_root_with_writer output_phase_ledger (Some (ProcessWritev.output_file (root_pid call) fd nil)) call ep
      (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le te after) (at_state run finish) /\
    ProductionConfigImage.image_frame ready after /\ Mem.unchanged_on (outside_errno_bytes ep) ready after /\
    (forall b pos kind, PMap.get b (Mem.mem_access after) pos kind = PMap.get b (Mem.mem_access ready) pos kind) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\ disk_output (at_state run finish) = Some nil /\
    libc (at_state run finish) = libc (at_state run n) /\ sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd).

Theorem truncate_choice_safe points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
  truncate_entry program call conf records run -> failure_result program (linux points) call run \/ mmap_entry program call conf records run.
Proof.
  intros Link Exec Allowed (ep & le & regs & ready & info & n & path & ofs & slot & fd & m & finish & Context & Pending &
    (temps & At & Fd) & Regular & Distinct).
  assert (Global : PTree.get _mmap le = None).
  { destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & _ & _ & _ & _ & _ & Cleanup & _).
    eapply ProductionMainSignal.main_global_slot; [exact (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup)|reflexivity]. }
  pose proof Pending as (_ & Handle & Positive & Perm & (allocated & Alloc & Stat) & Diag & Input & _ & Lib & Signal & _).
  destruct (signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context) as (_ & _ & _ & Closed).
  set (caller := PTree.set _t'29 (Vptr path ofs) regs) in *.
  destruct (fair_truncate_choice points program call run ep fd slot temps le caller m finish Link Exec Allowed At Fd
    Positive Global Regular Distinct Handle ltac:(now rewrite Lib) Perm)
    as [(j & after & Later & Event & Failed & Frame & Eff & Mem) |
      (j & pos & after & Start & End & Event & Root & Image & Memory & (last & Access & Freed) & Disk & Output & Libc & Sig & Desc)].
  - left. pose proof (truncate_failure_report _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj1 Allowed) Later Failed Frame Eff Mem Diag) as Report.
    eapply (reported_guard_safe points program call conf records run ep le regs ready info n path ofs slot fd m finish _
      Link Exec (proj1 Allowed) Context Pending); [|exact Report]. rewrite PTree.gso by discriminate. exact Fd.
  - right. exists ep,le,regs,ready,info,n,path,ofs,fd,pos,after. cbn zeta.
    refine (conj Context (conj Distinct (conj Positive (conj Root (conj _ (conj _ (conj _ _))))))).
    + eapply ProductionConfigImage.image_join; [exact (ProductionConfigImage.image_allocate _ _ _ _ _ Alloc)|].
      exact (ProductionConfigImage.image_join _ _ _ (proj1 (proj2 Stat)) Image).
    + eapply Mem.unchanged_on_implies with (P := fun b pos => outside_errno_bytes ep b pos /\ b <> slot).
      * eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc|].
        exact (Mem.unchanged_on_trans _ _ _ _ (proj2 (proj2 Stat)) Memory).
      * intros b ofs' Outside Live. split; [exact Outside|]. intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc Live).
    + exact (ProductionMainMap.temporary_slot_access _ _ _ _ _ Alloc (eq_trans Access (proj1 Stat)) Freed).
    + exact (conj (eq_trans Disk Input) (conj Output (conj (eq_trans Libc Lib) (conj (eq_trans Sig Signal) Desc)))).
Qed.

Theorem failures_after_truncate points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    mmap_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Next. apply failures_after_guard. intros program call conf records run Link Exec Allowed Failed Valid At.
  destruct (truncate_choice_safe _ _ _ _ _ _ Link Exec Allowed At) as [Done|Mmap].
  - exact Done.
  - exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid Mmap).
Qed.
