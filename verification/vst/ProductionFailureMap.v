From Coq Require Import Arith Lia List ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep MainClight ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionFailureInput ProductionFailureOpen ProductionFailureTruncate ProductionMapReply ProductionMapSchedule
  ProductionMapResources ProductionSoloSafety ProductionSingleProcessSafety ProductionRejection ProductionEmptyCleanup.
From SemFlow Require ProductionConfigImage ProductionComposition ProductionDiagnostics ProductionMainMap ProductionMainRead
  ProductionOutputMemory ProductionFileOpen ProgramLink MainMapRequest ProcessWritev SharedInit ConfigReadReportIO.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

Lemma sole_return_safe points program call run finish :
  execution program (linux points) call run -> aliased_paths call = false ->
  (forall n, (n <= finish)%nat -> only_root_process call (at_state run n)) ->
  returned call (at_state run finish) -> ProductionComposition.safe_run program (linux points) call run.
Proof.
  intros Exec Distinct Only Return.
  assert (Final : state_safe program (linux points) call (at_state run finish)).
  { destruct Return as (status & p & m & Found & Parent & Running).
    pose proof (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
      (execution_reaches_states _ _ _ _ Exec finish)) as Image.
    eapply ProductionSingleProcessSafety.single_process_state_safe;
      [exact (Only finish ltac:(lia))|exact (proj2 (proj2 Image) Distinct)|exact Found|exact Parent|exact Running|].
    left. exists status,p,m. exact (conj Found (conj Parent Running)). }
  intro n. destruct (Nat.le_ge_cases n finish) as [Early|Late].
  - destruct (proj1 Exec) as [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & Unmapped & _ & _ & Empty & _)].
    exact (solo_span points program call run O finish Exec Distinct (fun j H => Only j (proj2 H))
      (or_intror Unmapped) Empty Final n ltac:(lia)).
  - now rewrite (returned_state_persists _ _ _ _ _ _ _ Exec eq_refl Return Late).
Qed.

Lemma map_exit_safe points program call run ep j :
  execution program (linux points) call run -> aliased_paths call = false -> empty_output_exit output_phase_ledger call run ep j ->
  failure_result program (linux points) call run.
Proof.
  intros Exec Distinct (finish & final & Later & Exit & At & _ & _ & Closed & NoOutput & Empty & Opened & Same).
  assert (Returned : returned call (at_state run finish)) by now exists Int.one.
  pose proof (linux_run_no_ipc_from_final_ledger _ _ _ _ _ Exec Returned (root_input_ledger _ _ _ _ At)) as NoIPC.
  eapply failed_return; [exact Exec| |exact Exit|intro; exact (no_ipc_or_open_resources_left _ _ (NoIPC finish) NoOutput Closed Empty)].
  exact (sole_return_safe _ _ _ _ _ Exec Distinct (fun n _ => proj1 (no_ipc_state_shape _ _ (NoIPC n))) Returned).
Qed.

Definition mapped_entry points program call conf records run :=
  exists ep le regs ready info n path ofs fd finish after base local,
    let te := main_output_regs (PTree.set _t'29 (Vptr path ofs) regs) fd in
    output_context program call conf records run ep le regs ready info n /\
    aliased_paths call = false /\ (0 <= Int.signed fd)%Z /\
    single_root_with_writer output_phase_ledger (Some (ProcessWritev.output_file (root_pid call) fd nil)) call ep
      (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le te after) (at_state run finish) /\
    ProductionConfigImage.image_frame ready after /\ Mem.unchanged_on (outside_errno_bytes ep) ready after /\
    (forall b pos kind, PMap.get b (Mem.mem_access after) pos kind = PMap.get b (Mem.mem_access ready) pos kind) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\ disk_output (at_state run finish) = Some nil /\
    libc (at_state run finish) = libc (at_state run n) /\ sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    let action := ProcessAction (root_pid call) (Mapped base SharedInit.shared_size) in
    action_at run finish = Some (ProductionExecution.KernelEvent action) /\
    clight_production_fragment (host_of (at_state run finish)) (root_pid call) (Mapped base SharedInit.shared_size) local /\
    at_state run (S finish) = project_kernel (linux points) (at_state run finish) action
      (timed_host local (monotonic_now (runtime (at_state run finish))) (pending_sleeps (runtime (at_state run finish)))).

Theorem map_choice_safe points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
  mmap_entry program call conf records run -> failure_result program (linux points) call run \/ mapped_entry points program call conf records run.
Proof.
  intros Link Exec Allowed (ep & le & regs & ready & info & n & path & ofs & fd & finish & after & Context & Distinct & Pos &
    Root & Image & Memory & Access & In & Out & Lib & Sig & Handle).
  pose proof (proj1 Allowed) as Fair.
  destruct (ProductionOutputMemory.signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context) as (_ & _ & _ & Closed).
  set (te := main_output_regs (PTree.set _t'29 (Vptr path ofs) regs) fd) in *.
  destruct (ProductionMainMap.fair_mmap_takes_kernel_reply _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root ltac:(now rewrite Lib))
    as (j & kind & local & Later & Here & Frame & Action & Move & Projected).
  destruct (ProductionMainMap.mmap_fragment_is_mapping_or_failure _ _ _ _ _ _ _ _ _ _ _ _ Link Here Move) as [->|(base & ->)].
  2: { right. destruct Frame as (Input & Output & K & _ & Desc & Signal & _).
       exists ep,le,regs,ready,info,n,path,ofs,fd,j,after,base,local. cbn zeta.
       exact (conj Context (conj Distinct (conj Pos (conj Here (conj Image (conj Memory (conj Access
         (conj (eq_trans Input In) (conj (eq_trans Output Out) (conj (eq_trans K Lib) (conj (eq_trans Signal Sig)
           (conj (eq_trans Desc Handle) (conj Action (conj Move Projected)))))))))))))). }
  left. destruct (failed_mapping_reply _ _ points _ _ _ _ _ _ _ _ Here Move) as (dry & err & Store & Reply & Post).
  rewrite <- Projected in Reply, Post.
  pose proof (ProductionMainOutput.errno_preserves_access (process None ep (Running (MainMapRequest.waiting_for_mmap outer le te after)))
    after (Some err) dry Store) as (Perm & _ & Same).
  assert (Init : ProductionFileOpen.errno_initialized dry ep).
  { exists (Int.repr err). unfold set_errno in Store. cbn [errno_cell] in Store.
    destruct ep; cbn [Mem.storev] in Store; try discriminate Store. cbn [Mem.loadv].
    rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity. }
  destruct (failed_map_resources _ _ _ _ _ _ _ _ _ _ _ _ dry Link Exec Fair Context
    (Mem.unchanged_on_trans _ _ _ _ Memory Same) ltac:(intros; rewrite Perm; apply Access) Init)
    as (rb & flag & m & Run & Flag & Saved & Layout & Result & R & B & Sid & Map & All & Diag & Cleanup).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair
    (failed_mapping_steps program outer le te dry m rb Link Run Saved) (S j) Reply) as (q & Later' & At & Step).
  destruct (single_root_resources_trans _ _ _ Frame (single_root_resources_trans _ _ _ Post Step))
    as (Input & _ & K & _ & Desc & _).
  assert (Valid : fd <> Int.mone) by (intro Eq; subst fd; change (0 <= -1)%Z in Pos; lia).
  destruct (fair_map_close points program call run ep le te m q rb flag fd Link Exec Fair At Layout Diag Run Flag
    (PTree.gss _ _ _) Valid ltac:(unfold te, main_output_regs; repeat rewrite PTree.gso by discriminate; exact Result)
    R B Sid Map All ltac:(now rewrite K,Lib) (eq_trans Desc Handle))
    as (u & last & ts & End & Done & (Disk & _ & Shut & Alloc & _ & Clear & _) & Eff & Code).
  apply (map_exit_safe _ _ _ _ ep u Exec Distinct).
  apply (Cleanup u last ts Eff Code Done); [now rewrite Disk, Input|now rewrite Shut,K,Lib|now rewrite Alloc,K,Lib|exact Clear].
Qed.

Theorem failures_after_mmap points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    mapped_entry points program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Next. apply failures_after_truncate. intros program call conf records run Link Exec Allowed Failed Valid At.
  destruct (map_choice_safe _ _ _ _ _ _ Link Exec Allowed At) as [Done|Mmap].
  - exact Done.
  - exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid Mmap).
Qed.
