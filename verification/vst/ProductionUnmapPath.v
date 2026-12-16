From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import MainClight MainCleanupTrace ProcessCore ProcessLinuxFile ProductionBatchRow
  ProductionCleanupPaths ProductionCollectLoop ProductionExecution ProductionMainHeader ProductionMainReturn
  ProductionRootKernel ProductionUnmap ProductionWriteSite.
From SemFlow Require ClightLocal Input MainClose MainMmap MainReapProducer MainWait MmapGuard ProductionDiagnostics
  ProductionMainRead ProductionMainReject ProductionMainSignal ProgramLink SharedInit TraceLockedEntry WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Definition unmap_types := [tptr tvoid; tulong].
Definition unmap_call := Scall (Some _t'14) (Evar _munmap (Tfunction unmap_types tint cc_default))
  [Etempvar _t'18 (tptr MainClose.t_shared); Esizeof MainClose.t_shared tulong].
Definition unmap_test := Sset _t'13 (Ecast (Ebinop Oeq (Etempvar _t'14 tint) ProductionMainReject.minus_one tint) tbool).
Definition unmap_action := Ssequence (Ssequence (Sset _t'18 MainMmap.run_shared) unmap_call) unmap_test.
Definition unmap_warning := match after_trace_cleanup with Ssequence (Ssequence _ w) _ => w | _ => Sskip end.
Definition after_unmap := match after_trace_cleanup with Ssequence _ t => t | _ => Sskip end.
Definition unmap_tail := Kseq unmap_warning (Kseq after_unmap outer).
Definition unmap_guard := MmapGuard.guard_stmt false _t'17 MainClose.t_shared unmap_action (ProductionMainReject.reset_flag _t'13).
Definition guard_regs le te b cap sid := PTree.set _t'17 (ptr b)
  (PTree.set _t'11 (Vint Int.zero) (PTree.set _t'12 (Vint Int.zero) (MainCleanupTrace.trace_regs outer le te b cap sid))).
Definition unmap_cont le te b cap sid := Kcall (Some _t'14) code le
  (PTree.set _t'18 (ptr b) (guard_regs le te b cap sid)) (Kseq unmap_test unmap_tail).
Definition unmap_size := Int64.repr SharedInit.shared_size.
Local Lemma linked_unmap : match ProgramLink.linked with Some p =>
  PTree.get _munmap (prog_defmap p) = Some (Gfun munmap_fn) /\
  @Ctypes.sizeof (globalenv p) MainClose.t_shared = SharedInit.shared_size | None => False end.
Proof. vm_compute. split; reflexivity. Qed.
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Lemma unmap_paths p c le te fd conf sid actors tasks jm bytes :
  ProgramLink.linked = Some p -> saved_caller c le te fd conf sid -> main_owned c sid conf actors tasks jm ->
  let b := shared_addr c in let cap := Input.capacity conf in let regs := guard_regs le te b cap sid in
  let path := unchanged_c_steps (globalenv p) in let m := m_dry jm in
  path (Returnstate (Vint Int.zero) (trace_cont c le te conf sid) m) (State code unmap_guard unmap_tail le regs m) /\
  path (State code unmap_action unmap_tail le regs m)
    (munmap_request (shared_view b bytes) unmap_size (unmap_cont le te b cap sid) m).
Proof.
  intros Link (_ & _ & _ & Layout & Run & _) Owned b cap regs path m.
  assert (Cell : (TraceLockedEntry.trace_shared_cell (ptr (run_addr c)) b * (MainReapFinish.reaped_flag (flag_addr c) true * TT))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact (proj2 (cleanup_cells _ _ _ _ _ _ Owned))].
    unfold b. cancel. }
  assert (Shared : forall ts, @Clight.eval_expr (globalenv p) le ts m MainMmap.run_shared (ptr b)).
  { intro ts. eapply eval_Elvalue with (loc := run_addr c) (ofs := Ptrofs.zero) (bf := Full).
    - apply MainMmap.eval_run_shared; assumption.
    - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact (TraceLockedEntry.read_shared_cell jm _ _ _ Cell)]. }
  pose proof linked_unmap as Found. rewrite Link in Found. destruct Found as [Fn Size].
  destruct (ProductionMainSignal.linked_function_value p le (PTree.set _t'18 (ptr b) regs) m _munmap unmap_types tint cc_default _
    (ProductionMainSignal.main_global_slot le _munmap Layout eq_refl) Fn) as (fn & Expr & Function).
  split.
  - eapply MainReapProducer.unchanged_trans; [exact (linked_main_continues_after_trace_success (globalenv p) outer le te b cap sid m)|].
    unfold main_after_trace_success. do 3 seq. control ltac:(eapply ClightLocal.step_set; apply Shared). skip. apply Relation_Operators.rt1n_refl.
  - unfold unmap_action. do 2 seq. control ltac:(eapply ClightLocal.step_set; apply Shared). skip.
    unfold unmap_call, munmap_request, unmap_cont. eapply Relation_Operators.rt1n_trans; [split|apply Relation_Operators.rt1n_refl]; [|reflexivity].
    eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := unmap_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + exact Expr.
    + unfold unmap_types. eapply eval_Econs with (v1 := ptr b); [apply eval_Etempvar, PTree.gss|reflexivity|].
      eapply eval_Econs; [apply eval_Esizeof|rewrite Size; reflexivity|constructor].
    + exact Function.
    + reflexivity.
Qed.

Theorem fair_unmap_request points program call run origin c le te fd conf sid actors tasks jm bytes out i :
  let b := shared_addr c in let v := shared_view b bytes in let m := m_dry jm in
  let site := write_site call origin v (collector_errno c) fd out in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> saved_caller c le te fd conf sid ->
  main_owned c sid conf actors tasks jm -> Z.of_nat (length bytes) = SharedInit.shared_size ->
  import_shared (Some v) m = Some m ->
  site (Returnstate (Vint Int.zero) (trace_cont c le te conf sid) m) (at_state run i) ->
  exists j, (i <= j)%nat /\ site (munmap_request v unmap_size (unmap_cont le te b (Input.capacity conf) sid) m) (at_state run j).
Proof.
  intros b v m site Link Exec Fair Caller Own Size Import Start.
  destruct (unmap_paths _ _ _ _ _ _ _ _ _ _ bytes Link Caller Own) as [Pre Post].
  destruct (write_site_control _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Start Import Pre) as (t & T & At).
  pose proof At as [Root Only Map File].
  set (w := host_of (at_state run t)). set (pid := root_pid call).
  set (regs := guard_regs le te b (Input.capacity conf) sid).
  set (pr := process None (collector_errno c) (Running (State code unmap_guard unmap_tail le regs m))).
  assert (Found : PTree.get pid (processes w) = Some pr).
  { unfold w, pid, root_alone in *. rewrite Only. apply PTree.gss. }
  assert (Nonempty : shared_bytes v <> nil).
  { change (bytes <> nil). intros ->. vm_compute in Size. discriminate Size. }
  pose proof (MmapGuard.mapped_guard_schedules (globalenv program) w pid pr code unmap_tail le regs m m v
    false _t'17 MainClose.t_shared unmap_action (ProductionMainReject.reset_flag _t'13) Found eq_refl Map Nonempty
    (PTree.gss _ _ _) ltac:(unfold w;rewrite Map; exact Import)) as Guard.
  destruct (fair_attached_root_follows_c_steps _ _ _ _ _ _ _ _ _ Link Exec Fair
    (Relation_Operators.rt1n_trans _ _ _ _ _ Guard (Relation_Operators.rt1n_refl _ _ _)) Root Only)
    as (u & st & U & Attached & Alone & Keep & _).
  assert (Next : site (State code unmap_action unmap_tail le regs m) (at_state run u)).
  { eapply site_framed; [exact At|exact Attached| |exact Keep|reflexivity].
    eapply root_alone_at; [exact Alone|apply PTree.gss]. }
  destruct (write_site_control _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Next Import Post) as (j & J & End).
  exists j. split; [lia|exact End].
Qed.
