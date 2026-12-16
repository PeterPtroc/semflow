From Coq Require Import Lia List Relation_Operators ZArith.
From compcert Require Import AST Clight Events Integers Maps Memdata Memory Smallstep Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot ProductionMainOutput
  MainMapRequest MainMmap MmapGuard MainClight.
From SemFlow Require ClightLocal ClightStackInit MainClose ProcessSequential ProductionMainRead ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma failed_mapping_reply ledger writer points call ep k le te m s local :
  single_root_with_writer ledger writer call ep (waiting_for_mmap k le te m) s ->
  clight_production_fragment (host_of s) (root_pid call) MappingFailed local ->
  let after := project_kernel (linux points) s (ProcessAction (root_pid call) MappingFailed)
    (timed_host local (monotonic_now (runtime s)) (pending_sleeps (runtime s))) in
  exists dry err, set_errno (process None ep (Running (waiting_for_mmap k le te m))) m err = Some dry /\
    single_root_with_writer ledger writer call ep (mmap_replied k le te dry map_failed_value) after /\
    single_root_resources s after.
Proof.
  intros Root (linked & Link & Schedule). cbn zeta.
  inversion Schedule as [orig effects who p st synced op lifetime view Found Live Imported Reduce Export]; subst.
  rewrite (root_processes _ _ _ _ Root), PTree.gss in Found.
  injection Found as <-. cbn [life] in Live. injection Live as <-.
  rewrite (root_no_mapping _ _ _ _ Root) in Imported. cbn [import_shared] in Imported. injection Imported as <-.
  change (with_mem (waiting_for_mmap k le te m) m) with (waiting_for_mmap k le te m) in Reduce.
  inversion Reduce; subst.
  cbn [reconcile state_mem] in Export. rewrite (root_no_mapping _ _ _ _ Root) in Export.
  cbn [export_shared] in Export. injection Export as <-.
  do 2 eexists. split; [eassumption|]. unfold project_kernel, merge_runtime. rewrite (root_not_detached _ _ _ _ Root).
  cbn [kernel_acquisitions]. rewrite app_nil_r. split; [constructor|repeat split].
  - exact (root_invocation _ _ _ _ Root).
  - change (PTree.set (root_pid call) (process None ep (Running (mmap_replied k le te m' map_failed_value))) (processes (host_of s)) =
      PTree.set (root_pid call) (process None ep (Running (mmap_replied k le te m' map_failed_value))) (PTree.empty _)).
    rewrite (root_processes _ _ _ _ Root), PTree.set2. reflexivity.
  - reflexivity.
  - exact (root_no_timer _ _ _ _ Root).
  - exact (root_active_output _ _ _ _ Root).
  - reflexivity.
  - exact (root_input_ledger _ _ _ _ Root).
Qed.

Lemma unmapped_steps ge src tr dst :
  star ProcessSequential.ordinary_view_step ge src tr dst -> snd src = None ->
  ClightStackInit.ordinary_steps ge (fst src) (fst dst).
Proof.
  intros Steps. induction Steps as [s|s t1 q t2 r t Hstep Htail IH Htr]; intro Empty.
  - apply rt1n_refl.
  - inversion Hstep as [a b region next synced IM Move EX]; subst.
    cbn [snd] in Empty. subst region. cbn [import_shared] in IM. injection IM as <-.
    cbn [export_shared] in EX. injection EX as <-.
    eapply rt1n_trans; [|exact (IH eq_refl)]. cbn [fst]. destruct a; exact Move.
Qed.

Lemma failed_mapping_steps program k le te m updated rb :
  ProgramLink.linked = Some program -> PTree.get _run le = Some (rb, MainClose.t_run) ->
  Mem.store Mptr m rb 0 map_failed_value = Some updated ->
  ClightStackInit.ordinary_steps (Clight.globalenv program)
    (mmap_replied k le te m map_failed_value) (at_mmap_error k le te updated).
Proof.
  intros Link Run Store.
  pose proof (main_mmap_reply_reaches_guard _ k le te m updated rb map_failed_value None
    Link Run (or_introl eq_refl) Store eq_refl eq_refl) as Path.
  eapply ProductionMainRead.ordinary_steps_trans; [exact (unmapped_steps _ _ _ _ Path eq_refl)|].
  eapply rt1n_trans; [apply failed_guard_uses_stock_step, PTree.gss|apply rt1n_refl].
Qed.
