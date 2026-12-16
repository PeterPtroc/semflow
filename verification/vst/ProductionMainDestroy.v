From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionCleanupPaths ProductionCollectLoop ProductionExecution
  ProductionFairCollection ProductionMainReturn ProductionMainClose ProductionDestroyFrame ProductionMainStack
  ProductionCloseReply ProductionSingleRoot ProductionMainReject ProductionTimeline.
From SemFlow Require ConfigOwned ConfigReadCaller ConfigReadState ConfigTask Input MainClight MainWait Observation
  ProductionComposition ProductionConfigDestroy ProductionDiagnostics ProductionMainChildren ProgramLink.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation destroy := ProductionConfigDestroy.fair_config_destroy_returns.
Local Open Scope nat_scope.

Lemma final_root_empty call ep st s :
  final_root None call ep st s -> input_stream (libc s) = None -> output_handle s = None ->
  allocations (libc s) = [] -> semaphore_set (host_of s) = None -> live_resources call s = [].
Proof.
  intros Root Closed Clear Heap Sem. unfold live_resources.
  rewrite Closed, Clear, Heap, Sem, (root_no_mapping _ _ _ _ Root). cbn. rewrite app_nil_r.
  unfold child_resources. destruct (filter _ _) as [|[pid p] tail] eqn:Children; [reflexivity|].
  assert (Listed : In (pid,p) (filter (fun '(q,_) => negb (Pos.eqb q (root_pid call)))
    (PTree.elements (processes (host_of s))))) by (rewrite Children; now left).
  apply filter_In in Listed as [Found Other]. apply PTree.elements_complete in Found.
  cbn in Other. apply negb_true_iff, Pos.eqb_neq in Other.
  rewrite (root_processes _ _ _ _ Root), PTree.gso, PTree.gempty in Found by exact Other. discriminate Found.
Qed.

Theorem fair_main_success points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists start last f u j h t,
    let s := at_state run t in let events := interval f start last in
    ProductionMainTrace.cleanup_span points call run last u s /\
    start <= last /\ last < u < j /\ j < h < t /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    action_at run h = Some (ExternalEvent (root_pid call) ExternalOK) /\
    main_return call s Int.zero /\ live_resources call s = [] /\ disk_input s = input_image call /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    disk_output s = Some (csv_bytes (Observation.csv_rows 1 events)).
Proof.
  intros Link Exec Allowed Valid Healthy.
  destruct (fair_main_closed _ _ _ _ _ _ Link Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & le & regs & fd & u & j & h & i & jm & ts &
      Clean & Launch & First & Time & Later & (Caller & _ & _ & Layout & Run & Config & Flag) & Sid & Remove & Unmap & Close &
      At & Status & Frame & Closed & Clear & Sem & Heap & In & Shape & Normal & Disk).
  destruct (ConfigReadCaller.reader_prefix_task_table_bounds _ _ (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch))
    as [Bounds Extents]. cbn [ConfigReadState.phase_tasks] in Bounds, Extents.
  assert (Env : ProductionMainChildren.main_env (ProductionCollectLoop.caller c) = le) by (rewrite Caller; reflexivity).
  pose proof (prepare_destroy _ _ _ _ _ _ _ Env Extents Frame) as Own.
  set (entries := map ConfigTask.slot tasks) in *.
  assert (Size : (0 <= Zlength entries <= 100)%Z) by (unfold entries; now rewrite Zlength_map).
  assert (Positive : Forall (fun t => (0 < ConfigOwned.id_size (ConfigOwned.id_storage t))%Z) entries).
  { unfold entries. apply Forall_map. eapply Forall_impl; [|exact Extents].
    intros x Len. change (0 < ConfigOwned.id_size (ConfigTask.entry_location x))%Z. rewrite (Len : ConfigTask.entry_extent x).
    pose proof (Zlength_nonneg (ConfigTask.key x)). lia. }
  assert (Ids : map ConfigOwned.id_storage entries = ConfigTask.known_allocations tasks) by
    (unfold entries, ConfigTask.known_allocations, ConfigTask.entry_location; now rewrite map_map).
  pose proof (unique_text _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Unique. rewrite <- Ids in Unique, Heap.
  destruct (destroy ProductionConfigDestroy.physical_release points program call run (collector_errno c) (main_destroy_cont le ts)
    (config_addr c) Ptrofs.zero entries (destroy_frame c le sid conf actors tasks) Link Exec (proj1 Allowed) I
    Size Positive jm i At Closed Clear Heap Unique Own)
    as (q & final & Q & Returned & Shut & NoFd & Empty & _ & Keep & In1 & Out1 & Acq1 & Sem1).
  pose proof (recover_main_stack c le sid conf actors tasks final Keep) as Stack.
  destruct (free_main_stack _ _ _ _ _ _ _ _ Link Layout Run Config Flag Stack) as (after & Freed).
  pose proof (main_returns_result_after_destroy _ _ _ _ _ _ Status Freed) as Path.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec (proj1 Allowed) Path _ Returned)
    as (t & T & Done & (In2 & Out2 & Lib & Acq2 & Handle & _ & Sem2 & _)).
  exists start,last,f,u,j,h,t. cbn zeta. rewrite In2, Out2, In1, Out1.
  split; [eapply ProductionMainTrace.advance_cleanup; [exact Clean|now rewrite Acq2, Acq1]|].
  refine (conj First (conj Time (conj _ (conj Remove (conj Unmap (conj Close (conj _ (conj _
    (conj In (conj Shape (conj Normal Disk))))))))))); [lia| |].
  - exists (process None (collector_errno c) (Running (Returnstate (Vint Int.zero) Kstop after))), after.
    unfold current_process. rewrite (root_processes _ _ _ _ Done), PTree.gss. repeat split.
  - eapply final_root_empty; [exact Done|now rewrite Lib|now rewrite Handle|now rewrite Lib|now rewrite Sem2, Sem1].
Qed.
