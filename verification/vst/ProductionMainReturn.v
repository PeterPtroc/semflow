From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import ProductionAllocation ProductionBalanceScan ProductionCritical ProductionSpawn ProductionBalances ProductionCast ProductionCollectHistory
  ProductionCollectLoop ProductionCollectStart ProductionCollectedPool ProductionCollectedWorkers ProductionDrain
  ProductionExecution ProductionFairCollection ProductionFairReport ProductionGetLabels ProductionHeldEntry
  ProductionPublicOrigin ProductionPublicScan ProductionResults ProductionRootKernel ProductionSections ProductionTimeline
  ProductionObservedTimeline ProductionCoverage ProductionDenseRows ProductionReplayCuts ProductionSectionReplay.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionAfterChildren ProductionAdmission
  ProductionCollectLoop ProductionCollectFinish ProductionCritical ProductionDenseRows ProductionExecution
  ProductionFairCollection ProductionFamily ProductionLiveSet ProductionNormalHistory ProductionOutputReady ProductionRootKernel
  SharedInit ProductionSections ProductionSoloFrame ProductionSpawn ProductionTimeline.
From SemFlow Require ConfigReadPrefix Input MainClose MainIpcReturn Observation ProductionComposition
  ProductionDiagnostics ProductionMainChildren ProductionMainRead ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

(* Retain the schedule and the physical log witnesses for this very run through
   output, cleanup and return. *)
Definition run_history program call conf records run start last f :=
  exists c finish n sid actors tasks ids order final mark release st picked na nb live i,
    let b := shared_addr c in let cfg := config_addr c in
    let plan := fork_plan (root_pid call) ids actors records order picked in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
    root_alone call (collector_errno c) st (host_of (at_state run last)) /\
    get_labels run b sid conf records tasks last picked /\ balance run start plan (root_pid call) last = nil /\
    owner_path program run b cfg sid conf records tasks start last plan /\
    accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) /\
    history run b sid conf tasks start last na nb live i /\
    free_pool conf tasks (at_state run last) b sid na nb live i /\
    accounted_pool program b cfg tasks run conf records (balances run start plan) last na nb live i /\
    observed_timeline program call run conf records c start actors tasks ids last f /\
    counted_timeline call run start actors ids last f /\
    replay_cuts run conf c start sid tasks last f.

Definition saved_caller c le regs fd conf sid :=
  caller c = MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs (shared_addr c) (Input.capacity conf) sid /\
  PTree.get _output_fd regs = Some (Vint fd) /\ PTree.get _result regs = Some (Vint Int.one) /\
  ProductionMainChildren.main_layout le /\
  PTree.get _run le = Some (run_addr c, MainClose.t_run) /\ PTree.get _config le = Some (config_addr c, MainClose.t_config) /\
  PTree.get _all_reaped le = Some (flag_addr c, tbool).

Theorem fair_main_return points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f i le regs fd j st values na nb live,
    let s := at_state run j in let w := host_of s in let b := shared_addr c in
    (respects_view points -> timeline s = timeline (at_state run last)) /\
    acquired_resources s = acquired_resources (at_state run last) /\
    adjustments w = adjustments (host_of (at_state run last)) /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    ProductionPublicText.input_separation program (config_addr c) tasks (collector_errno c) /\
    start <= last < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    attached_root call w s /\ root_alone call (collector_errno c) st w /\ output_ready call fd tasks s /\
    semaphore_set w = Some (sid,values) /\ free_view conf tasks s b sid na nb live i /\
    (exists bytes, mapping w = Some (shared_view b bytes) /\ Z.of_nat (length bytes) = SharedInit.shared_size) /\
    ProductionBackingFrame.running_backing w b SharedInit.shared_size /\
    children_returned call run c sid conf actors tasks j /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records (interval f start last)) /\
    Observation.normal_timeline conf records (interval f start last) /\
    row_table program conf b (config_addr c) actors tasks ids (mapping w) i (interval f start last).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_normal_history _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & order & final & last & mark & release & st & picked &
      na & nb & live & i & f & Launch & Origin & Done & Alone & Labels & Paid & Owners & Scan & History & Free & Pool & Observed & Counts & Cuts & Shape & Normal & Rows).
  assert (Witness : run_history program call conf records run start last f).
  { exists c,finish,n,sid,actors,tasks,ids,order,final,mark,release,st,picked,na,nb,live,i.
    exact (conj Launch (conj Origin (conj Done (conj Alone (conj Labels (conj Paid (conj Owners
      (conj Scan (conj History (conj Free (conj Pool (conj Observed (conj Counts Cuts))))))))))))). }
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History)) as Times.
  assert (Apart : ProductionPublicText.input_separation program (config_addr c) tasks (collector_errno c)).
  { destruct Origin as ((_ & _ & _ & bytes & jm & ep & st0 & Only & _) & Inputs).
    assert (Found : current_process (at_state run start) (root_pid call) = Some (process None ep (Running st0))).
    { unfold current_process. unfold root_alone in Only. now rewrite Only, PTree.gss. }
    destruct (Inputs _ _ Found) as (before & (Base & _) & _).
    pose proof (proj1 (proj1 (proj2 Scan))) as Client.
    pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
    assert (Root : root_forks run (root_pid call) start last) by
      (intros ix p q B A; exact (proj1 (Window ix p q ltac:(lia) A))).
    eapply (deadline_inherited _ _ _ _ _ _ _ _ _ (fun _ _ ptr => ProductionPublicText.input_separation program (config_addr c) tasks ptr)
      Exec Only Client Root Base (fun _ _ _ H => H) last ltac:(lia) (root_pid call) (process None (collector_errno c) (Running st))).
    unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  pose proof Launch as [(le & regs & fd & Caller & Fd & Code & Layout & _ & Run & Config & Flag & Ready & _) _ _ _ _ _ _ _ _ _ _ _ _ _].
  destruct (collected_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec (proj1 Allowed) Healthy Launch Done Alone
    (proj1 Free)) as (u & v & Quiet & Later & _ & _ & Frame & (_ & _ & Backing) & Invocation & Idle & Return).
  destruct Frame as ((source & Only) & Active & Map & _ & Writer & _ & _ & Resources).
  pose proof (attached_ready _ _ _ _ _ (conj Writer Resources)
    (client_ready _ _ _ _ _ _ _ _ _ Exec (proj1 (proj1 (proj2 Scan))) Times Ready)) as Output.
  destruct Resources as (_ & _ & _ & Ledger & _ & _ & SetAt & Adjust).
  destruct (proj2 (proj2 Free)) as (bytes & raw & m & values & View & Sync & Queue & Count & SetLast & Balanced).
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,i,le,regs,fd,(S v),source,values,na,nb,live. cbn zeta.
  split; [exact Quiet|]. split; [exact Ledger|]. split; [exact Adjust|]. split; [exact Launch|]. refine (conj Apart (conj _ (conj _ (conj (live_set_id _ _ _ _ _ _ _ Exec SetLast) (conj _ (conj Only
    (conj Output (conj (eq_trans SetAt SetLast) (conj _ (conj _ (conj Backing (conj Return (conj (conj Witness Shape) (conj Normal _)))))))))))))).
  - lia.
  - exact (conj Caller (conj Fd (conj Code (conj Layout (conj Run (conj Config Flag)))))).
  - constructor; [reflexivity|exact Invocation|exact Idle|exact Active|exact (proj1 (proj2 (proj2 Output)))].
  - exists bytes,raw,m,values. exact (conj (eq_trans Map View) (conj Sync (conj Queue (conj Count (conj (eq_trans SetAt SetLast) Balanced))))).
  - rewrite Map. exact (proj1 (proj2 (proj1 Free))).
  - now rewrite Map.
Qed.
