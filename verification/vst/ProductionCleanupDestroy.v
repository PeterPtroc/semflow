From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore MainClight ProductionExecution ProductionSingleRoot ProductionMainChildren
  ProductionMainReject ProductionMapClose ProductionCleanupFree ProductionCleanupWarning ProductionCleanupRoot
  ProductionInitializeClosed ProductionDestroyFrame ProductionMainStack ProductionConfigDestroy.
From SemFlow Require ConfigOwned ConfigReadCaller ConfigReadState ConfigTask Input MainClose MainReapFinish MainWait
  ProductionMainSignal ProductionDiagnostics ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Open Scope nat_scope.

Definition failure_tail le b rb flag sid yes :=
  (MainClose.run_args Tsh (ptr rb) (ptr b) sid * (MainReapFinish.reaped_flag flag yes * main_aux b le))%logic.

Definition stack_entry call run n :=
  exists region jm le te ep b rb cfg flag sid yes,
    let s := at_state run n in
    destroy_position call ep region (Returnstate Vundef (main_destroy_cont le te) (m_dry jm)) s /\
    (forall v, region = Some v -> shared_block v = b) /\
    (cleanup_available run -> region = None /\ semaphore_set (host_of s) = None) /\
    output_handle s = None /\ allocations (libc s) = [] /\
    main_layout le /\ PTree.get _run le = Some (rb,MainClose.t_run) /\ PTree.get _config le = Some (cfg,MainClose.t_config) /\
    PTree.get _all_reaped le = Some (flag,tbool) /\ failed_result te /\ rb <> b /\ cfg <> b /\ flag <> b /\
    stack_with_flag le b cfg rb flag sid yes (m_phi jm).

Theorem fair_failure_destroy points program call conf records run n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> destroy_entry call conf records run n ->
  exists j, n <= j /\ stack_entry call run j /\ acquired_resources (at_state run j) = acquired_resources (at_state run n).
Proof.
  intros Link Exec Fair (region & jm & le & te & ep & b & rb & cfg & flag & sid & yes & actors & tasks & Root & Sync & Block &
    Removed & Active & Closed & Heap & Prefix & Unique & Private & Layout & Run & Config & Flag & Status & Rb & Cfg & Reaped & Cells).
  destruct (ConfigReadCaller.reader_prefix_task_table_bounds _ _ Prefix) as [Bounds Extents].
  cbn [ConfigReadState.phase_tasks] in Bounds, Extents.
  set (tail := failure_tail le b rb flag sid yes).
  set (entries := map ConfigTask.slot tasks) in *.
  assert (Own : (TT * (ConfigOwned.owned (map ConfigOwned.id_storage entries) *
    config_cells cfg tail conf actors tasks))%logic (m_phi jm)).
  { apply prepare_config; [exact Extents|]. eapply WritevMemory.use_derives; [|exact Cells].
    unfold failure_cells,tail,failure_tail. cancel. }
  assert (Size : (0 <= Zlength entries <= 100)%Z) by (unfold entries; now rewrite Zlength_map).
  assert (Positive : Forall (fun t => (0 < ConfigOwned.id_size (ConfigOwned.id_storage t))%Z) entries).
  { unfold entries. apply Forall_map. eapply Forall_impl; [|exact Extents].
    intros x Len. change (0 < ConfigOwned.id_size (ConfigTask.entry_location x))%Z. rewrite (Len : ConfigTask.entry_extent x).
    pose proof (Zlength_nonneg (ConfigTask.key x)). lia. }
  assert (Ids : map ConfigOwned.id_storage entries = ConfigTask.known_allocations tasks) by
    (unfold entries, ConfigTask.known_allocations, ConfigTask.entry_location; now rewrite map_map).
  unfold ConfigReadState.phase_ids in Heap, Unique, Private. cbn [ConfigReadState.phase_tasks] in Heap, Unique, Private.
  rewrite <- Ids in Heap, Unique, Private.
  assert (Safe : private_ids region (map ConfigOwned.id_storage entries)).
  { split; [exact Unique|]. rewrite Forall_forall. intros a In v Eq. rewrite (Block v Eq). exact (Private a In). }
  pose proof (close_destroy_path _ le te (m_dry jm) _ Link Config
    (ProductionMainSignal.main_global_slot le destroy_symbol Layout eq_refl)) as Path.
  destruct (destroy_advance points program call run ep region _ _ Link Exec Fair Path n (conj Root (conj Sync Active)))
    as (i & Earlier & At & _ & _ & Lib & Acq & Handle & _ & Sem & _).
  destruct (scheduled_destroy_returns (private_release region) program run (main_destroy_cont le te) cfg Ptrofs.zero entries
    (config_residue cfg tail conf actors tasks) Link (destroy_position call ep region)
    (fun s t => destroy_advance _ _ _ _ _ _ s t Link Exec Fair)
    (fun a rest k start F idx => fair_cleanup_free _ _ _ _ _ _ a rest k start F idx Link Exec Fair)
    I Size Positive jm i At (eq_trans (f_equal input_stream Lib) (proj2 (proj2 (proj2 (proj2 (proj2 Root))))))
    (eq_trans Handle Closed) (eq_trans (f_equal allocations Lib) Heap) Safe Own)
    as (j & final & J & End & Shut & Clear & Empty & _ & Keep & _ & _ & Acq' & Sem').
  pose proof (recover_config cfg tail conf actors tasks final Keep) as Stack.
  exists j. split; [lia|]. split; [|exact (eq_trans Acq' Acq)].
  exists region,final,le,te,ep,b,rb,cfg,flag,sid,yes. cbn zeta. rewrite Sem',Sem.
  refine (conj End (conj Block (conj Removed (conj Clear (conj Empty (conj Layout (conj Run (conj Config
    (conj Flag (conj Status (conj Rb (conj Cfg (conj Reaped _))))))))))))).
  eapply WritevMemory.use_derives; [|exact Stack]. unfold stack_with_flag,tail,failure_tail. cancel.
Qed.
