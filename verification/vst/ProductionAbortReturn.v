From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential MainClight MainAbortCall MainAbortStack MainAbortReturn
  ProductionExecution ProductionRootKernel ProductionStartupFrame ProductionMainChildren ProductionCleanupWarning
  ProductionFirstFork ProductionFirstAbort ProductionInitializeClosed ProductionSoloPath.
From SemFlow Require ConfigActors ConfigInit ConfigTask Input MainClose MainIpcReturn MainChildEntry MainChildCounts
  MainReapFinish MainSharedInit MainWait ProductionDiagnostics ProductionMainRead ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

Definition empty_return call conf records run :=
  exists n w view jm le regs rb cfg flag eb eo sid actors tasks,
  let k := MainIpcReturn.children_cont outer le regs (shared_block view) (Input.capacity conf) sid in
  attached_root call w (at_state run n) /\ root_alone call (Vptr eb eo) (Returnstate (Vint Int.mone) k (m_dry jm)) w /\
  mapping w = Some view /\ import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
  abort_context call conf records run n view le regs rb cfg flag eb eo sid actors tasks /\
  abort_cells (shared_block view) le rb cfg flag eb eo sid conf actors tasks true (m_phi jm).

Lemma abort_context_preserved call conf records run n j view le regs rb cfg flag eb eo sid actors tasks :
  abort_context call conf records run n view le regs rb cfg flag eb eo sid actors tasks ->
  attached_resources (at_state run n) (at_state run j) ->
  abort_context call conf records run j view le regs rb cfg flag eb eo sid actors tasks.
Proof.
  intros Context (Writer & _ & Disk & Lib & Ledger & Handle & _ & Sem & _).
  unfold abort_context. cbn zeta. rewrite Writer, Disk, Lib, Ledger, Handle, Sem. exact Context.
Qed.

Theorem empty_abort_returns points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> empty_abort call conf records run ->
  empty_return call conf records run.
Proof.
  intros Link Exec Fair (n & w & view & jm & le & regs & rb & cfg & flag & eb & eo & sid & actors & tasks & children & producers & status & te &
    At & Alone & Map & Sync & Context & C & P & S & Flag & Own).
  pose proof Context as Facts.
  destruct Facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Private & _ & _ & Bounds & _).
  set (b := shared_block view) in *. set (cap := Input.capacity conf).
  set (k := MainIpcReturn.children_cont outer le regs b cap sid).
  set (ve := MainChildEntry.child_env children producers status).
  set (counts := [MainClose.vint (Input.pa_count conf); MainClose.vint (Input.pb_count conf)]).
  set (rest := (MainClose.run_args Tsh (ptr rb) (ptr b) sid * (MainSharedInit.capacity_at cap (ptr cfg) *
    (main_aux b le * workload_resources cfg conf actors tasks * TT)))%logic).
  set (F := cleanup_owned b eb eo (MainSharedInit.initialized_shared cap (ptr b) * rest)%logic).
  assert (Valid : Mem.valid_block (m_dry jm) b).
  { eapply (initialized_shared_valid jm b cap (spawn_stack children producers status conf *
      cleanup_owned b eb eo (failure_cells b le rb cfg flag sid false conf actors tasks))%logic).
    eapply WritevMemory.use_derives; [|exact Own]. unfold abort_cells,cleanup_owned,cap. cancel. }
  set (payload := (spawn_args cfg conf * (ConfigActors.actor_array actors (ptr cfg) *
    (ConfigInit.vacant_actors (Zlength actors) (ptr cfg) * (ConfigTask.task_table tasks (ptr cfg) *
      (ConfigTask.task_texts tasks * (ProductionConfigStorage.initial_config_padding cfg *
        ConfigOwned.heap_ids (ConfigTask.known_allocations tasks)))))))%logic).
  set (T := (MainChildCounts.producers_at producers counts * (MainChildEntry.child_status_uninit status *
    (MainReapFinish.reaped_flag flag false * cleanup_owned b eb eo (MainSharedInit.initialized_shared cap (ptr b) *
      (MainClose.run_args Tsh (ptr rb) (ptr b) sid * (MainSharedInit.capacity_at cap (ptr cfg) *
      (main_aux b le * payload * TT)))))))%logic).
  destruct (abort_empty_returns program (abort_cont k ve te) jm rb cfg children view (Zlength actors) T
    Link eq_refl ltac:(lia) Valid Sync) as (mid & Aborted & Current & Returned).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold spawn_stack,abort_cells,failure_cells,T,payload,cleanup_owned,
      workload_resources,ConfigActors.actor_table,spawn_args,counts,cap. cancel. }
  destruct (abort_reaped_returns program k children producers status flag te mid view MainChildEntry.empty_pids counts Vundef false F
    Link eq_refl Flag C P S Private Current) as (after & Exit & Import & Frame).
  { eapply WritevMemory.use_derives; [|exact Returned]. unfold T,payload,F,rest,cleanup_owned,MainChildEntry.child_status_uninit,data_at_,
      workload_resources,ConfigActors.actor_table,spawn_args. cancel. }
  assert (Path : Smallstep.star ordinary_view_step (globalenv program)
    (abort_request k ve te rb cfg children (m_dry jm),mapping w) E0 (Returnstate (Vint Int.mone) k (m_dry after),mapping w)).
  { rewrite Map. eapply Smallstep.star_trans; [exact Aborted|exact Exit|reflexivity]. }
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone Path) as (j & final & _ & _ & Root & Only & R & M & _).
  exists j,final,view,after,le,regs,rb,cfg,flag,eb,eo,sid,actors,tasks.
  refine (conj Root (conj Only (conj (eq_trans M Map) (conj Import (conj _ _))))).
  - eapply abort_context_preserved; eassumption.
  - eapply WritevMemory.use_derives; [|exact Frame]. unfold abort_cells,failure_cells,F,rest,cleanup_owned,cap,b. cancel.
Qed.
