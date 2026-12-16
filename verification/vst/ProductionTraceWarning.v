From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupTrace MainUnusedCleanup ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupWarning ProductionCleanupRemove
  ProductionUnusedUnmap ProductionUnmap ProductionUnmapPath ProductionWriteSite.
From SemFlow Require ClightLocal MainClose MainMmap MainRemoveReplies ProcessLinuxFile ProductionDiagnostics
  ProductionMainRead ProductionSoloIO ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma after_trace_guard p le te rb b m : ProgramLink.linked = Some p ->
  PTree.get _run le = Some (rb,MainClose.t_run) -> Mem.load Mptr m rb 0 = Some (ptr b) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv p) (State code Sskip MainRemoveReplies.unmap_tail le te m)
    (State code unmap_guard unmap_tail le (PTree.set _t'17 (ptr b) te) m).
Proof.
  intros Link Run Shared. unfold MainRemoveReplies.unmap_tail.
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq|reflexivity]|].
  do 3 (eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_seq|reflexivity]|]).
  eapply Relation_Operators.rt1n_trans; [split|].
  - eapply ClightLocal.step_set with (v := ptr b). eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full);
      [now apply MainMmap.eval_run_shared|apply deref_loc_value with (chunk := Mptr); [reflexivity|exact Shared]].
  - reflexivity.
  - eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq|reflexivity]|].
    apply Relation_Operators.rt1n_refl.
Qed.

Theorem fair_failed_trace points program call run origin view eb eo le te rb fd out jm F v n :
  let ep := Vptr eb eo in let b := shared_block view in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le -> failed_result te ->
  PTree.get _run le = Some (rb,MainClose.t_run) -> PTree.get _output_fd te = Some (Vint fd) ->
  eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> mapped_length view = SharedInit.shared_size ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> cleanup_owned b eb eo F (m_phi jm) ->
  (forall j, cleanup_owned b eb eo F (m_phi j) -> Mem.load Mptr (m_dry j) rb 0 = Some (ptr b)) ->
  write_site call origin view ep fd out (Returnstate (Vint v) (cleanup_trace_cont outer le te b) (m_dry jm)) (at_state run n) ->
  cleanup_reply v jm eb eo ->
  exists j ready regs, let s := at_state run j in
    attached_root call (host_of s) s /\ root_alone call ep (munmap_request view unmap_size (unmap_reply le regs b) (m_dry ready)) (host_of s) /\
    mapping (host_of s) = Some view /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    cleanup_owned b eb eo F (m_phi ready) /\ failed_result regs /\ PTree.get _output_fd regs = Some (Vint fd) /\
    allocations (libc s) = allocations (libc origin) /\ acquired_resources s = acquired_resources origin /\
    output_handle s = output_handle origin /\ semaphore_set (host_of s) = semaphore_set (host_of origin).
Proof.
  intros ep b Link Exec Fair Layout Status Run Fd Private Align Size Sync Own Read
    [Root Only Map (Active & Disk & _ & Lib & Ledger & Handle & _ & Sem & _)] Reply.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair (attached_cleanup _ _ _ _ _ _ Root Only Map)
    Sync (MainRemoveReplies.trace_checked _ _ _ _ _ _)) as (h & _ & Here & First).
  destruct (fair_cleanup_warning points program call run (Some view) b eb eo le _ _ _ _ "write output"%string v jm F h
    Link Exec Fair Layout ltac:(do 20 right; left;reflexivity) eq_refl ltac:(intros z [= <-]; exact Private) Align Sync Own Here Reply)
    as (t & ready & regs & _ & (Launch & Alone & View & Idle & Det & Closed) & Refresh & Kept & Result & Out & Middle).
  { intro Ok. unfold failed_result,MainRemoveReplies.tested_trace,cleanup_trace_regs. repeat rewrite PTree.gso by discriminate. exact Status. }
  unfold MainRemoveReplies.tested_trace,cleanup_trace_regs in Out. repeat rewrite PTree.gso in Out by discriminate.
  destruct (cleanup_join _ _ _ (cleanup_control _ _ First) Middle) as ((A & _ & D & _ & Ids & L & H & _) & S).
  set (s := at_state run t) in *.
  assert (Site : write_site call s view ep fd out (State code Sskip MainRemoveReplies.unmap_tail le regs (m_dry ready)) s).
  { constructor; [now constructor|exact Alone|exact View|]. unfold ProductionSoloIO.written_frame. rewrite A,D,Active,Disk. repeat split. }
  destruct (fair_mapped_unmap_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Layout Run (PTree.gss _ _ _)
    (Read ready Kept) Size Refresh Site eq_refl (after_trace_guard _ _ _ _ _ _ Link Run (Read ready Kept)))
    as (j & _ & [Attached Single M (_ & _ & _ & Library & Acq & Open & _ & SetEq & _)]).
  exists j,ready,(PTree.set _t'17 (ptr b) regs). cbn zeta.
  refine (conj Attached (conj Single (conj M (conj Refresh (conj Kept _))))).
  unfold failed_result. rewrite !PTree.gso by discriminate. rewrite Library,Ids,Lib,Acq,L,Ledger,Open,H,Handle,SetEq,S,Sem.
  exact (conj Result (conj (eq_trans Out Fd) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
Qed.
