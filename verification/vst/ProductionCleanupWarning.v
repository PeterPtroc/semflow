From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupReplies ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionTraceStorage ProductionMainLiterals ProductionReportReturn ProductionMainChildren
  ProductionCleanupRoot ProductionCleanupReport ProductionMapClose.
From SemFlow Require ConfigWords MainCreateFailure MainMmap ProcessLinuxFile ProductionMainSignal
  ProductionReadStat ProductionDiagnostics ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainMmap.linked_main.

Definition cleanup_frame a b := writer_frame a b /\ semaphore_set (host_of b) = semaphore_set (host_of a).
Lemma cleanup_control a b : attached_resources a b -> cleanup_frame a b.
Proof. intro F. split; [exact (attached_writer_frame _ _ F)|]. destruct F as (_ & _ & _ & _ & _ & _ & _ & Sem & _). exact Sem. Qed.
Lemma cleanup_join a b c : cleanup_frame a b -> cleanup_frame b c -> cleanup_frame a c.
Proof. intros [W S] [V T]. exact (conj (join_writer_frame _ _ _ W V) (eq_trans T S)). Qed.
Definition cleanup_owned b eb eo F := (errno_bytes eb eo * (reserved_trace b (Vptr eb eo) * F))%logic.
Definition failed_result le := PTree.get _result le = Some (Vint Int.one).
Definition cleanup_reply v jm eb eo := v = Int.zero \/ (v = Int.mone /\ exists old,
  Mem.load Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) = Some (Vint old)).

Theorem fair_cleanup_warning points program call run region b eb eo le te k id len label v jm F n :
  let m := m_dry jm in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  In (id,ConfigWords.bytes label) main_texts -> PTree.get (MainMmap.main_rename id) ProductionMainRead.main_types = None ->
  region_private region eb -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared region m = Some m -> cleanup_owned b eb eo F (m_phi jm) ->
  cleanup_root call ep region (State code (check_warning id len v) k le te m) (at_state run n) ->
  cleanup_reply v jm eb eo -> (v = Int.zero -> failed_result te) ->
  exists j ready regs, (n <= j)%nat /\ cleanup_root call ep region (State code Sskip k le regs (m_dry ready)) (at_state run j) /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    failed_result regs /\ PTree.get _output_fd regs = PTree.get _output_fd te /\ cleanup_frame (at_state run n) (at_state run j).
Proof.
  intros m ep Link Exec Fair Layout Listed Global Private Align Sync Own At [->|(-> & old & Load)] Status.
  - exists n,jm,te. refine (conj (le_n _) (conj At (conj Sync (conj Own (conj (Status eq_refl) (conj eq_refl _)))))).
    apply cleanup_control. repeat split.
  - assert (Image : trace_image program ep m).
    { eapply (storage_image program ep jm (errno_bytes eb eo * F)%logic Link).
      eapply WritevMemory.use_derives; [|exact Own]. unfold cleanup_owned,reserved_trace,ep. entailer!. }
    destruct (main_literal _ _ _ _ _ Link Image Listed) as (Symbol & Text & _).
    set (cont := Kcall None code le te (Kseq reset_result k)).
    assert (Path : ProcessLinuxFile.unchanged_c_steps (globalenv program)
      (State code (check_warning id len Int.mone) k le te m)
      (Callstate ProductionReadStat.perror_external [text_ptr program id] cont m)).
    { eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_seq|reflexivity]|].
      exact (MainCreateFailure.control_perror_site _ _ _ _ _ _ _ _ Link
        (ProductionMainSignal.main_global_slot le _perror Layout eq_refl)
        (ProductionMainSignal.main_global_slot le _ Layout Global) Symbol). }
    destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Sync Path) as (t & T & Site & First).
    destruct (fair_cleanup_perror points program call run region eb eo _ cont jm label old t _
      Link Exec Fair Site Private Sync Text Load Align Own) as (i & ready & I & Here & Import & Kept & W & S).
    destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Import (reset_exit_status _ _ _ _ _))
      as (j & J & End & Last).
    exists j,ready,(PTree.set _result (Vint Int.one) te). split; [lia|].
    refine (conj End (conj Import (conj Kept (conj (PTree.gss _ _ _) (conj _ _))))).
    + rewrite PTree.gso by discriminate. reflexivity.
    + exact (cleanup_join _ _ _ (cleanup_control _ _ First) (cleanup_join _ _ _ (conj W S) (cleanup_control _ _ Last))).
Qed.
