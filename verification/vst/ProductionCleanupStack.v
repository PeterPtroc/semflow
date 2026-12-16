From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore MainClight ProductionExecution ProcessSequential ProductionRootKernel
  ProductionSingleRoot ProductionMainChildren ProductionMainReject ProductionCleanupRoot ProductionCleanupDestroy
  ProductionMainStack ProductionMainDestroy ProductionSoloPath.
From SemFlow Require ClightLocal MainClose MainWait ProcessStackView ProductionDiagnostics ProductionMainRead
  ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma private_stack_ranges ge le b cfg rb flag sid yes jm :
  main_layout le -> PTree.get _run le = Some (rb,MainClose.t_run) -> PTree.get _config le = Some (cfg,MainClose.t_config) ->
  PTree.get _all_reaped le = Some (flag,tbool) -> rb <> b -> cfg <> b -> flag <> b ->
  stack_with_flag le b cfg rb flag sid yes (m_phi jm) ->
  Forall (fun r => fst (fst r) <> b) (blocks_of_env ge le).
Proof.
  intros Layout Run Config Flag Rb Cfg Reaped Own.
  assert (Slots : (main_aux b le * TT)%logic (m_phi jm)).
  { rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Own]. unfold stack_with_flag. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct Slots as (w & rest & Join & (action & info & [(Action & Info & _ & A & I) Aux]) & _).
  unfold blocks_of_env. rewrite Forall_map,Forall_forall. intros [id [addr ty]] Binding.
  apply PTree.elements_complete in Binding. specialize (Layout id). rewrite Binding in Layout. symmetry in Layout.
  change (PTree.get id ProductionMainRead.main_types = Some ty) in Layout.
  apply PTree.elements_correct in Layout. rewrite ProductionMainStack.stack_types in Layout.
  change (addr <> b). destruct Layout as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as <- <-; congruence.
Qed.

Lemma mapped_main_return program le te m after status view :
  PTree.get _result te = Some (Vint status) -> Mem.free_list m (blocks_of_env (globalenv program) le) = Some after ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after ->
  Smallstep.star ordinary_view_step (globalenv program) (Returnstate Vundef (main_destroy_cont le te) m,Some view) E0
    (Returnstate (Vint status) Kstop after,Some view).
Proof.
  intros Status Free Sync Post. unfold main_destroy_cont.
  eapply Smallstep.star_left with (s2 := (State ProductionMainRead.main_code Sskip
    (Kseq ProductionMainReject.return_result (Kseq ProductionMainRead.main_tail Kstop)) le te m,Some view)) (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply OrdinaryViewStep; [exact Sync|apply ClightLocal.step_returnstate|exact (shared_snapshot_round_trip _ _ _ Sync)].
  - eapply Smallstep.star_left with (s2 := (State ProductionMainRead.main_code ProductionMainReject.return_result
      (Kseq ProductionMainRead.main_tail Kstop) le te m,Some view)) (t1 := E0) (t2 := E0); [| |reflexivity].
    + eapply OrdinaryViewStep; [exact Sync|apply ClightLocal.step_skip_seq|exact (shared_snapshot_round_trip _ _ _ Sync)].
    + apply Smallstep.star_one. eapply OrdinaryViewStep; [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Post)].
      eapply ClightLocal.step_return_1 with (v := Vint status); [now apply eval_Etempvar|reflexivity|exact Free].
Qed.

Theorem fair_failure_stack points program call run n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> stack_entry call run n ->
  exists j, (n <= j)%nat /\ acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    main_return call (at_state run j) Int.one /\ (cleanup_available run -> live_resources call (at_state run j) = []).
Proof.
  intros Link Exec Fair (region & jm & le & te & ep & b & rb & cfg & flag & sid & yes &
    ((Launch & Only & Map & Idle & Mode & Shut) & Sync & Writer) & Block & Clear & NoFd & Empty &
    Layout & Run & Config & Flag & Status & Rb & Cfg & Reaped & Stack).
  destruct (free_stack_with_flag _ _ _ _ _ _ _ _ _ Link Layout Run Config Flag Stack) as (after & Free).
  set (final := Returnstate (Vint Int.one) Kstop after).
  assert (Exit : forall s, root_alone call ep final (host_of s) -> main_return call s Int.one).
  { intros s Root. exists (process None ep (Running final)),after. unfold current_process,root_alone in *.
    rewrite Root,PTree.gss. repeat split. }
  destruct region as [view|].
  - pose proof (private_stack_ranges (globalenv program) _ _ _ _ _ _ _ _ Layout Run Config Flag Rb Cfg Reaped Stack) as Ranges.
    rewrite <- (Block view eq_refl) in Ranges.
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Ranges Free Sync) as Post.
    pose proof (mapped_main_return _ _ _ _ _ _ _ Status Free Sync Post) as Path.
    rewrite <- Map in Path.
    assert (At : attached_root call (host_of (at_state run n)) (at_state run n)) by (constructor;assumption || reflexivity).
    destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Only Path)
      as (j & w & _ & J & End & Alone & (_ & _ & _ & _ & Ledger & _) & _).
    rewrite <- (attached_host _ _ _ End) in Alone. exists j. split; [exact J|]. split; [exact Ledger|].
    split; [exact (Exit _ Alone)|]. intro Good. destruct (Clear Good) as [Bad _]. discriminate Bad.
  - assert (At : ProductionCloseReply.final_root None call ep (Returnstate Vundef (main_destroy_cont le te) (m_dry jm)) (at_state run n))
      by (constructor; [exact Launch|exact Only|exact Map|exact Idle|exact Writer|exact Mode|exact I]).
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair
      (main_returns_result_after_destroy _ _ _ _ _ _ Status Free) n At)
      as (j & J & End & _ & _ & Lib & Ledger & H & _ & Sem & _).
    exists j. split; [exact J|]. split; [exact Ledger|]. split; [exact (Exit _ (root_processes _ _ _ _ End))|].
    intro Good. eapply final_root_empty; [exact End|rewrite Lib;exact Shut|rewrite H;exact NoFd|rewrite Lib;exact Empty|].
    rewrite Sem. exact (proj2 (Clear Good)).
Qed.
