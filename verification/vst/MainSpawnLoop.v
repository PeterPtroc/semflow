From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require predicates_hered.
From VST.veric Require juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait MainForkEntry MainForkReturn MainForkSchedule ProcessCore ProcessSequential.
From SemFlow Require ClightPrivateArray ConfigActors MainChildCounts MainChildEntry MainClose MainIpcReturn ProcessLinuxFile ProgramLink WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Notation app_pred := predicates_hered.app_pred.
Local Notation m_phi := juicy_mem.m_phi.
Local Notation m_dry := juicy_mem.m_dry.
Local Definition code := MainIpcReturn.linked_run_children.

(* The witnesses record the actual successful forks in order. Parent and
   child Clight segments use their own PIDs in the same scheduler. *)
Inductive spawn_path ge pid : Host -> list positive -> Host -> Prop :=
| SpawnFinished w after :
    scheduled_c_steps ge pid w after -> spawn_path ge pid w [] after
| SpawnNext w waiting forked recorded ready after child rest :
    scheduled_c_steps ge pid w waiting ->
    schedule clight_internal_step ge waiting pid (Forked child) forked ->
    scheduled_c_steps ge pid forked recorded ->
    scheduled_c_steps ge child recorded ready ->
    spawn_path ge pid ready rest after -> spawn_path ge pid w (child :: rest) after.

Definition worker_waiting w pid run cfg child i :=
  exists ep k ve te m, PTree.get child (processes w) = Some
    (process (Some pid) ep (Running (at_worker_call k ve te run cfg i m))).

(* This assertion describes the archived memory at the worker call point.
   The scheduler will import the current MAP_SHARED bytes on its next step. *)
Definition worker_waiting_with_snapshot w pid run cfg child i (P : mpred) :=
  exists ep k ve te jm, PTree.get child (processes w) = Some
    (process (Some pid) ep (Running (at_worker_call k ve te run cfg i (m_dry jm)))) /\
    app_pred (P * TT) (m_phi jm).

Theorem worker_snapshot_entails w pid run cfg child i (P Q : mpred) :
  seplog.derives (P * TT) (Q * TT) ->
  worker_waiting_with_snapshot w pid run cfg child i P ->
  worker_waiting_with_snapshot w pid run cfg child i Q.
Proof.
  intros Entail (ep & k & ve & te & jm & At & Own).
  exists ep, k, ve, te, jm. split; [exact At |].
  eapply WritevMemory.use_derives; eassumption.
Qed.

Theorem worker_snapshot_at_call w pid run cfg child i P :
  worker_waiting_with_snapshot w pid run cfg child i P -> worker_waiting w pid run cfg child i.
Proof.
  intros (ep & k & ve & te & jm & At & Own).
  exists ep, k, ve, te, (m_dry jm). exact At.
Qed.

(* This constructs a full spawn phase for any supplied successful PID
   sequence. Each new child is scheduled only through its worker call. *)
Theorem run_children_spawns_list program pid k ve view run cfg children count candidates F :
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let ge := globalenv program in
  ProgramLink.linked = Some program -> count <= 32 ->
  ve ! _fork = None -> ve ! _worker_run = None -> ve ! _children = Some (children, MainChildEntry.children_type) ->
  children <> shared_block view -> NoDup candidates ->
  (forall child, In child candidates -> Z.pos child <= Int.max_signed) ->
  forall w p te jm i ids,
    PTree.get pid (processes w) = Some p -> life p = Running (at_loop k ve te (m_dry jm)) ->
    (forall child, In child candidates -> PTree.get child (processes w) = None) ->
    0 <= i -> Zlength candidates = count - i ->
    mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
    te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _i = Some (counter i) ->
    app_pred (MainChildEntry.pid_table children ids * (actors * F)) (m_phi jm) ->
    exists after final te', spawn_path ge pid w candidates after /\
      PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
        (Running (State code Sskip k ve te' (m_dry final)))) /\
      te' ! _i = Some (counter count) /\
      (forall n child, nth_error candidates n = Some child -> worker_waiting_with_snapshot after pid run cfg child (i + Z.of_nat n) (actors * F)) /\
      (forall peer, peer <> pid -> ~ In peer candidates -> PTree.get peer (processes after) = PTree.get peer (processes w)) /\
      mapping after = Some view /\ semaphore_set after = semaphore_set w /\
      import_shared (Some view) (m_dry final) = Some (m_dry final) /\
      app_pred (MainChildEntry.pid_table children (ClightPrivateArray.update_cells i ids (map pid_result candidates)) *
        (actors * F)) (m_phi final) /\
      te' ! _run = Some (Vptr run Ptrofs.zero) /\ te' ! _config = Some (Vptr cfg Ptrofs.zero) /\
      te' ! _all_reaped = te ! _all_reaped.
Proof.
  cbn zeta. intros Linked Bound ForkSym WorkerSym Children Private.
  set (actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)).
  set (ge := globalenv program).
  induction candidates as [|child rest IH]; intros Distinct Fits w p te jm i ids Present Live Fresh Lo Extent Map Sync Run Config At Own.
  - rewrite Zlength_nil in Extent. replace i with count in * by lia.
    assert (app_pred (actors * (MainChildEntry.pid_table children ids * F)) (m_phi jm)) as ActorFrame.
    { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
    pose proof (run_children_tests_spawn_loop program k ve te jm cfg count count _
      Linked ltac:(lia) Bound Config At ForkSym ActorFrame) as Test.
    rewrite Z.ltb_irrefl in Test.
    pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Test Sync) as FinalPath.
    pose proof (ordinary_view_path_schedules _ pid _ _ FinalPath w p Present Live Map) as Final.
    set (after := install_view w pid p (State code Sskip k ve (tested_temps te count) (m_dry jm), Some view)).
    exists after, jm, (tested_temps te count). split; [apply SpawnFinished; exact Final |].
    split; [apply PTree.gss |]. split.
    + unfold tested_temps. now rewrite PTree.gso by discriminate.
    + split; [intros n; destruct n; discriminate |]. split.
      * intros peer Apart _. eapply scheduled_c_path_preserves_peers; eassumption.
      * split; [reflexivity |]. split; [reflexivity |]. split; [exact Sync |]. split; [exact Own |].
        unfold tested_temps. repeat (split; [now rewrite PTree.gso by discriminate |]).
        now rewrite PTree.gso by discriminate.
  - inversion Distinct as [|? ? NotMember NoDupRest]; subst.
    rewrite Zlength_cons in Extent. pose proof (Zlength_nonneg rest) as Length.
    assert (Z.pos child <= Int.max_signed) as ChildFits by (apply Fits; now left).
    assert (PTree.get child (processes w) = None) as ChildFresh by (apply Fresh; now left).
    assert (pid <> child) as Apart by congruence.
    destruct (run_children_spawns_one program w pid p k ve te jm view run cfg children i count child ids F
      Linked ltac:(lia) Bound ChildFits Present Live ChildFresh Map Sync Run Config At ForkSym WorkerSym Children Private Own)
      as (waiting & forked & recorded & ready & jm' & Guard & Reply & RecordPid & EnterWorker & Parent & Child & Peers & M & SameSet & _ & Import & Frame).
    set (next := next_iteration (tested_temps te count) (Int.repr (Z.pos child)) i) in Parent.
    set (pr := process (parent_pid p) (errno_cell p) (Running (at_loop k ve next (m_dry jm')))) in Parent.
    assert (NextRun : next ! _run = Some (Vptr run Ptrofs.zero)) by
      (unfold next, next_iteration, fork_temps, tested_temps; now rewrite !PTree.gso by discriminate).
    assert (NextConfig : next ! _config = Some (Vptr cfg Ptrofs.zero)) by
      (unfold next, next_iteration, fork_temps, tested_temps; now rewrite !PTree.gso by discriminate).
    assert (NextIndex : next ! _i = Some (counter (i + 1))) by apply PTree.gss.
    assert (LaterFresh : forall peer, In peer rest -> PTree.get peer (processes ready) = None).
    { intros peer Member. assert (peer <> pid) by (pose proof (Fresh peer (or_intror Member)); congruence).
      assert (peer <> child) by (intro Eq; subst; contradiction).
      rewrite Peers by assumption. apply Fresh. now right. }
    destruct (IH NoDupRest (fun peer Member => Fits peer (or_intror Member)) ready pr next jm' (i + 1)
      (upd_Znth i ids (pid_result child)) Parent eq_refl LaterFresh ltac:(lia) ltac:(lia) M Import NextRun NextConfig NextIndex Frame)
      as (after & final & te' & Tail & ParentAtEnd & FinalIndex & RestWorkers & RestPeers & FinalMap & FinalSet & FinalImport & FinalFrame & FinalRun & FinalConfig & FinalReaped).
    exists after, final, te'. split.
    + eapply SpawnNext with (waiting := waiting) (forked := forked) (recorded := recorded) (ready := ready); eassumption.
    + split; [exact ParentAtEnd |]. split; [exact FinalIndex |]. split.
      * intros [|n] peer Head; cbn [nth_error] in Head.
        -- injection Head as <-. replace (i + Z.of_nat 0) with i by lia.
           unfold worker_waiting_with_snapshot. rewrite RestPeers by (assumption || congruence).
           exists (errno_cell p), k, ve, (tested_temps te count), jm. split; [exact Child |].
           eapply WritevMemory.use_derives; [|exact Own]. cancel.
        -- replace (i + Z.of_nat (S n)) with (i + 1 + Z.of_nat n) by lia. now apply RestWorkers.
      * split.
        -- intros peer Other Unused.
           assert (~ In peer rest) as NotLater by (intro Member; apply Unused; now right).
           rewrite (RestPeers peer Other NotLater).
           apply Peers; [exact Other |]. intro Equal. apply Unused. left. now symmetry.
        -- split; [exact FinalMap |]. split; [congruence |]. split; [exact FinalImport |].
           split; [exact FinalFrame |]. split; [exact FinalRun |]. split; [exact FinalConfig |].
           rewrite FinalReaped. unfold next, next_iteration, fork_temps, tested_temps.
           now rewrite !PTree.gso by discriminate.
Qed.

Local Lemma update_repeated_suffix prefix n blank values :
  (length values <= n)%nat ->
  ClightPrivateArray.update_cells (Zlength prefix) (prefix ++ repeat blank n) values =
  prefix ++ values ++ repeat blank (n - length values).
Proof.
  revert prefix n. induction values as [|v rest IH]; intros prefix n Fits.
  - cbn [ClightPrivateArray.update_cells length app]. now rewrite Nat.sub_0_r.
  - destruct n as [|n]; [cbn in Fits; lia |].
    cbn [ClightPrivateArray.update_cells].
    rewrite upd_Znth_app2 by (pose proof (Zlength_nonneg (repeat blank (S n))); lia).
    rewrite Z.sub_diag. cbn [repeat]. rewrite upd_Znth0.
    replace (prefix ++ v :: repeat blank n) with ((prefix ++ [v]) ++ repeat blank n) by
      (rewrite <- app_assoc; reflexivity).
    replace (Zlength prefix + 1) with (Zlength (prefix ++ [v])) by
      (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rewrite IH by (cbn in Fits; lia). rewrite <- app_assoc. reflexivity.
Qed.

Definition spawned_pid_table candidates :=
  map pid_result candidates ++ repeat (Vint Int.zero) (32 - length candidates).

Local Lemma initialized_pid_table candidates : Zlength candidates <= 32 ->
  ClightPrivateArray.update_cells 0 MainChildEntry.empty_pids (map pid_result candidates) = spawned_pid_table candidates.
Proof.
  intro Fits. rewrite Zlength_correct in Fits.
  pose proof (update_repeated_suffix [] 32 (Vint Int.zero) (map pid_result candidates)
    ltac:(rewrite map_length; lia)) as Updated.
  cbn [app] in Updated. rewrite Zlength_nil, map_length in Updated. exact Updated.
Qed.

(* Start at the call produced by main. The parent reaches the continuation
   of the spawn loop with the complete PID table and the original frame. *)
Theorem run_children_reaches_reap_loop program w pid p k jm run cfg reaped view count pa pb ca cb candidates F :
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let ge := globalenv program in
  ProgramLink.linked = Some program -> PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Ctypes.Internal code) (MainChildEntry.child_args run cfg reaped) k (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred (groups * (actors * F)) (m_phi jm) ->
  Zlength candidates = count -> count <= 32 -> NoDup candidates ->
  (forall child, In child candidates -> Z.pos child <= Int.max_signed /\ PTree.get child (processes w) = None) ->
  exists ready after final children producers status te',
    scheduled_c_steps ge pid w ready /\ spawn_path ge pid ready candidates after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (State code Sskip (Kseq reap_tail k) (MainChildEntry.child_env children producers status) te' (m_dry final)))) /\
    (forall n child, nth_error candidates n = Some child -> worker_waiting_with_snapshot after pid run cfg child (Z.of_nat n) (actors * F)) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    app_pred (MainChildEntry.pid_table children (spawned_pid_table candidates) * (actors *
      (MainChildCounts.producers_at producers [MainClose.vint pa; MainClose.vint pb] *
       (groups * (MainChildEntry.child_status_uninit status * F))))) (m_phi final) /\
    children <> shared_block view /\ status <> shared_block view /\
    te' ! _run = Some (Vptr run Ptrofs.zero) /\ te' ! _config = Some (Vptr cfg Ptrofs.zero) /\
    te' ! _all_reaped = Some (Vptr reaped Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Present Live Map Valid Import Owned Extent Limit Unique Choices.
  destruct (run_children_initializes_spawn_loop program w pid p k jm run cfg reaped view count pa pb ca cb F
    Linked Present Live Map Valid Import Owned) as (ready & stack & children & producers & status & Init & At & Peers & M & SameSet & _ & Sync & Private & _ & PrivateStatus & _ & Frame).
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (te := initialized_temps run cfg reaped pa pb) in *.
  set (pr := process (parent_pid p) (errno_cell p) (Running (at_loop (Kseq reap_tail k) ve te (m_dry stack)))) in At.
  assert (Fresh : forall child, In child candidates -> PTree.get child (processes ready) = None).
  { intros child Member. destruct (Choices child Member) as [_ Unused]. rewrite Peers by congruence. exact Unused. }
  destruct (run_children_spawns_list program pid (Kseq reap_tail k) ve view run cfg children count candidates _
    Linked Limit eq_refl eq_refl eq_refl Private Unique (fun child Member => proj1 (Choices child Member))
    ready pr te stack 0 MainChildEntry.empty_pids At eq_refl Fresh ltac:(lia) ltac:(lia) M Sync eq_refl eq_refl eq_refl Frame)
    as (after & final & te' & Steps & End & _ & Workers & _ & Mapped & Counters & Current & Final & FinalRun & FinalConfig & FinalReaped).
  rewrite initialized_pid_table in Final by lia.
  exists ready, after, final, children, producers, status, te'. split; [exact Init |]. split; [exact Steps |].
  split; [exact End |]. split.
  - intros n child Found. eapply worker_snapshot_entails; [|exact (Workers n child Found)]. cancel.
  - split; [exact Mapped |]. split; [congruence |]. split; [exact Current |]. split; [exact Final |].
    split; [exact Private |]. split; [exact PrivateStatus |]. split; [exact FinalRun |].
    split; [exact FinalConfig |]. rewrite FinalReaped. unfold te, initialized_temps, MainChildEntry.child_temps.
    do 3 (rewrite PTree.gso by discriminate). apply PTree.gss.
Qed.
