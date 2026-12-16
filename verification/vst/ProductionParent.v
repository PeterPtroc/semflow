From SemFlow Require Import ProductionRootSpan ProductionActionSpan.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry MainForkReturn ProcessCore ProcessSleep
  ProductionBlockFrame ProductionControl ProductionExecution ProductionOrdinary WorkerSpawnResources.
From SemFlow Require ConfigActors MainChildEntry MainIpcReturn ProcessProjectionLifecycle ProcessSequential
  ProductionComposition ProductionDiagnostics ProgramLink SharedProjection WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainIpcReturn.linked_run_children.

Definition private_to b P := forall bytes, private_assertion (Some (shared_view b bytes)) P.
Definition owned_control pid parent ep b base c (Q : mpred) s := exists jm,
  at_control pid parent ep b (m_dry jm) c s /\ (Q * TT)%logic (m_phi jm) /\
  (Mem.valid_block base b -> Mem.valid_block (m_dry jm) b).

(* A private effect can be proved on a synchronized snapshot. The actual
   scheduler starts with an archived image, possibly from a previous turn. *)
Definition private_step program ext pid (P Q : ProductionState -> Prop) :=
  forall s, P s -> exists p source next,
    current_process s pid = Some p /\ life p = Running source /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    ProcessSequential.ordinary_view_step (globalenv program)
      (source, visible_mapping s (Some pid)) E0 (next, visible_mapping s (Some pid)) /\
    Q (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next (visible_mapping s (Some pid)))).

Lemma private_step_local program ext pid P Q :
  private_step program ext pid P Q -> local_step_contract program ext pid P Q.
Proof.
  intros Step s H. destruct (Step s H) as (p & st & next & Facts).
  exists p,st,next,(visible_mapping s (Some pid)). exact Facts.
Qed.

Lemma indexed_framed_effect {X : Type} program ext pid parent ep b base c (d : X -> control)
    (P : mpred) (Q : X -> mpred) (side : X -> Prop) :
  memory_parametric c -> (forall x, memory_parametric (d x)) -> private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall bytes jm, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (P * TT)%logic (m_phi jm) ->
    Mem.nextblock (m_dry jm) = Mem.nextblock (m_dry base) ->
    exists x after, side x /\
      ProcessSequential.ordinary_view_step (globalenv program) (c (m_dry jm), view) E0 (d x (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (Q x * TT)%logic (m_phi after)) ->
  private_step program ext pid (at_control pid parent ep b (m_dry base) c)
    (fun s => exists x, side x /\ owned_control pid parent ep b (m_dry base) (d x) (Q x) s).
Proof.
  intros Source Target Private Owned Effect s (old & bytes & archived & Found & Idle & Map & Size & Import).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (shared_refresh_preserves_private_assertion _ _ _ _ Direct (Private bytes) Owned) as (jm & Dry & Frame).
  subst fresh. pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct) as Sync.
  pose proof (Mem.nextblock_storebytes _ _ _ _ _ Direct) as Blocks.
  destruct (Effect bytes jm Sync Frame Blocks) as (x & after & Side & Store & Current & Post).
  set (region := Some (shared_view b bytes)) in *.
  inversion Store as [a z v v' m Before Step Export]; subst.
  rewrite (proj1 (Source _)) in Before. assert (m = m_dry jm) as -> by congruence.
  rewrite (proj2 (Source _) _) in Step.
  exists (process parent ep (Running (c archived))), (c archived), (d x (m_dry after)). rewrite Map.
  refine (conj Found (conj eq_refl (conj Idle (conj _ _)))).
  - eapply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm).
    + now rewrite (proj1 (Source _)).
    + now rewrite (proj2 (Source _) _).
    + exact Export.
  - exists x. split; [exact Side|]. exists after. split.
    2: { split; [exact Post|]. pose proof (ordinary_keeps_blocks _ _ _ Step b) as Valid.
         rewrite (proj1 (Source _)), (proj1 (Target x _)) in Valid. unfold Mem.valid_block in *. now rewrite Blocks in Valid. }
    exists bytes, bytes, (m_dry after). split.
    + exact (ordinary_resume_process ext s pid (process parent ep (Running (c archived))) (d x (m_dry after)) region).
    + split.
      * unfold ordinary_resume, runtime_for. cbn [project_kernel merge_runtime pending_sleeps runtime].
        destruct (uses_shared_view s (Some pid)); exact Idle.
      * split; [|now split]. apply resumed_visible. unfold visible_mapping in Map.
        destruct uses_shared_view; [reflexivity|discriminate].
Qed.

Lemma framed_effect_contract program ext pid parent ep b base c d (P Q : mpred) :
  memory_parametric c -> memory_parametric d -> private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall bytes jm, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (P * TT)%logic (m_phi jm) ->
    exists after,
      ProcessSequential.ordinary_view_step (globalenv program) (c (m_dry jm), view) E0 (d (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (Q * TT)%logic (m_phi after)) ->
  private_step program ext pid (at_control pid parent ep b (m_dry base) c)
    (owned_control pid parent ep b (m_dry base) d Q).
Proof.
  intros Source Target Private Owned Effect s At.
  destruct (@indexed_framed_effect unit program ext pid parent ep b base c (fun _ => d) P (fun _ => Q)
    (fun _ => True) Source (fun _ => Target) Private Owned
    ltac:(intros bytes jm view Sync Own _; destruct (Effect bytes jm Sync Own) as (after & Result);
          exists tt, after; exact (conj I Result)) s At)
    as (p & before & next & Found & Live & Idle & Step & x & _ & Post).
  exists p, before, next. exact (conj Found (conj Live (conj Idle (conj Step Post)))).
Qed.

Lemma indexed_private_effect {X : Type} program ext pid parent ep b base c (d : X -> control)
    (P : mpred) (Q : X -> mpred) (side : X -> Prop) :
  memory_parametric c -> (forall x, memory_parametric (d x)) -> private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall bytes jm, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (P * TT)%logic (m_phi jm) ->
    Mem.nextblock (m_dry jm) = Mem.nextblock (m_dry base) ->
    exists x after, side x /\
      ProcessSequential.ordinary_view_step (globalenv program) (c (m_dry jm), view) E0 (d x (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (Q x * TT)%logic (m_phi after)) ->
  local_step_contract program ext pid (at_control pid parent ep b (m_dry base) c)
    (fun s => exists x, side x /\ owned_control pid parent ep b (m_dry base) (d x) (Q x) s).
Proof. intros. apply private_step_local. eapply indexed_framed_effect; eassumption. Qed.

Lemma private_effect_contract program ext pid parent ep b base c d (P Q : mpred) :
  memory_parametric c -> memory_parametric d -> private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall bytes jm, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (P * TT)%logic (m_phi jm) ->
    exists after,
      ProcessSequential.ordinary_view_step (globalenv program) (c (m_dry jm), view) E0 (d (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (Q * TT)%logic (m_phi after)) ->
  local_step_contract program ext pid (at_control pid parent ep b (m_dry base) c)
    (owned_control pid parent ep b (m_dry base) d Q).
Proof. intros. apply private_step_local. eapply framed_effect_contract; eassumption. Qed.

Definition table_frame children ids (R : mpred) := (MainChildEntry.pid_table children ids * R)%logic.

Lemma pid_store_contract program ext pid ep b k ve te child jm children i ids R :
  let word := Int.repr (Z.pos child) in
  0 <= i < 32 -> PTree.get _i te = Some (counter i) ->
  PTree.get _children ve = Some (children, MainChildEntry.children_type) -> children <> b ->
  private_to b R -> (table_frame children ids R * TT)%logic (m_phi jm) ->
  local_step_contract program ext pid
    (at_control pid None ep b (m_dry jm) (at_record_child k ve te word))
    (owned_control pid None ep b (m_dry jm) (State code Sskip (spawn_iter_cont k) ve (fork_temps te word))
      (table_frame children (upd_Znth i ids (pid_result child)) R)).
Proof.
  intros word Index At Slot Private Outside Frame.
  eapply private_effect_contract; [intro; now split|intro; now split| |exact Frame|].
  - intro bytes. apply sepcon_private; [|apply Outside]. apply data_at_private. intros view [= <-]. exact Private.
  - intros bytes fresh region Sync Own. unfold table_frame in *.
    assert (Inputs : (MainChildEntry.pid_table children ids * (R * TT))%logic (m_phi fresh)).
    { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
    destruct (fork_parent_store (globalenv program) k ve te child fresh (shared_view b bytes) children i ids _
      Index At Slot Private Sync Inputs) as (after & Step & Current & Post).
    exists after. split; [exact Step|]. split; [exact Current|].
    eapply WritevMemory.use_derives; [|exact Post]. cancel.
Qed.

Lemma actor_count_guard jm cfg b count R :
  cfg <> b -> (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * R)%logic (m_phi jm) ->
  refresh_guard b (m_dry jm) (count_loaded cfg count).
Proof.
  intros Private Frame bytes m Import. unfold count_loaded.
  rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint64 cfg 24 (or_introl Private)).
  exact (load_actor_count jm cfg count R Frame).
Qed.

Theorem fair_parent_records_child points program call run n ep b k ve te child children i ids jm R F :
  let pid := root_pid call in
  let word := Int.repr (Z.pos child) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  Z.pos child <= Int.max_signed -> 0 <= i < 32 -> PTree.get _i te = Some (counter i) ->
  PTree.get _children ve = Some (children, MainChildEntry.children_type) -> children <> b ->
  private_to b R -> (table_frame children ids R * TT)%logic (m_phi jm) ->
  at_control pid None ep b (m_dry jm) (Returnstate (pid_result child) (fork_cont k ve te)) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ local_actions run pid n t /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run t) /\ at_control pid None ep b (m_dry after)
      (State code spawn_loop k ve (next_iteration te word i)) (at_state run t) /\
    (table_frame children (upd_Znth i ids (pid_result child)) R * TT)%logic (m_phi after) /\
    (Mem.valid_block (m_dry jm) b -> Mem.valid_block (m_dry after) b).
Proof.
  intros pid word Linked Exec Fair Stable Frame Fits Index At Slot Private Outside Own Start.
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Stable Frame
    (fork_parent_tests (globalenv program) k ve te child Fits) Start) as (mid & Later & Before & Inv & Ready).
  destruct (deadline_ordinary_contract _ _ _ _ _ _ _ _ Linked Exec Fair (linux_root_immune _ _ _ _ Exec) Stable Inv Ready
    (at_control_peer points program _ _ _ _ _ _)
    ltac:(apply edit_source; intro m; eapply stack_store; [intro Eq; discriminate Eq|exact Slot|];
      intro fresh; eapply (@ClightPrivateArray.eval_long_index MainWait.CompSpecs I32 Signed 32 _children children
        (shared_view b nil) _ _ _ ltac:(vm_compute; congruence) Slot Private fresh i _i Index);
      unfold fork_temps; rewrite !PTree.gso by discriminate; exact At)
    (pid_store_contract program (linux points) pid ep b k ve te child jm children i ids R Index At Slot Private Outside Own))
    as (j & Next & Store & Action & Kept & after & Stored & Post).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Stable Kept
    (fork_parent_advances (globalenv program) k ve te word i Index At) Stored) as (t & End & After & Final & Loop).
  exists j, t, after. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Before (deadline_local_join _ _ _ _ _ Store After))|].
  exact (conj Action (conj Final (conj Loop Post))).
Qed.

Definition next_test te child i count := tested_temps (next_iteration te (Int.repr (Z.pos child)) i) count.

Lemma next_test_registers te child i count :
  let next := next_test te child i count in
  PTree.get _run next = PTree.get _run te /\ PTree.get _config next = PTree.get _config te /\
  PTree.get _all_reaped next = PTree.get _all_reaped te /\ PTree.get _i next = Some (counter (i + 1)).
Proof.
  cbn zeta. unfold next_test, tested_temps, next_iteration, fork_temps.
  rewrite !PTree.gso by discriminate. rewrite PTree.gss. repeat split.
Qed.

Definition spawn_frame children ids cfg count R :=
  table_frame children ids (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * R)%logic.

Theorem fair_parent_retests points program call run n ep b k ve te child children cfg count i ids jm R F :
  let pid := root_pid call in
  let regs := next_iteration te (Int.repr (Z.pos child)) i in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  Z.pos child <= Int.max_signed -> 0 <= i < count -> count <= 32 -> PTree.get _i te = Some (counter i) ->
  PTree.get _config te = Some (Vptr cfg Ptrofs.zero) -> PTree.get _fork ve = None ->
  PTree.get _children ve = Some (children, MainChildEntry.children_type) -> children <> b -> cfg <> b ->
  private_to b R -> (spawn_frame children ids cfg count R * TT)%logic (m_phi jm) ->
  at_control pid None ep b (m_dry jm) (Returnstate (pid_result child) (fork_cont k ve te)) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ local_actions run pid n t /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run t) /\ at_control pid None ep b (m_dry after)
      (spawn_decision k ve regs count (i + 1)) (at_state run t) /\
    (spawn_frame children (upd_Znth i ids (pid_result child)) cfg count R * TT)%logic (m_phi after) /\
    (Mem.valid_block (m_dry jm) b -> Mem.valid_block (m_dry after) b).
Proof.
  intros pid regs Linked Exec Fair Stable Frame Fits Index Limit At Config Symbol Slot Private Cfg Outside Own Start.
  set (actor := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)).
  assert (Kept : private_to b (actor * R)%logic).
  { intro bytes. apply sepcon_private; [|apply Outside]. apply actor_field_private. intros view [= <-]. exact Cfg. }
  destruct (fair_parent_records_child points program call run n ep b k ve te child children i ids jm _ F
    Linked Exec Fair Stable Frame Fits ltac:(lia) At Slot Private Kept Own Start)
    as (j & t & after & Times & Prefix & Event & Inv & Loop & Post).
  assert (Count : (actor * (MainChildEntry.pid_table children (upd_Znth i ids (pid_result child)) * (R * TT)))%logic
    (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact (proj1 Post)]. unfold table_frame. cancel. }
  assert (Saved : PTree.get _config regs = Some (Vptr cfg Ptrofs.zero)).
  { unfold regs, next_iteration, fork_temps. now rewrite !PTree.gso by discriminate. }
  pose proof (spawn_test_control program k ve regs cfg count (i + 1) Linked ltac:(lia) Limit Saved
    (PTree.gss _ _ _) Symbol) as Path.
  destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Stable Inv
    (actor_count_guard _ _ _ _ _ Cfg Count) Path Loop) as (u & Later & Suffix & End & Decision).
  exists j, u, after. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Prefix Suffix)|]. exact (conj Event (conj End (conj Decision Post))).
Qed.
