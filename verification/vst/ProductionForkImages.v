From Coq Require Import Bool List PArith ZArith.
From VST.veric Require Import juicy_mem.
From compcert Require Import Coqlib Clight Maps Memory Values Integers Memdata.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionMainChildren ProductionFirstFork ScalarImage ForkMemory SharedProjection ProcessForkProjection.
From SemFlow Require MainForkEntry MmapGuard ProductionComposition ProductionDiagnostics ProductionProjection
  ProgramLink Input Protocol SharedInit.

Local Open Scope Z_scope.

Definition spawn_private children producers status (x : block) :=
  Pos.eqb x children || Pos.eqb x producers || Pos.eqb x status.
Definition spawn_injection b (private : block -> bool) :=
  image_injection (fun x => Pos.eqb x b || private x).

Local Lemma scalar_domain m b children producers status :
  first_fork_images m b children producers status ->
  forall x, Pos.eqb x b || spawn_private children producers status x = true -> scalar_image m x.
Proof.
  intros (B & C & P & S) x Selected. unfold spawn_private in Selected.
  rewrite !orb_true_iff, !Pos.eqb_eq in Selected.
  destruct Selected as [-> | [[-> | ->] | ->]]; assumption.
Qed.

Local Lemma scalar_closed m b private :
  (forall x, Pos.eqb x b || private x = true -> scalar_image m x) ->
  retained_images_closed private m (spawn_injection b private).
Proof.
  intros Images x ofs dest idx q i Mapped _ _ FragmentAt.
  unfold spawn_injection, image_injection in Mapped.
  destruct (Pos.eqb x b || private x) eqn:Sel; [|contradiction].
  pose proof (proj2 (Images _ Sel) ofs) as Bytes. cbn zeta in Bytes.
  rewrite FragmentAt in Bytes. inversion Bytes; subst.
  match goal with V : Val.inject _ (Vptr _ _) _ |- _ => inversion V; discriminate end.
Qed.

Definition fork_image_pair w after pid child m view b private :=
  let f := fun _ : positive => spawn_injection b private in
  let g := fork_projections f pid child m m private in
  running_views_project f w view b m /\ mapping after = Some view /\
  exists enlarged, running_views_project g after view b enlarged /\
    (forall x, private x = true ->
      g pid x = Some (x, 0) /\ g child x = Some (fresh_child_block m x, 0) /\
      forall src delta, g pid src <> Some (fresh_child_block m x, delta)).

Theorem root_fork_projects_stack program call w ep k ve te m child after view b children producers status :
  let source := MainForkEntry.fork_callstate k ve te m in
  ProgramLink.linked = Some program -> root_alone call ep source w ->
  schedule MmapGuard.linux_step (globalenv program) w (root_pid call) (Forked child) after ->
  mapping w = Some view -> shared_block view = b -> import_shared (Some view) m = Some m ->
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view ->
  first_fork_images m b children producers status ->
  fork_image_pair w after (root_pid call) child m view b (spawn_private children producers status).
Proof.
  intros source Linked Only Move Map Block Sync C P S Images.
  set (pid := root_pid call) in *. set (p := process None ep (Running source)).
  set (private := spawn_private children producers status).
  set (f := fun _ : positive => spawn_injection b private).
  assert (Present : PTree.get pid (processes w) = Some p).
  { unfold root_alone in Only. unfold pid. now rewrite Only, PTree.gss. }
  assert (Step : clight_production_fragment w pid (Forked child) after).
  { exists program. split; [exact Linked|].
    eapply linux_external_schedule_is_stock; [exact Present|reflexivity|exact Move]. }
  pose proof (scalar_domain _ _ _ _ _ Images) as Cells.
  assert (Project : running_views_project f w view b m).
  { intros who pr st Found Live.
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found) as [_ ->].
    cbn [life] in Live. injection Live as <-. split.
    - unfold f, spawn_injection, image_injection. now rewrite Block, Pos.eqb_refl.
    - exists m. split; [exact Sync|apply scalar_images_inject; exact Cells]. }
  assert (Total : mapped_private private m (f pid)).
  { intros x Sel _. unfold f, spawn_injection, image_injection. rewrite Sel, orb_true_r. discriminate. }
  assert (Shared : private (shared_block view) = false).
  { unfold private, spawn_private. rewrite !orb_false_iff, !Pos.eqb_neq. intuition congruence. }
  destruct (fork_projects_mapped_copies w pid child after p source m view f b m private Step Present eq_refl
    Map Sync Project Total Shared (scalar_closed _ _ _ Cells)) as (enlarged & M & Both & Fresh).
  destruct (ProcessForkProjection.scheduled_fork_peer _ _ _ _ _ _ Move) as [Different _].
  split; [exact Project|]. split; [exact M|]. exists enlarged. split; [exact Both|].
  intros x Sel. assert (Valid : Mem.valid_block m x).
  { apply (proj1 (Cells x ltac:(fold private; now rewrite Sel, orb_true_r))). }
  destruct (Fresh x Sel Valid) as [Copied New].
  unfold fork_projections. destruct (Pos.eq_dec pid child); [contradiction|].
  split; [unfold f, spawn_injection, image_injection; now rewrite Sel, orb_true_r|].
  split; [exact Copied|]. intros src delta. exact (New pid p source src delta Present eq_refl).
Qed.

Theorem fair_valid_input_fork_images points program call conf records run :
  let ext := ProductionDiagnostics.linux_integration points in
  let pid := root_pid call in
  let sems := Protocol.permits (Input.input_initial conf records) in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  exists mapped created configured j b sid child view m children producers status initial backing,
    let region := ProductionProjection.zero_view b SharedInit.shared_size in
    let private := spawn_private children producers status in
    let f := fun _ : positive => spawn_injection b private in
    let g := fork_projections f pid child m m private in
    (mapped < created < configured)%nat /\ (configured < j)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction pid (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction pid (SemaphoreConfigured sems))) /\
    action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) /\ child <> pid /\
    initial b = Some (b, 0) /\ running_views_project (fun _ => initial) (host_of (at_state run (S mapped))) region b backing /\
    ProductionBackingFrame.running_backing (host_of (at_state run (S mapped))) b SharedInit.shared_size /\
    shared_block view = b /\ mapping (host_of (at_state run j)) = Some view /\
    first_fork_images m b children producers status /\ inject_incr initial (f pid) /\
    (forall who, inject_incr initial (g who)) /\
    fork_image_pair (host_of (at_state run j)) (host_of (at_state run (S j))) pid child m view b private.
Proof.
  cbn zeta. intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_first_fork _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (mapped & created & configured & j & child & ep & le & regs & fd & rb & cfg & reaped & b & sid & view &
        w & jm & actors & tasks & children & producers & status & eb & eo & _ & Order & Later & Mapped & Created & Configured & Fork &
        Before & Only & Other & _ & Move & After & Map & Block & _ & _ & Sync & _ & _ & C & S & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & _ & _ & _ & P & _ & _ & _ & _ & (initial & backing & Base & Rest & _ & Started & Full) & Images & _).
  pose proof (root_fork_projects_stack program call w ep _ _ _ (m_dry jm) child _ view b children producers status
    Linked Only Move Map Block Sync C P S Images) as Pair.
  exists mapped, created, configured, j, b, sid, child, view, (m_dry jm), children, producers, status, initial, backing.
  cbn zeta. rewrite (attached_host _ _ _ Before), (attached_host _ _ _ After).
  refine (conj Order (conj Later (conj Mapped (conj Created (conj Configured (conj Fork (conj Other
    (conj Base (conj Started (conj Full (conj Block (conj Map (conj Images _))))))))))))).
  assert (Shared : spawn_private children producers status b = false).
  { unfold spawn_private. rewrite !orb_false_iff, !Pos.eqb_neq. intuition congruence. }
  assert (Incr : inject_incr initial (spawn_injection b (spawn_private children producers status))).
  { intros x y d At. destruct (peq x b) as [-> | Apart].
    - unfold spawn_injection, image_injection. rewrite Pos.eqb_refl. now rewrite Base in At.
    - rewrite Rest in At by assumption. discriminate. }
  split; [exact Incr|]. split; [|exact Pair].
  intros who x y d At. unfold fork_projections. destruct (Pos.eq_dec who child); [|exact (Incr _ _ _ At)].
  unfold child_injection. destruct (peq x b) as [-> | Apart].
  - rewrite Shared. exact (Incr _ _ _ At).
  - rewrite Rest in At by assumption. discriminate.
Qed.
