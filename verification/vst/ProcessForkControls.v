From Coq Require Import PArith ZArith Strings.String.
From compcert Require Import AST Clight Coqlib Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ClightProjection ProcessOrdinaryProjection SharedProjection ForkMemory ProcessForkProjection.
From SemFlow Require ProcessFork.

Local Open Scope Z_scope.
Local Open Scope string_scope.

Local Definition relocated_val (j : meminj) (v : val) : val :=
  match v with
  | Vptr b ofs =>
      match j b with
      | Some (target, delta) => Vptr target (Ptrofs.add ofs (Ptrofs.repr delta))
      | None => Vundef
      end
  | _ => v
  end.

Local Definition keeps_domain (j k : meminj) := forall b dst delta, j b = Some (dst, delta) -> k b <> None.

Local Lemma relocated_value_projects j k v old :
  keeps_domain j k -> Val.inject j v old -> Val.inject k v (relocated_val k v).
Proof.
  intros Keep Rel. destruct Rel; cbn [relocated_val]; try solve [constructor].
  destruct (k b1) as [[dst off]|] eqn:Block.
  - eapply Val.inject_ptr; [exact Block | reflexivity].
  - exfalso. exact (Keep _ _ _ H Block).
Qed.

Local Definition relocated_binding (j : meminj) (bt : block * type) :=
  let '(b, ty) := bt in match j b with Some (target, _) => (target, ty) | None => bt end.

Local Lemma relocate_bindings j k e e' :
  keeps_domain j k -> blockwise k -> env_projects j e e' ->
  env_projects k e (PTree.map (fun _ => relocated_binding k) e).
Proof.
  intros Keep [Zero _] Proj id. rewrite PTree.gmap.
  specialize (Proj id). destruct (e ! id) as [[b ty]|]; cbn [option_map]; [|exact I].
  destruct (e' ! id) as [[dst ty']|]; [|contradiction].
  change (ty = ty' /\ j b = Some (dst, 0)) in Proj. destruct Proj as (_ & At).
  cbn [relocated_binding]. destruct (k b) as [[dst' delta]|] eqn:New.
  - change (ty = ty /\ k b = Some (dst', 0)). rewrite (Zero _ _ _ New) in New. now split.
  - exfalso. exact (Keep _ _ _ At New).
Qed.

Local Lemma relocate_temps j k te te' :
  keeps_domain j k -> temps_project j te te' ->
  temps_project k te (PTree.map (fun _ => relocated_val k) te).
Proof.
  intros Keep Proj id. rewrite PTree.gmap.
  specialize (Proj id). destruct (te ! id) as [v|]; cbn [option_map]; [|exact I].
  destruct (te' ! id) as [v'|]; [|contradiction]. eapply relocated_value_projects; eassumption.
Qed.

Local Lemma relocate_continuation j k c image :
  keeps_domain j k -> blockwise k -> cont_projects j c image -> exists new, cont_projects k c new.
Proof.
  intros Domain Blocks Rel. induction Rel;
    try solve [eexists; constructor | destruct IHRel as [next Next]; eexists; constructor; exact Next].
  destruct IHRel as [next Next]. eexists. eapply ProjectCall.
  - eapply relocate_bindings; eassumption.
  - eapply relocate_temps; eassumption.
  - exact Next.
Qed.

Local Lemma child_keeps_domain m common private j :
  Mem.inject j m common -> keeps_domain j (child_injection m common private j).
Proof.
  intros Inj b dst delta At. unfold child_injection. destruct (private b) eqn:Private.
  - rewrite pred_dec_true; [discriminate | exact (Mem.valid_block_inject_1 _ _ _ _ _ _ At Inj)].
  - rewrite At. discriminate.
Qed.

Local Lemma child_projection_blockwise m common private j :
  Mem.inject j m common -> blockwise j -> blockwise (child_injection m common private j).
Proof.
  intros Inj [Zero Unique]. split.
  - intros b dst delta. unfold child_injection. destruct (private b); [|apply Zero].
    destruct (plt b (Mem.nextblock m)); congruence.
  - intros b c dst A B. unfold child_injection in A, B.
    destruct (private b) eqn:PrivateB, (private c) eqn:PrivateC;
      repeat match goal with H : (if plt ?x ?n then _ else _) = _ |- _ => destruct (plt x n); [|discriminate H] end.
    + injection A as <-. injection B as Equal. unfold fresh_child_block in Equal. now apply Pos.add_reg_l in Equal.
    + injection A as <-. exfalso.
      exact ((proj2 (child_private_image_is_fresh m common private j b PrivateB ltac:(assumption)))
        j m c 0 Inj B).
    + injection B as <-. exfalso.
      exact ((proj2 (child_private_image_is_fresh m common private j c PrivateC ltac:(assumption)))
        j m b 0 Inj A).
    + eapply Unique; eassumption.
Qed.

Local Lemma fork_continuation_projects ge w pid child w' p s m image :
  schedule clight_internal_step ge w pid (Forked child) w' ->
  PTree.get pid (processes w) = Some p -> life p = Running s ->
  import_shared (mapping w) (state_mem s) = Some m ->
  forall j, state_projects j (with_mem s m) image ->
  exists k k', cont_projects j k k' /\
    PTree.get pid (processes w') = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (pid_result child) k m))) /\
    PTree.get child (processes w') = Some (process (Some pid) (errno_cell p)
      (Running (Returnstate (Vint Int.zero) k m))) /\
    pid <> child /\ forall peer, peer <> pid -> peer <> child ->
      PTree.get peer (processes w') = PTree.get peer (processes w).
Proof.
  intros Scheduled Present Live Import j Project.
  inversion Scheduled as [w0 w1 self parent before synced event next region Current RunningAt Snapshot Reduce Export]; subst.
  assert (parent = p) as -> by congruence. assert (before = s) as -> by congruence.
  assert (synced = m) as -> by congruence. inversion Reduce; subst.
  match goal with At : syscall "fork" _ _ _ _ _ _ _ = with_mem s m |- _ => rewrite <- At in Project end.
  inversion Project; subst.
  assert (m0 = m) as -> by
    (match goal with At : syscall "fork" _ _ _ _ _ _ _ = with_mem s m |- _ =>
       apply (f_equal state_mem) in At; destruct s; exact At end).
  pose proof (shared_snapshot_round_trip _ _ _ Import) as RoundTrip.
  cbn [reconcile after_fork mapping state_mem] in Export. rewrite RoundTrip in Export. injection Export as <-.
  eexists _, _. split; [eassumption |]. cbn [update_life replace_processes after_fork processes].
  rewrite PTree.gss, PTree.gso by congruence. rewrite PTree.gss.
  split; [reflexivity |]. split; [reflexivity |]. split; [congruence|].
  intros peer NotParent NotChild. now rewrite !PTree.gso.
Qed.

(* The memory copy and continuation transfer are independent. The child
   gets a fresh image for its private stack and keeps inherited shared
   addresses. Other live controls retain their original image. *)
Theorem fork_preserves_mapped_controls w pid child after p s snapshot view j controls target common private :
  clight_production_fragment w pid (Forked child) after ->
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = Some view ->
  import_shared (Some view) (state_mem s) = Some snapshot ->
  (forall program, ProgramLink.linked = Some program ->
    running_controls_project (globalenv program) w j controls view target common) ->
  mapped_private private snapshot (j pid) ->
  private (shared_block view) = false -> retained_images_closed private snapshot (j pid) ->
  (forall program, ProgramLink.linked = Some program ->
    (forall id b, Genv.find_symbol (globalenv program) id = Some b -> private b = false) /\
    (forall b fd, Genv.find_funct_ptr (globalenv program) b = Some fd -> private b = false)) ->
  exists program enlarged parent_image child_image,
    ProgramLink.linked = Some program /\ mapping after = Some view /\
    running_controls_project (globalenv program) after (fork_projections j pid child snapshot common private)
      (PTree.set child child_image (PTree.set pid parent_image controls)) view target enlarged.
Proof.
  intros Event Present Live Map Import Project Total Shared Closed GlobalReadOnly.
  destruct Event as (program & Linked & Scheduled). specialize (Project program Linked).
  pose proof (Project _ _ _ Present Live) as (image & synced & Ctl & Imported & Base & Globals & Blocks & Related).
  assert (synced = snapshot) as -> by congruence.
  assert (Mem.inject (j pid) snapshot common) as ParentInj.
  { pose proof (state_projects_dry_memory _ _ _ Related) as Memory. now destruct image, s. }
  assert (running_views_project j w view target common) as Views.
  { intros who pr st Found Active.
    destruct (Project _ _ _ Found Active) as (ctl & m & _ & Import' & At & _ & _ & Rel).
    split; [exact At |]. exists m. split; [exact Import' |].
    pose proof (state_projects_dry_memory _ _ _ Rel) as Memory. now destruct ctl, st. }
  assert (clight_production_fragment w pid (Forked child) after) as Event by (exists program; now split).
  destruct (fork_projects_mapped_copies w pid child after p s snapshot view j target common private
    Event Present Live Map Import Views Total Shared Closed) as (enlarged & MapAfter & ProjectAfter & _).
  assert (import_shared (mapping w) (state_mem s) = Some snapshot) as WithMapping by now rewrite Map.
  destruct (fork_continuation_projects (globalenv program) w pid child after p s snapshot
    (with_mem image common) Scheduled Present Live WithMapping (j pid) Related)
    as (k & parent_k & ParentK & ParentAt & ChildAt & Apart & Peers).
  set (child_j := child_injection snapshot common private (j pid)).
  pose proof (child_keeps_domain _ _ private _ ParentInj) as Domain.
  pose proof (child_projection_blockwise _ _ private _ ParentInj Blocks) as ChildBlocks.
  destruct (relocate_continuation _ _ _ _ Domain ChildBlocks ParentK) as (child_k & ChildK).
  assert (globals_fixed (globalenv program) child_j) as ChildGlobals.
  { destruct Globals as (Symbols & Functions). destruct (GlobalReadOnly program Linked) as (RoSym & RoFun).
    unfold child_j, child_injection. split; intros; [rewrite (RoSym _ _ ltac:(eassumption)); eapply Symbols |
      rewrite (RoFun _ _ ltac:(eassumption)); eapply Functions]; eassumption. }
  exists program, enlarged, (Returnstate (pid_result child) parent_k enlarged),
    (Returnstate (Vint Int.zero) child_k enlarged). split; [exact Linked |]. split; [exact MapAfter |].
  intros who pr st Found Active.
  destruct (ProjectAfter _ _ _ Found Active) as (At & m & Import' & Inj).
  unfold fork_projections in At, Inj |- *.
  destruct (Pos.eq_dec who child) as [-> | OtherChild].
  - rewrite ChildAt in Found. injection Found as <-. cbn [life] in Active. injection Active as <-.
    eexists _, m. rewrite PTree.gss. split; [reflexivity|]. split; [exact Import'|].
    split; [exact At|]. split; [exact ChildGlobals|]. split; [exact ChildBlocks|].
    constructor; [constructor | exact ChildK | exact Inj].
  - rewrite PTree.gso by exact OtherChild. destruct (Pos.eq_dec who pid) as [-> | OtherParent].
    + rewrite ParentAt in Found. injection Found as <-. cbn [life] in Active. injection Active as <-.
      eexists _, m. rewrite PTree.gss. split; [reflexivity|]. split; [exact Import'|].
      split; [exact At|]. split; [exact Globals|]. split; [exact Blocks|].
      constructor; [unfold pid_result, int_arg; constructor | exact ParentK | exact Inj].
    + rewrite PTree.gso by exact OtherParent. rewrite (Peers who OtherParent OtherChild) in Found.
      destruct (Project _ _ _ Found Active) as (peer_control & peer_mem & PCtl & _ & _ & Fixed & Unique & RelatedPeer).
      exists peer_control, m. split; [exact PCtl|]. split; [exact Import'|].
      split; [exact At|]. split; [exact Fixed|]. split; [exact Unique|].
      pose proof (replace_projected_memories _ _ _ _ _ RelatedPeer Inj) as Updated.
      now destruct st, peer_control.
Qed.

Theorem fork_preserves_running_controls w pid child after p s snapshot view j controls target common private :
  clight_production_fragment w pid (Forked child) after ->
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = Some view ->
  import_shared (Some view) (state_mem s) = Some snapshot ->
  (forall program, ProgramLink.linked = Some program ->
    running_controls_project (globalenv program) w j controls view target common) ->
  (forall b, Mem.valid_block snapshot b -> j pid b <> None) ->
  private (shared_block view) = false -> retained_pointers_closed private snapshot ->
  (forall program, ProgramLink.linked = Some program ->
    (forall id b, Genv.find_symbol (globalenv program) id = Some b -> private b = false) /\
    (forall b fd, Genv.find_funct_ptr (globalenv program) b = Some fd -> private b = false)) ->
  exists program enlarged parent_image child_image,
    ProgramLink.linked = Some program /\ mapping after = Some view /\
    running_controls_project (globalenv program) after (fork_projections j pid child snapshot common private)
      (PTree.set child child_image (PTree.set pid parent_image controls)) view target enlarged.
Proof.
  intros Event Present Live Map Import Project Total Shared Closed Globals.
  eapply fork_preserves_mapped_controls; [exact Event|exact Present|exact Live|exact Map|exact Import|exact Project| |exact Shared| |exact Globals].
  - intros b _. apply Total.
  - intros b ofs dest idx q i _. apply Closed.
Qed.
