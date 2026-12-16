From Coq Require Import PArith ZArith.
From compcert Require Import Maps Memory Values Integers Clight.
From SemFlow Require Import ProcessCore ProcessFork SharedProjection ProcessProjectionLifecycle ForkMemory.

Local Open Scope Z_scope.

Local Lemma scheduled_fork_peer transition ge w pid child w' :
  schedule transition ge w pid (Forked child) w' ->
  pid <> child /\ forall peer, peer <> pid -> peer <> child ->
    PTree.get peer (processes w') = PTree.get peer (processes w).
Proof.
  intro Step. inversion Step; subst.
  match goal with R : reduce _ _ _ _ _ _ (Forked _) _ _ |- _ => inversion R; subst end.
  split; [congruence |]. intros peer NotParent NotChild.
  cbn [update_life replace_processes after_fork processes].
  now rewrite !PTree.gso.
Qed.

Definition fork_projections f parent child snapshot common private :=
  fun pid => if Pos.eq_dec pid child then child_injection snapshot common private (f parent) else f pid.

(* The real fork reply keeps one shared image while its child receives new
   images for mutable private blocks. The inherited common blocks must be
   closed under readable pointer references to other common blocks. *)
Theorem fork_projects_mapped_copies w pid child w' p s snapshot view
    (f : positive -> meminj) target common (private : block -> bool) :
  clight_production_fragment w pid (Forked child) w' ->
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = Some view ->
  import_shared (Some view) (state_mem s) = Some snapshot ->
  running_views_project f w view target common ->
  mapped_private private snapshot (f pid) ->
  private (shared_block view) = false -> retained_images_closed private snapshot (f pid) ->
  exists enlarged,
    mapping w' = Some view /\
    running_views_project (fork_projections f pid child snapshot common private) w' view target enlarged /\
    (forall b, private b = true -> Mem.valid_block snapshot b ->
      fork_projections f pid child snapshot common private child b = Some (fresh_child_block common b, 0) /\
      forall peer q st src delta, PTree.get peer (processes w) = Some q -> life q = Running st ->
        f peer src <> Some (fresh_child_block common b, delta)).
Proof.
  intros (prog & Linked & Step) Present Live Map Import Project Total Shared Closed.
  destruct (scheduled_fork_copies_snapshot _ _ _ _ _ _ _ _ Step Present Live)
    as (k & copied & Copied & ParentAt & ChildAt & SameMap & _).
  rewrite Map in Copied, SameMap. assert (copied = snapshot) as -> by congruence.
  destruct (scheduled_fork_peer _ _ _ _ _ _ Step) as (Different & Peers).
  destruct (Project _ _ _ Present Live) as (Base & synchronized & Snapshot & ParentInj).
  assert (synchronized = snapshot) as -> by congruence.
  destruct (copy_mapped_private_blocks_inject snapshot common private (f pid) ParentInj Total Closed)
    as (enlarged & Keep & ChildInj).
  pose proof (synced_import_idempotent _ _ _ Import) as Reimport.
  exists enlarged. split; [exact SameMap |]. split.
  - intros who pr st Found RunningAt. unfold fork_projections.
    destruct (Pos.eq_dec who child) as [-> | NotChild].
    + rewrite ChildAt in Found. injection Found as <-. cbn [life] in RunningAt. injection RunningAt as <-.
      split.
      * unfold child_injection. now rewrite Shared.
      * exists snapshot. split; [exact Reimport | exact ChildInj].
    + destruct (Pos.eq_dec who pid) as [-> | NotParent].
      * rewrite ParentAt in Found. injection Found as <-. cbn [life] in RunningAt. injection RunningAt as <-.
        split; [exact Base |]. exists snapshot. split; [exact Reimport | now apply Keep].
      * rewrite (Peers who NotParent NotChild) in Found.
        destruct (Project _ _ _ Found RunningAt) as (At & memory & Synced & Inj).
        split; [exact At |]. exists memory. split; [exact Synced | now apply Keep].
  - intros b Selected Valid. unfold fork_projections. destruct (Pos.eq_dec child child) as [_|Apart]; [|congruence].
    destruct (child_private_image_is_fresh snapshot common private (f pid) b Selected Valid) as (Image & Fresh).
    split; [exact Image |]. intros peer pr st src delta Found RunningAt.
    destruct (Project _ _ _ Found RunningAt) as (_ & memory & _ & Inj).
    exact (Fresh _ _ src delta Inj).
Qed.

Theorem fork_projects_private_copies w pid child w' p s snapshot view
    (f : positive -> meminj) target common (private : block -> bool) :
  clight_production_fragment w pid (Forked child) w' ->
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = Some view ->
  import_shared (Some view) (state_mem s) = Some snapshot ->
  running_views_project f w view target common ->
  (forall b, Mem.valid_block snapshot b -> f pid b <> None) ->
  private (shared_block view) = false -> retained_pointers_closed private snapshot ->
  exists enlarged,
    mapping w' = Some view /\
    running_views_project (fork_projections f pid child snapshot common private) w' view target enlarged /\
    (forall b, private b = true -> Mem.valid_block snapshot b ->
      fork_projections f pid child snapshot common private child b = Some (fresh_child_block common b, 0) /\
      forall peer q st src delta, PTree.get peer (processes w) = Some q -> life q = Running st ->
        f peer src <> Some (fresh_child_block common b, delta)).
Proof.
  intros Step Present Live Map Import Project Total Shared Closed.
  eapply fork_projects_mapped_copies; [exact Step|exact Present|exact Live|exact Map|exact Import|exact Project| |exact Shared|].
  - intros b _. apply Total.
  - intros b ofs dest idx q i _. apply Closed.
Qed.
