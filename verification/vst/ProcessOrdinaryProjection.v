From Coq Require Import List ZArith Lia.
From compcert Require Import AST Clight Coqlib Events Maps Integers Memory Memdata Values.
From SemFlow Require Import ProcessCore ProcessSequential ClightProjection ProcessPeerProjection SharedProjection.
From SemFlow Require ClightLocal.

Local Open Scope Z_scope.

(* Each entry carries a thread's control, not a second copy of the memory.
   All projected entries are interpreted against the same common memory. *)
Definition running_controls_project ge w j (controls : PTree.t state) view target common : Prop :=
  forall pid p s,
    PTree.get pid (processes w) = Some p -> life p = Running s ->
    exists control synced,
      PTree.get pid controls = Some control /\
      import_shared (Some view) (state_mem s) = Some synced /\
      j pid (shared_block view) = Some (target, 0) /\
      globals_fixed ge (j pid) /\ blockwise (j pid) /\
      state_projects (j pid) (with_mem s synced) (with_mem control common).

Definition shares_only_backing ge j w pid ready view target : Prop :=
  forall who pr st peer_mem a z, who <> pid ->
    PTree.get who (processes w) = Some pr -> life pr = Running st ->
    import_shared (Some view) (state_mem st) = Some peer_mem ->
    ordinary_write_footprint ge (j pid) ready a z -> mapped_access (j who) peer_mem a z ->
    in_backing target (Z.of_nat (length (shared_bytes view))) a z.

Definition shared_pointers_agree (writer reader : meminj) (bytes : list memval) : Prop :=
  forall b ofs q n, In (Fragment (Vptr b ofs) q n) bytes ->
    exists dst, writer b = Some (dst, 0) /\ reader b = Some (dst, 0).

Local Lemma inject_published_bytes j extended peer concrete image :
  inject_incr j extended -> shared_pointers_agree j peer concrete ->
  list_forall2 (memval_inject extended) concrete image -> list_forall2 (memval_inject peer) concrete image.
Proof.
  intros Incr Agree Rel. revert Agree.
  induction Rel as [|x xs y ys Head Tail IH]; intro Agree; constructor.
  - destruct Head as [byte | v v' q n V | mv]; constructor.
    destruct V; try constructor.
    match goal with At : extended ?b = Some _ |- _ =>
      destruct (Agree b _ q n (or_introl eq_refl)) as (dst & Old & Peer);
      pose proof (Incr _ _ _ Old) as Still;
      rewrite Still in At; injection At as <- <-;
      econstructor; [exact Peer | eassumption]
    end.
  - apply IH. intros b ofs q n InTail. exact (Agree b ofs q n (or_intror InTail)).
Qed.

Local Lemma memory_of_replaced s m : state_mem (with_mem s m) = m.
Proof. now destruct s. Qed.

Definition update_injection (j : positive -> meminj) pid local :=
  fun who => if peq who pid then local else j who.

(* Any ordinary scheduled step with these alias and pointer conditions has
   a corresponding Clight step on the common memory, preserving all live
   control projections. In particular this covers storebytes assignments
   as well as scalar writes. *)
Theorem ordinary_view_step_projects_pool ge pid w p s t b target old new j controls common :
  PTree.get pid (processes w) = Some p -> life p = Running s ->
  mapping w = Some (shared_view b old) ->
  ordinary_view_step ge (s, Some (shared_view b old)) E0 (t, Some (shared_view b new)) ->
  running_controls_project ge w j controls (shared_view b old) target common ->
  (forall synced, import_shared (Some (shared_view b old)) (state_mem s) = Some synced ->
    shares_only_backing ge j w pid (with_mem s synced) (shared_view b old) target) ->
  (forall who pr st, who <> pid -> PTree.get who (processes w) = Some pr -> life pr = Running st ->
    shared_pointers_agree (j pid) (j who) new) ->
  exists selected control image,
    PTree.get pid controls = Some control /\ inject_incr (j pid) selected /\
    schedule clight_internal_step ge w pid CStep (install_view w pid p (t, Some (shared_view b new))) /\
    ClightLocal.ordinary_step ge (with_mem control common) image /\
    running_controls_project ge (install_view w pid p (t, Some (shared_view b new)))
      (update_injection j pid selected) (PTree.set pid image controls)
      (shared_view b new) target (state_mem image).
Proof.
  intros Present Live Map View Project Separate Agree.
  pose proof (ordinary_view_step_schedules _ _ _ _ _ _ _ Present Live Map View) as Scheduled.
  destruct (Project _ _ _ Present Live) as (control & synced & Ctl & Imported & Backing & Globals & Blocks & Related).
  inversion View as [before after region region' current Import Step Export]; subst.
  assert (current = synced) as -> by congruence.
  cbn [export_shared shared_block shared_bytes] in Export.
  destruct (Mem.loadbytes (state_mem t) b 0 (Z.of_nat (length old))) as [bytes|] eqn:Read; [|discriminate].
  injection Export as Published. subst bytes.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Read) as Size. rewrite Nat2Z.id in Size.
  destruct (ordinary_step_projects_frame _ _ _ _ _ Globals Blocks Related Step)
    as (selected & image & Incr & Fixed & Blockwise & Lifted & Post & Frame).
  pose proof (Incr _ _ _ Backing) as BackingAfter.
  pose proof (state_projects_dry_memory _ _ _ Post) as Inj.
  destruct (Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ Inj Read BackingAfter) as (out & CommonRead & Publish).
  rewrite Z.add_0_r in CommonRead.
  pose proof (state_projects_dry_memory _ _ _ Related) as InitInj.
  rewrite !memory_of_replaced in InitInj.
  rewrite (memory_of_replaced control common) in Frame.
  assert (forall z k perm, 0 <= z < Z.of_nat (length old) ->
    (Mem.perm common target z k perm <-> Mem.perm (state_mem image) target z k perm)) as CommonPerm.
  { intros z k perm Range.
    pose proof (ordinary_retains_readable_permissions _ _ _ Lifted target z k perm) as Keep.
    rewrite memory_of_replaced in Keep.
    apply Keep; [eapply Mem.mi_mappedblocks; eassumption |].
    eapply Mem.loadbytes_range_perm; [exact CommonRead | lia]. }
  assert (Mem.range_perm (state_mem t) b 0 (0 + Z.of_nat (length new)) Cur Writable) as Writable.
  { intros z Range. rewrite Size in Range.
    pose proof (ordinary_retains_readable_permissions _ _ _ Step b z Cur Writable) as Keep.
    rewrite memory_of_replaced in Keep.
    assert (Mem.valid_block synced b) as Valid by
      exact (Mem.valid_block_inject_1 _ _ _ _ _ _ Backing InitInj).
    assert (Mem.perm (state_mem t) b z Cur Readable) as Readable by
      (eapply Mem.loadbytes_range_perm; [exact Read | exact Range]).
    apply (proj1 (Keep Valid Readable)).
    cbn [import_shared shared_block shared_bytes] in Imported.
    eapply Mem.perm_storebytes_1; [exact Imported |].
    eapply Mem.storebytes_range_perm; [exact Imported | exact Range]. }
  destruct (Mem.range_perm_storebytes _ _ _ _ Writable) as (refreshed & Refresh).
  pose proof (reimport_readback_extends b new (state_mem t) refreshed ltac:(now rewrite Size) Refresh) as Extends.
  exists selected, control, image. split; [exact Ctl |]. split; [exact Incr |].
  split; [exact Scheduled |]. split; [exact Lifted |].
  intros who pr st Found Active.
  cbn [install_view update_life replace_processes processes snd fst] in Found.
  rewrite PTree.gsspec in Found. unfold update_injection.
  destruct (peq who pid) as [->|Other].
  - injection Found as <-. cbn [life] in Active. injection Active as <-.
    exists image, refreshed. split; [apply PTree.gss |]. split; [exact Refresh |].
    split; [exact BackingAfter |]. split; [exact Fixed |]. split; [exact Blockwise |].
    apply replace_projected_memories with (s := t) (t := image); [exact Post |].
    eapply Mem.extends_inject_compose; eassumption.
  - destruct (Project _ _ _ Found Active) as (peer_control & peer_mem & PCtl & PeerImport & Base & Global & Unique & Peer).
    pose proof (state_projects_dry_memory _ _ _ Peer) as PeerInj. rewrite !memory_of_replaced in PeerInj.
    assert (Mem.unchanged_on (fun a z => mapped_access (j who) peer_mem a z /\
      ~ in_backing target (Z.of_nat (length new)) a z) common (state_mem image)) as PeerFrame.
    { eapply Mem.unchanged_on_implies; [exact Frame |]. intros a z (Reach & Outside) _ Write.
      apply Outside. rewrite Size. exact (Separate _ Imported _ _ _ _ _ _ Other Found Active PeerImport Write Reach). }
    destruct (peer_import_projects_after_publish (j who) b target old new out (state_mem st) peer_mem common
      (state_mem image) Base PeerImport PeerInj (eq_sym Size)
      (inject_published_bytes _ _ _ _ _ Incr (Agree _ _ _ Other Found Active) Publish)
      ltac:(now rewrite Size) PeerFrame ltac:(now rewrite Size)) as (_ & fresh & Reimport & PeerAfter).
    exists peer_control, fresh. rewrite PTree.gso by exact Other.
    split; [exact PCtl |]. split; [exact Reimport |].
    split; [exact Base |]. split; [exact Global |]. split; [exact Unique |].
    pose proof (replace_projected_memories _ _ _ _ _ Peer PeerAfter) as Updated.
    now destruct st, peer_control.
Qed.
