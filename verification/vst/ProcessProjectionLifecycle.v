From Coq Require Import List PArith ZArith.
From compcert Require Import Coqlib Maps Memory Values Integers Memdata Clight.
From VST.sepcomp Require Import mem_lemmas.
From SemFlow Require Import SysV ProcessCore ProcessMutex SharedProjection.

Local Open Scope Z_scope.

(* A process that returns the imported memory unchanged already observes
   the current mapping. Refreshing it again gives the same dry memory. *)
Theorem synced_import_idempotent view m synced :
  import_shared (Some view) m = Some synced -> import_shared (Some view) synced = Some synced.
Proof.
  destruct view as [b bytes]. intro Imported.
  destruct (import_new_backing b bytes bytes m synced eq_refl Imported) as (same & Direct & Reimport).
  assert (same = synced) as -> by congruence. exact Reimport.
Qed.

Definition self_neutral m := Mem.inject_neutral (Mem.nextblock m) m.

Local Lemma alloc_preserves_neutral m lo hi allocated b :
  Mem.alloc m lo hi = (allocated, b) -> self_neutral m -> self_neutral allocated.
Proof.
  intros Alloc Neutral. unfold self_neutral.
  rewrite (Mem.nextblock_alloc _ _ _ _ _ Alloc).
  assert (Plt (Mem.nextblock m) (Pos.succ (Mem.nextblock m))) as Extend by apply Plt_succ.
  eapply Mem.alloc_inject_neutral; [exact Alloc | | exact Extend].
  constructor.
  - intros src dst delta ofs k p At Perm.
    apply flatinj_E in At as (-> & -> & _). now rewrite Z.add_0_r.
  - intros src dst delta chunk ofs p At _. apply flatinj_E in At as (_ & -> & _). apply Z.divide_0_r.
  - intros src ofs dst delta At Access.
    apply flatinj_E in At as (-> & -> & _). rewrite Z.add_0_r.
    pose proof (Mem.perm_valid_block _ _ _ _ _ Access) as Valid.
    pose proof (Mem.mi_memval _ _ _ Neutral _ _ _ _ (flatinj_I _ _ Valid) Access) as Before.
    rewrite Z.add_0_r in Before.
    eapply memval_inject_incr; [exact Before |].
    intros key dst disp Covered. eapply flatinj_mono; eassumption.
Qed.

Local Lemma zero_fill_preserves_neutral m b n ready :
  self_neutral m -> Mem.valid_block m b ->
  Mem.storebytes m b 0 (repeat (Byte Byte.zero) n) = Some ready -> self_neutral ready.
Proof.
  intros Neutral Valid Store.
  pose proof (Mem.neutral_inject _ Neutral) as Injected.
  assert (list_forall2 (memval_inject (Mem.flat_inj (Mem.nextblock m)))
    (repeat (Byte Byte.zero) n) (repeat (Byte Byte.zero) n)) as Zeros.
  { clear Store. induction n as [|n IH]; cbn [repeat].
    - constructor.
    - constructor; [constructor | exact IH]. }
  destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Injected Store (flatinj_I _ _ Valid) Zeros)
    as (also_ready & TargetStore & Result).
  rewrite Z.add_0_r in TargetStore.
  assert (also_ready = ready) as -> by congruence.
  unfold self_neutral, Mem.inject_neutral. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store).
  exact (Mem.mi_inj _ _ _ Result).
Qed.

Theorem production_mapping_transition w pid b size w' :
  clight_production_fragment w pid (Mapped b size) w' ->
  mapping w = None /\ exists p before allocated ready k,
    PTree.get pid (processes w) = Some p /\ life p = Running before /\
    Mem.alloc (state_mem before) 0 size = (allocated, b) /\
    Mem.storebytes allocated b 0 (repeat (Byte Byte.zero) (Z.to_nat size)) = Some ready /\
    w' = update_life (replace_mapping w (shared_view b (repeat (Byte Byte.zero) (Z.to_nat size))))
      pid p (Running (Returnstate (Vptr b Ptrofs.zero) k ready)).
Proof.
  intros (prog & Linked & Step).
  inversion Step as [x reduced who p before synced event next region Present Live Import Reduce Export]; subst.
  inversion Reduce; subst.
  match goal with NoneMapped : mapping w = None |- _ => rewrite NoneMapped in Import end.
  cbn [import_shared] in Import. injection Import as <-.
  assert (state_mem (with_mem before (state_mem before)) = state_mem before) as Synced by now destruct before.
  match goal with At : _ = with_mem before (state_mem before) |- _ =>
    apply (f_equal state_mem) in At; rewrite Synced in At; cbn [state_mem syscall] in At; subst m
  end.
  match goal with Fill : Mem.storebytes allocated b 0 ?bytes = Some ready |- _ =>
    assert (import_shared (Some (shared_view b bytes)) allocated = Some ready) as Imported by exact Fill
  end.
  pose proof (shared_snapshot_round_trip _ _ _ Imported) as Exported.
  cbn [reconcile state_mem replace_mapping mapping] in Export.
  rewrite Exported in Export. injection Export as <-.
  split; [assumption |]. exists p, before, allocated, ready, k.
  repeat split; assumption || reflexivity.
Qed.

(* This starts the memory projection at the modeled mmap reply. The main
   control-flow proof must establish that it is the only running process
   and that its pre-mapping memory is well-defined. *)
Theorem first_mapping_projects w pid b size w' :
  clight_production_fragment w pid (Mapped b size) w' ->
  (forall who p s, PTree.get who (processes w) = Some p -> life p = Running s ->
    who = pid /\ self_neutral (state_mem s)) ->
  exists ready,
    mapping w' = Some (shared_view b (repeat (Byte Byte.zero) (Z.to_nat size))) /\
    self_neutral ready /\
    running_views_project (fun _ => Mem.flat_inj (Mem.nextblock ready)) w'
      (shared_view b (repeat (Byte Byte.zero) (Z.to_nat size))) b ready.
Proof.
  intros Step Alone.
  destruct (production_mapping_transition _ _ _ _ _ Step)
    as (_ & p & before & allocated & ready & k & Present & Live & Allocation & Fill & ->).
  destruct (Alone _ _ _ Present Live) as (_ & WellDefined).
  assert (self_neutral allocated) as Allocated by (eapply alloc_preserves_neutral; eassumption).
  assert (Mem.valid_block allocated b) as NewBlock by (eapply Mem.valid_new_block; eassumption).
  assert (self_neutral ready) as Ready by (eapply zero_fill_preserves_neutral; eassumption).
  exists ready. split; [reflexivity |]. split; [exact Ready |].
  intros peer pr s Found RunningAt. cbn [update_life replace_processes replace_mapping processes] in Found.
  rewrite PTree.gsspec in Found. destruct (peq peer pid) as [-> | Other].
  - injection Found as <-. cbn [life] in RunningAt. injection RunningAt as <-.
    split.
    + cbn [shared_block]. apply flatinj_I.
      eapply Mem.storebytes_valid_block_1; eassumption.
    + exists ready. split; [|now apply Mem.neutral_inject].
      exact (synced_import_idempotent (shared_view b (repeat (Byte Byte.zero) (Z.to_nat size))) allocated ready Fill).
  - destruct (Alone _ _ _ Found RunningAt) as (Same & _). contradiction.
Qed.

Local Lemma scheduled_semop_peer transition ge w pid batch ret w' peer :
  schedule transition ge w pid (SemopEnded batch ret) w' -> peer <> pid ->
  PTree.get peer (processes w') = PTree.get peer (processes w).
Proof.
  intros Step Other. inversion Step; subst.
  match goal with R : reduce _ _ _ _ _ _ (SemopEnded _ _) _ _ |- _ => inversion R; subst end.
  cbn [update_life replace_processes after_semop processes]. now rewrite PTree.gso.
Qed.

Theorem committed_semop_projects w pid batch w' f view target common :
  clight_production_fragment w pid (SemopEnded batch Committed) w' ->
  mapping w = Some view -> running_views_project f w view target common ->
  mapping w' = Some view /\ running_views_project f w' view target common.
Proof.
  intros Step Mapping Project. destruct Step as (prog & Linked & Scheduled).
  split.
  - rewrite (committed_semop_preserves_mapping _ _ _ _ _ _ Scheduled). exact Mapping.
  - intros peer p s Found RunningAt. destruct (Pos.eq_dec peer pid) as [->|Other].
    + assert (exists pr st, PTree.get pid (processes w) = Some pr /\ life pr = Running st) as Active.
      { inversion Scheduled; subst; eauto. }
      destruct Active as (pr & before & Present & Live).
      destruct (committed_semop_resumes_synced _ _ _ _ _ _ (ex_intro _ prog (conj Linked Scheduled)) Present Live)
        as (k & m & Imported & AfterAt).
      rewrite Mapping in Imported. rewrite AfterAt in Found. injection Found as <-.
      cbn [life] in RunningAt. injection RunningAt as <-.
      destruct (Project _ _ _ Present Live) as (Base & synced & Import & Inj).
      assert (synced = m) as -> by congruence. split; [exact Base |].
      exists m. split; [eapply synced_import_idempotent; exact Imported | exact Inj].
    + rewrite (scheduled_semop_peer _ _ _ _ _ _ _ _ Scheduled Other) in Found.
      exact (Project _ _ _ Found RunningAt).
Qed.

Theorem exit_projects w pid code w' f view target common :
  clight_production_fragment w pid (Exited code) w' ->
  mapping w = Some view -> running_views_project f w view target common ->
  mapping w' = Some view /\ running_views_project f w' view target common.
Proof.
  intros (prog & Linked & Step) Mapping Project.
  inversion Step as [x reduced who p before synced event next region Present Live Import Reduce Export]; subst.
  inversion Reduce; subst. cbn [reconcile exit_semantics mapping] in Export. injection Export as <-.
  split; [exact Mapping |].
  intros peer pr s Found RunningAt.
  cbn [update_life replace_processes exit_semantics processes] in Found.
  rewrite PTree.gsspec in Found. destruct (peq peer pid) as [->|Other].
  - injection Found as <-. discriminate RunningAt.
  - exact (Project _ _ _ Found RunningAt).
Qed.
