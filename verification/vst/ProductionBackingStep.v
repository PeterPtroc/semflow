From Coq Require Import Lia List Relation_Operators ZArith.
From compcert Require Import Clight Coqlib Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBackingFrame ProductionBlockFrame
  ProductionClightFrame ProductionSourceFrame.
From SemFlow Require ClightProjection MainMmap MmapGuard ProductionPeer.

Local Open Scope Z_scope.

Definition mapped_pool w b n := (exists bytes, mapping w = Some (shared_view b bytes) /\ Z.of_nat (length bytes) = n) /\
  running_backing w b n.

(* The scheduler can export only a readable backing. This rules out a
   successful return which freed any part of the shared allocation. *)
Lemma readable_backing ge s t b n :
  MmapGuard.linux_step ge s t -> exact_backing (state_mem s) b n ->
  Mem.range_perm (state_mem t) b 0 n Cur Readable -> exact_backing (state_mem t) b n.
Proof.
  intros Step First Read. destruct Step as [s t Ordinary|]; [|exact First].
  destruct First as ((Valid & Limit) & Full).
  pose proof (fun z k p => ClightProjection.ordinary_retains_readable_permissions _ _ _ Ordinary b z k p Valid) as Keep.
  split; [split|].
  - eapply ordinary_keeps_blocks; eassumption.
  - intros z Write. apply Limit. apply (proj2 (Keep z Cur Writable ltac:(eapply Mem.perm_implies; [exact Write|constructor]))). exact Write.
  - intros z Inside. apply (proj1 (Keep z Cur Freeable (Read z Inside))). now apply Full.
Qed.

Lemma storev_backing ch m addr v after b n :
  Mem.storev ch m addr v = Some after -> exact_backing m b n -> exact_backing after b n.
Proof.
  destruct addr; cbn [Mem.storev]; try discriminate. intros Store ((Valid & Limit) & Full).
  split; [split|].
  - unfold Mem.valid_block. now rewrite (Mem.nextblock_store _ _ _ _ _ _ Store).
  - intros z Write. apply Limit. eapply Mem.perm_store_2; eassumption.
  - intros z Range. eapply Mem.perm_store_1; [exact Store|now apply Full].
Qed.

Lemma reduced_backing ge w pid p st op next after b n :
  reduce MmapGuard.linux_step ge pid p w st op (Running next) after -> mapping w <> None ->
  exact_backing (state_mem st) b n -> Mem.range_perm (state_mem next) b 0 n Cur Readable ->
  exact_backing (state_mem next) b n.
Proof.
  intros Step Active Full Read. inversion Step; subst; cbn [state_mem syscall] in Full, Read |- *;
    try exact Full; try contradiction; try solve [unfold set_errno in *; eapply storev_backing; eassumption].
  - eapply readable_backing; eassumption.
  - match goal with Eq : errno_after_semop _ _ ?r _ _ |- _ => destruct r; cbn [errno_after_semop] in Eq;
      [subst; exact Full|destruct Eq as [_ Store]|destruct Eq as [_ [_ Store]]] end;
      unfold set_errno in Store; eapply storev_backing; eassumption.
Qed.

Lemma imported_backing b bytes m synced :
  import_shared (Some (shared_view b bytes)) m = Some synced -> exact_backing m b (Z.of_nat (length bytes)) ->
  exact_backing synced b (Z.of_nat (length bytes)).
Proof.
  intros Import Full. eapply backing_frame with (j := fun a => Some (a,0));
    [discriminate|exact Full|eapply snapshot_import; exact Import].
Qed.

Theorem scheduled_backing ge w pid op after b n :
  schedule MmapGuard.linux_step ge w pid op after -> mapped_pool w b n -> mapped_pool after b n.
Proof.
  intros Step ((bytes & Map & <-) & Rights). split; [|intros who q next Found Live].
  { destruct (ProductionPeer.scheduled_frame _ _ _ _ _ _ Step _ _ Map) as (new & View & Len).
    exists new. split; [exact View|now rewrite Len]. }
  inversion Step as [before reduced self proc st synced event result region Present Run Import Reduce Export]; subst.
  rewrite Map in Import. pose proof (imported_backing _ _ _ _ Import (Rights _ _ _ Present Run)) as Full.
  cbn [update_life replace_processes processes] in Found. rewrite PTree.gsspec in Found.
  destruct (peq who pid) as [->|Other].
  - injection Found as <-. cbn [life] in Live. subst result.
    assert (Same : mapping reduced = Some (shared_view b bytes)) by (destruct Reduce; congruence || exact Map).
    eapply reduced_backing; [exact Reduce|congruence|now destruct st|].
    cbn [reconcile] in Export. rewrite Same in Export. cbn [export_shared shared_block shared_bytes] in Export.
    destruct (Mem.loadbytes _ _ _ _) eqn:Load; [exact (Mem.loadbytes_range_perm _ _ _ _ _ Load)|discriminate Export].
  - assert (Keep : PTree.get who (processes w) = Some q -> exact_backing (state_mem next) b (Z.of_nat (length bytes)))
      by (intro At; eapply Rights; eassumption).
    inversion Reduce; subst; try solve [apply Keep; exact Found].
    + cbn [after_fork processes] in Found. destruct (Pos.eq_dec who child) as [->|Different].
      * rewrite PTree.gss in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
        match goal with Eq : _ = with_mem st synced |- _ =>
          apply (f_equal state_mem) in Eq; destruct st; cbn [with_mem state_mem syscall] in Eq; subst; exact Full end.
      * apply Keep. now rewrite PTree.gso in Found.
    + cbn [after_reap replace_processes processes] in Found. apply Keep. rewrite PTree.grspec in Found.
      destruct (PTree.elt_eq who child); [discriminate Found|exact Found].
Qed.

Theorem initialization_backing ge pid w after b n :
  MainMmap.linux_c_steps ge pid w after -> mapped_pool w b n -> mapped_pool after b n.
Proof. induction 1; intro Start; [exact Start|apply IHclos_refl_trans_1n; eapply scheduled_backing; eassumption]. Qed.

Lemma wake_backing p req time m reason next b n :
  wake_sleep p req time m reason next -> exact_backing m b n -> exact_backing (state_mem next) b n.
Proof.
  intros Wake Full. destruct Wake; cbn [state_mem]; [exact Full| |unfold set_errno in *; eapply storev_backing; eassumption].
  match goal with Write : write_timespec _ _ _ _ = _, Err : set_errno _ _ _ = _ |- _ =>
    unfold set_errno in Err; unfold write_timespec in Write;
    destruct (Mem.storev _ _ _ _) as [middle|] eqn:First in Write; [|discriminate Write];
    eapply storev_backing; [exact Err|eapply storev_backing; [exact Write|eapply storev_backing; eassumption]] end.
Qed.

Theorem timed_backing rt op after b n :
  timed_step MmapGuard.linux_step rt op after -> mapped_pool (timed_process_host rt) b n ->
  mapped_pool (timed_process_host after) b n.
Proof.
  intros Step Pool. destruct Step as [m now requests future Later
    |m now requests prod pid next Idle (prog & Link & Schedule)
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    [exact Pool|eapply scheduled_backing; eassumption|exact Pool|].
  cbn [timed_process_host] in Pool |- *. destruct Pool as ((bytes & Map & <-) & Rights).
  rewrite Map in Import, Export. split.
  - cbn [export_shared shared_block shared_bytes] in Export.
    destruct (Mem.loadbytes _ _ _ _) as [fresh|] eqn:Load; [|discriminate Export].
    injection Export as <-. exists fresh. split; [reflexivity|].
    rewrite (Mem.loadbytes_length _ _ _ _ _ Load), Z2Nat.id; lia.
  - intros who q st Found Live. cbn [update_life replace_processes processes] in Found.
    rewrite PTree.gsspec in Found. destruct (peq who pid) as [->|Other]; [|eapply Rights; eassumption].
    injection Found as <-. cbn [life] in Live. injection Live as <-.
    eapply wake_backing; [exact Wake|eapply imported_backing; [exact Import|eapply Rights; eassumption]].
Qed.
