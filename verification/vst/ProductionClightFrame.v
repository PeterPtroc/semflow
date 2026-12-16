From Coq Require Import Lia List ZArith.
From compcert Require Import AST Ctypes Clight Cop Integers Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProductionSourceFrame.
From SemFlow Require ClightLocal MmapGuard.

Local Open Scope Z_scope.

(* An exact allocation bound turns a successful store to the backing
   block into a proof that all its bytes are refreshed on the next import. *)
Definition backing_bound m b n := Mem.valid_block m b /\ forall z, Mem.perm m b z Cur Writable -> 0 <= z < n.

Lemma bound_frame j b n m after :
  j b <> None -> backing_bound m b n -> snapshot_frame j b n m after -> backing_bound after b n.
Proof.
  intros At (Valid & Range) (Frame & Rights). split; [eapply Mem.valid_block_unchanged_on; eassumption|].
  intros z Write. destruct (Z_lt_dec z 0), (Z_lt_dec z n); try lia.
  all: apply Range; eapply Mem.perm_unchanged_on_2; [exact Frame|split; [exact At|unfold ProcessPeerProjection.in_backing; lia]|exact Valid|exact Write].
Qed.

Lemma private_frame j b n m after :
  j b <> None -> Mem.valid_block m b -> Mem.unchanged_on (mapped_source j) m after -> snapshot_frame j b n m after.
Proof.
  intros At Valid Keep. split.
  - eapply Mem.unchanged_on_implies; [exact Keep|]. intros a z [Live _] _. exact Live.
  - intros. eapply Mem.unchanged_on_perm; [exact Keep|exact At|exact Valid].
Qed.

Lemma private_frees j ranges m after :
  Mem.free_list m ranges = Some after -> (forall a, block_in_ranges ranges a -> j a = None) ->
  Mem.unchanged_on (mapped_source j) m after.
Proof.
  revert m. induction ranges as [|[[a lo] hi] rest IH]; intros m Free Private; cbn [Mem.free_list] in Free.
  - injection Free as <-. apply Mem.unchanged_on_refl.
  - destruct (Mem.free m a lo hi) as [mid|] eqn:Release; [|discriminate].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.free_unchanged_on; [exact Release|]. intros z Bound Live. apply Live. apply Private. exists lo, hi. now left.
    + eapply IH; [exact Free|]. intros x (l & h & In). apply Private. exists l, h. now right.
Qed.

Lemma permitted_store j b n m after ch a z v :
  backing_bound m b n -> (j a = None \/ a = b) -> Mem.store ch m a z v = Some after -> snapshot_frame j b n m after.
Proof.
  intros (_ & Bound) [Private | ->] Store; eapply snapshot_store; try exact Store; [now left|].
  right. split; [reflexivity|]. destruct (Mem.store_valid_access_3 _ _ _ _ _ _ Store) as (Write & _).
  pose proof (size_chunk_pos ch). pose proof (Bound z (Write z ltac:(lia))).
  pose proof (Bound _ (Write (z + size_chunk ch - 1) ltac:(lia))). lia.
Qed.

Lemma assignment_frame ge j b n ty m a ofs bf v after :
  backing_bound m b n -> (j a = None \/ a = b) -> assign_loc ge ty m a ofs bf v after -> snapshot_frame j b n m after.
Proof.
  intros Bound Permit Assign. destruct Assign.
  - eapply permitted_store; eassumption.
  - match goal with Store : Mem.storebytes _ _ _ _ = _ |- _ =>
      split; [eapply Mem.storebytes_unchanged_on; [exact Store|]|
        intros; split; [eapply Mem.perm_storebytes_1|eapply Mem.perm_storebytes_2]; exact Store];
      intros z Inside [Live Away]; destruct Permit as [Private | ->]; [exact (Live Private)|]; apply Away;
      split; [reflexivity|apply (proj2 Bound); eapply Mem.storebytes_range_perm; eassumption] end.
  - match goal with Bits : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Bits; subst end.
    eapply permitted_store; eassumption.
Qed.

(* An empty free range may name the backing block. Any byte of a
   nonempty range would have been writable before and unreadable after. *)
Lemma exported_frees j b n ranges m after :
  Mem.free_list m ranges = Some after -> backing_bound m b n ->
  Mem.range_perm after b 0 n Cur Readable ->
  (forall a, block_in_ranges ranges a -> j a = None \/ a = b) ->
  Mem.unchanged_on (mapped_source j) m after.
Proof.
  revert m. induction ranges as [|[[a lo] hi] rest IH]; intros m Free (Valid & Limit) Read Edit;
    cbn [Mem.free_list] in Free.
  - injection Free as <-. apply Mem.unchanged_on_refl.
  - destruct (Mem.free m a lo hi) as [mid|] eqn:Release; [|discriminate Free].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.free_unchanged_on; [exact Release|]. intros z Range Live.
      destruct (Edit a ltac:(exists lo, hi; now left)) as [Gone| ->]; [exact (Live Gone)|].
      assert (Inside : 0 <= z < n) by (apply Limit; eapply Mem.perm_implies;
        [eapply Mem.free_range_perm; eassumption|constructor]).
      exact (Mem.perm_free_2 _ _ _ _ _ Release z Cur Readable Range
        (proj1 (Mem.perm_free_list _ _ _ _ _ _ _ Free (Read z Inside)))).
    + eapply IH; [exact Free|split|exact Read|].
      * eapply Mem.valid_block_free_1; eassumption.
      * intros z Write. apply Limit. eapply Mem.perm_free_3; eassumption.
      * intros x (l & h & In). apply Edit. exists l, h. now right.
Qed.

Definition permitted_edit ge (j : meminj) b s := forall a, edited_block ge s a -> j a = None \/ a = b.

Theorem linux_clight_frame ge j b n s t :
  MmapGuard.linux_step ge s t -> j b <> None -> backing_bound (state_mem s) b n -> permitted_edit ge j b s ->
  Mem.range_perm (state_mem t) b 0 n Cur Readable -> snapshot_frame j b n (state_mem s) (state_mem t).
Proof.
  intros Step At Bound Edit Read. destruct Step as [s t Step|]; [|apply snapshot_refl].
  destruct Step; cbn [state_mem] in *; try apply snapshot_refl.
  { eapply assignment_frame; [exact Bound| |eassumption].
    apply Edit. exists ofs, bf. assumption. }
  all: eapply private_frame; [exact At|exact (proj1 Bound)|].
  all: try solve [eapply ClightProjection.entry_keeps_old_bytes; eassumption].
  all: eapply exported_frees; [eassumption|exact Bound|exact Read|]; intros x In; apply Edit; cbn [edited_block]; auto.
Qed.
