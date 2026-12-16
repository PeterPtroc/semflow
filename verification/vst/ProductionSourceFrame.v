From Coq Require Import Lia List ZArith.
From compcert Require Import AST Coqlib Maps Memory Memdata Values.
From SemFlow Require Import ProcessCore ProcessPeerProjection SharedProjection.

Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition mapped_source (j : meminj) b (_ : Z) := j b <> None.

(* Dual of inject_survives_target_frame. A frame need only cover blocks
   named by j, even when the process has allocated new stack blocks. *)
Theorem inject_survives_source_frame j m common after :
  Mem.inject j m common -> Mem.unchanged_on (mapped_source j) m after -> Mem.inject j after common.
Proof.
  intros Inj Frame.
  assert (Back : forall b dst d z k p, j b = Some (dst,d) -> Mem.perm after b z k p -> Mem.perm m b z k p).
  { intros b dst d z k p At Have. eapply Mem.perm_unchanged_on_2; [exact Frame|unfold mapped_source; congruence|
      eapply Mem.valid_block_inject_1; eassumption|exact Have]. }
  destruct Inj as [[Perm Align Contents] Free Valid Disjoint Representable Inverse]. constructor.
  - constructor.
    + intros b dst d z k p At Have. eapply Perm; [exact At|eapply Back; eassumption].
    + intros b dst d ch z p At Range. eapply Align with (ofs:=z) (p:=p); [exact At|].
      intros x Bound. eapply Back; [exact At|now apply Range].
    + intros b z dst d At Have. pose proof (Back _ _ _ _ _ _ At Have) as Old.
      rewrite (Mem.unchanged_on_contents _ _ _ Frame b z ltac:(unfold mapped_source; congruence) Old). eapply Contents; eassumption.
  - intros b New. apply Free. intro Old. apply New. eapply Mem.valid_block_unchanged_on; eassumption.
  - exact Valid.
  - intros b a d c x e z y Neq A B P Q. eapply Disjoint; [exact Neq|exact A|exact B|eapply Back; eassumption|eapply Back; eassumption].
  - intros b a d ofs At [P|P]; eapply Representable; [exact At|left|exact At|right]; eapply Back; eassumption.
  - intros b z a d k p At Have. destruct (Inverse _ _ _ _ _ _ At Have) as [P|P].
    + left. eapply Mem.perm_unchanged_on; [exact Frame|unfold mapped_source; congruence|exact P].
    + right. intro Q. apply P. eapply Back; eassumption.
Qed.

(* Backing bytes are overwritten on import. They may change arbitrarily
   between two controls, but the access rights must still agree. *)
Definition snapshot_frame (j : meminj) b n m after :=
  Mem.unchanged_on (fun a z => mapped_source j a z /\ ~ in_backing b n a z) m after /\
  (forall z k p, 0 <= z < n -> (Mem.perm m b z k p <-> Mem.perm after b z k p)).

Lemma snapshot_refl j b n m : snapshot_frame j b n m m.
Proof. split; [apply Mem.unchanged_on_refl|intros; tauto]. Qed.

Lemma snapshot_trans j b n m mid after :
  snapshot_frame j b n m mid -> snapshot_frame j b n mid after -> snapshot_frame j b n m after.
Proof.
  intros (A & P) (B & Q). split; [eapply Mem.unchanged_on_trans; eassumption|].
  intros z k p H. exact (iff_trans (P _ _ _ H) (Q _ _ _ H)).
Qed.

Lemma snapshot_import j b bytes m after : import_shared (backing b bytes) m = Some after ->
  snapshot_frame j b (Z.of_nat (length bytes)) m after.
Proof.
  cbn [import_shared shared_block shared_bytes]. intro Patch. split.
  - eapply Mem.storebytes_unchanged_on; [exact Patch|]. intros z Bound [_ Away]. apply Away. split; [reflexivity|lia].
  - intros. split; [eapply Mem.perm_storebytes_1|eapply Mem.perm_storebytes_2]; exact Patch.
Qed.

Lemma snapshot_store j b n m after ch a z v :
  Mem.store ch m a z v = Some after -> (j a = None \/ (a = b /\ 0 <= z /\ z + size_chunk ch <= n)) ->
  snapshot_frame j b n m after.
Proof.
  intros Store Allowed. split.
  - eapply Mem.store_unchanged_on; [exact Store|]. intros x Bound [Live Away].
    destruct Allowed as [Private|[-> Range]]; [exact (Live Private)|]. apply Away. split; [reflexivity|lia].
  - intros. split; [eapply Mem.perm_store_1|eapply Mem.perm_store_2]; exact Store.
Qed.

Theorem refresh_source_frame j b bytes m after synced :
  snapshot_frame j b (Z.of_nat (length bytes)) m after -> import_shared (backing b bytes) m = Some synced ->
  exists fresh, import_shared (backing b bytes) after = Some fresh /\ Mem.unchanged_on (mapped_source j) synced fresh.
Proof.
  cbn [import_shared shared_block shared_bytes]. intros (Frame & Rights) Read.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Read) as Range.
  destruct (Mem.range_perm_storebytes after b 0 bytes ltac:(intros z H; apply Rights; [lia|now apply Range])) as (fresh & Write).
  exists fresh. split; [exact Write|]. constructor.
  - rewrite (Mem.nextblock_storebytes _ _ _ _ _ Read), (Mem.nextblock_storebytes _ _ _ _ _ Write).
    eapply Mem.unchanged_on_nextblock; exact Frame.
  - intros a z k p Live Valid. unfold Mem.valid_block in Valid. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Read) in Valid.
    transitivity (Mem.perm m a z k p); [split; [eapply Mem.perm_storebytes_2|eapply Mem.perm_storebytes_1]; exact Read|].
    transitivity (Mem.perm after a z k p); [|split; [eapply Mem.perm_storebytes_1|eapply Mem.perm_storebytes_2]; exact Write].
    destruct (peq a b) as [->|Other].
    + destruct (zlt z 0), (zlt z (Z.of_nat (length bytes))); try (apply Rights; lia).
      all: eapply Mem.unchanged_on_perm; [exact Frame|split; [exact Live|unfold in_backing; lia]|exact Valid].
    + eapply Mem.unchanged_on_perm; [exact Frame|split; [exact Live|unfold in_backing; tauto]|exact Valid].
  - intros a z Live Perm.
    assert (Outside : ~ in_backing b (Z.of_nat (length bytes)) a z \/ in_backing b (Z.of_nat (length bytes)) a z).
    { unfold in_backing. destruct (peq a b); [lia|tauto]. }
    destruct Outside as [Outside|[-> Inside]].
    + pose proof (Mem.perm_storebytes_2 _ _ _ _ _ Read _ _ _ _ Perm) as Old.
      pose proof (Mem.perm_unchanged_on _ _ _ _ _ _ _ Frame (conj Live Outside) Old) as New.
      set (P := fun a z => ~ in_backing b (Z.of_nat (length bytes)) a z).
      assert (Away : forall z, 0 <= z < 0 + Z.of_nat (length bytes) -> ~ P b z) by (unfold P, in_backing; intros; intuition lia).
      rewrite (Mem.unchanged_on_contents _ _ _ (Mem.storebytes_unchanged_on P _ _ _ _ _ Write Away) a z Outside New),
        (Mem.unchanged_on_contents _ _ _ (Mem.storebytes_unchanged_on P _ _ _ _ _ Read Away) a z Outside Old).
      exact (Mem.unchanged_on_contents _ _ _ Frame a z (conj Live Outside) Old).
    + eapply matching_readback_cells; [eapply Mem.loadbytes_storebytes_same; exact Write|eapply Mem.loadbytes_storebytes_same; exact Read|lia].
Qed.

Theorem projected_source_frame j b bytes target common m after :
  projected_view j (shared_view b bytes) target common m -> snapshot_frame j b (Z.of_nat (length bytes)) m after ->
  projected_view j (shared_view b bytes) target common after.
Proof.
  intros (At & synced & Import & Inj) Frame.
  destruct (refresh_source_frame _ _ _ _ _ _ Frame Import) as (fresh & Read & Kept).
  split; [exact At|]. exists fresh. split; [exact Read|]. eapply inject_survives_source_frame; eassumption.
Qed.
