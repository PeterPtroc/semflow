From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import BufferCheckExecution ProductionTaskImage.
From SemFlow Require Buffer.
Local Open Scope Z_scope.

Definition slot_pos total := 16 + 24 * total.
Definition lane_pos lane := 4 + 4 * Buffer.lane_index lane.
Definition lane_count (lane : bool) (na nb : Z) := if lane then nb else na.
Definition incremented lane na nb := Vint (Int.repr (lane_count lane na nb + 1)).
Definition appended m b na nb id lane value owner after := exists copied,
  task_stores m b (slot_pos (na+nb)) id (Buffer.lane_index lane) value owner copied /\
  Mem.store Mint32 copied b (lane_pos lane) (incremented lane na nb) = Some after.

Lemma lane_load m b cap na nb lane : buffer_words m b cap na nb ->
  Mem.load Mint32 m b (lane_pos lane) = Some (Vint (Int.repr (lane_count lane na nb))).
Proof. intros (_ & A & B). destruct lane; [exact B|exact A]. Qed.

Lemma append_exists m b cap na nb id lane value owner :
  Buffer.legal_counts cap na nb -> na+nb < cap -> Mem.range_perm m b 0 784 Cur Writable ->
  exists after, appended m b na nb id lane value owner after.
Proof.
  intros (Cap & Na & Nb & Sum) Room Perm.
  destruct (task_stores_exist m b (slot_pos (na+nb)) id (Buffer.lane_index lane) value owner)
    as (copied & Copy).
  - intros p Bounds. apply Perm. unfold slot_pos in Bounds. lia.
  - exists (2+3*(na+nb)). unfold slot_pos. lia.
  - pose proof (proj2 (proj2 (task_stores_effect _ _ _ _ _ _ _ _ Copy))) as Keep.
    assert (W : Mem.valid_access m Mint32 b (lane_pos lane) Writable).
    { split; [intros p Bounds; apply Perm; destruct lane;
        [change (8 <= p < 12) in Bounds|change (4 <= p < 8) in Bounds]; lia|].
      exists (1+Buffer.lane_index lane). unfold lane_pos. cbn [align_chunk]. lia. }
    destruct (Mem.valid_access_store _ _ _ _ (incremented lane na nb) (Keep _ _ _ _ W)) as (after & Store).
    exists after, copied. auto.
Qed.

Lemma copy_keeps_words m b cap na nb id kind value owner copied :
  Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  task_stores m b (slot_pos (na+nb)) id kind value owner copied -> buffer_words copied b cap na nb.
Proof.
  intros (Cap & Na & Nb & Sum) (K & A & B) Copy.
  pose proof (proj1 (proj2 (task_stores_effect _ _ _ _ _ _ _ _ Copy))) as Keep.
  repeat split; (eapply Mem.load_unchanged_on; [exact Keep| |assumption]);
    intros; unfold away_from, slot_pos; cbn [size_chunk] in *; lia.
Qed.

Definition bumped n lane side := n + Buffer.count_delta lane side.

Theorem append_effect m b cap na nb id lane value owner after :
  Buffer.legal_counts cap na nb -> buffer_words m b cap na nb -> na+nb < cap -> lane_count lane na nb < cap-1 ->
  appended m b na nb id lane value owner after ->
  Buffer.legal_counts cap (bumped na lane false) (bumped nb lane true) /\
  buffer_words after b cap (bumped na lane false) (bumped nb lane true) /\
  task_image after b (slot_pos (na+nb)) id (Buffer.lane_index lane) value owner /\
  Mem.unchanged_on (fun x p => away_from b (lane_pos lane) 4 x p /\ away_from b (slot_pos (na+nb)) 24 x p) m after.
Proof.
  intros Counts Words Room Lane (copied & Copy & Store).
  destruct (copy_keeps_words _ _ _ _ _ _ _ _ _ _ Counts Words Copy) as (K & A & B).
  destruct (task_stores_effect _ _ _ _ _ _ _ _ Copy) as (Image & Keep & _).
  destruct Counts as (Cap & Na & Nb & Sum).
  assert (Kept : Mem.unchanged_on (away_from b (lane_pos lane) 4) copied after).
  { eapply Mem.store_unchanged_on; [exact Store|]. unfold away_from. cbn [size_chunk]. intros; lia. }
  split; [unfold Buffer.legal_counts, bumped, Buffer.count_delta; destruct lane; simpl in Lane |- *; repeat split; lia|].
  split.
  - unfold bumped, Buffer.count_delta. destruct lane; cbn [Bool.eqb]; rewrite Z.add_0_r;
      change (lane_pos true) with 8 in *; change (lane_pos false) with 4 in *;
      repeat split; first [rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity
        |rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (cbn [size_chunk]; lia); assumption].
  - split.
    + eapply keep_task_image; [exact Kept| |exact Image].
      intros p Range. unfold away_from. right; right. unfold slot_pos in Range.
      destruct lane; [change (8+4 <= p)|change (4+4 <= p)]; lia.
    + eapply Mem.unchanged_on_trans; eapply Mem.unchanged_on_implies; [exact Keep| |exact Kept|]; tauto.
Qed.
