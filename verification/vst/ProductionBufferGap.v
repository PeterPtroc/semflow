From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ProductionBufferAppend ProductionBufferScan ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation typ j := (Buffer.lane_index (Buffer.item_b j)).
Local Notation value j := (Int.signed (Buffer.item_value j)).
Local Notation owner j := (Int64.unsigned (Buffer.item_owner j)).

(* The logical queue already excludes the selected item. Exactly one
   physical slot is skipped. Each copy advances that gap by one. *)
Definition gap_image m b rest gap := forall p, 0 <= p < Zlength rest ->
  item_image m b (slot_pos (if Z_lt_dec p gap then p else p+1)) (Znth p rest).
Definition queue_values rest v := (exists j, In j rest /\ v = Buffer.item_id j) \/
  (exists i, v = Vint i) \/ (exists i, v = Vlong i).

Lemma mapped_allow ge b n permitted allowed s t :
  mapped_path ge b n permitted s t -> (forall v, permitted v -> allowed v) -> mapped_path ge b n allowed s t.
Proof.
  intros Path Widen. induction Path as [s|s mid t (Step & Edit) Tail IH]; [constructor|].
  eapply rt1n_trans; [split; [exact Step|]|exact IH]. destruct Edit as [Same|(ch & p & v & Lo & Hi & Can & Store)].
  - now left.
  - right. exists ch, p, v. exact (conj Lo (conj Hi (conj (Widen _ Can) Store))).
Qed.

Lemma gap_start m b live i : live_image m b live -> 0 <= i < Zlength live ->
  gap_image m b (remove_Znth i live) i.
Proof.
  intros Slots Range p P. rewrite Zlength_remove_Znth in P by lia. unfold remove_Znth.
  destruct (Z_lt_dec p i).
  - rewrite Znth_app1 by (rewrite Zlength_sublist; lia). rewrite Znth_sublist by lia. rewrite Z.add_0_r. apply Slots; lia.
  - rewrite Znth_app2 by (rewrite Zlength_sublist; lia). rewrite Zlength_sublist by lia.
    rewrite Znth_sublist by lia. replace (p - (i-0) + (i+1)) with (p+1) by lia. apply Slots; lia.
Qed.

Lemma gap_end m b rest : gap_image m b rest (Zlength rest) -> live_image m b rest.
Proof. intros Image p P. specialize (Image p P). destruct (Z_lt_dec p (Zlength rest)); [exact Image|lia]. Qed.

Lemma move_gap m b rest gap :
  gap_image m b rest gap -> 0 <= gap < Zlength rest -> Zlength rest < 32 -> Mem.range_perm m b 0 784 Cur Writable ->
  let j := Znth gap rest in exists id after, Buffer.item_id j = ptr id /\
    task_image m b (slot_pos (gap+1)) id (typ j) (value j) (owner j) /\
    task_stores m b (slot_pos gap) id (typ j) (value j) (owner j) after /\
    gap_image after b rest (gap+1) /\ Mem.range_perm after b 0 784 Cur Writable /\
    Mem.unchanged_on (away_from b 16 768) m after.
Proof.
  intros Image Range Limit Perm j. pose proof (Image gap Range) as Source.
  destruct (Z_lt_dec gap gap); [lia|]. destruct Source as (id & Id & Read).
  destruct (task_stores_exist m b (slot_pos gap) id (typ j) (value j) (owner j)) as (after & Copy).
  - intros p Bounds. apply Perm. unfold slot_pos in Bounds. lia.
  - exists (2+3*gap). unfold slot_pos. lia.
  - destruct (task_stores_effect _ _ _ _ _ _ _ _ Copy) as (Write & Keep & _).
    exists id, after. refine (conj Id (conj Read (conj Copy _))). split.
    + intros p P. destruct (Z.eq_dec p gap) as [->|Other].
      * destruct (Z_lt_dec gap (gap+1)); [exists id; exact (conj Id Write)|lia].
      * destruct (Image p P) as (src & Source & Cells). exists src. split; [exact Source|].
        destruct (Z_lt_dec p gap), (Z_lt_dec p (gap+1)); try lia;
          (eapply keep_task_image; [exact Keep| |exact Cells]); unfold away_from, slot_pos; intros; lia.
    + split.
      * destruct Copy as (a & c & d & A & C & D & E). intros p P.
        eapply Mem.perm_store_1; [exact E|]. eapply Mem.perm_store_1; [exact D|].
        eapply Mem.perm_store_1; [exact C|]. eapply Mem.perm_store_1; [exact A|exact (Perm p P)].
      * eapply Mem.unchanged_on_implies; [exact Keep|]. unfold away_from, slot_pos. intros; lia.
Qed.

Lemma copy_in_queue rest i id : 0 <= i < Zlength rest -> Buffer.item_id (Znth i rest) = ptr id ->
  forall v, copy_values id v -> queue_values rest v.
Proof.
  intros Bound Id v [->|Scalar]; [left|now right]. exists (Znth i rest). split; [now apply Znth_In|now symmetry].
Qed.
