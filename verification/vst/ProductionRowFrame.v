From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionAdmission ProductionBalance ProductionBufferAppend
  ProductionBufferRemove ProductionCriticalImage ProductionLockedPool ProductionGetReturn ProductionPutSource ProductionQueueImage
  ProductionRecordImage ProductionRound ProductionTaskImage ProductionTaskLoads ProductionTraceProjection SysV.
From SemFlow Require Buffer ConfigTask Input TraceRecordWrite.
Local Open Scope Z_scope.

Definition row_region (b : block) i x z := x = b /\ row_offset i <= z < row_offset i + 32.

Lemma image_frame m after b r actor id pid ev result kind na nb :
  Mem.unchanged_on (row_region b r) m after -> image_at m b r actor id pid ev result kind na nb ->
  image_at after b r actor id pid ev result kind na nb.
Proof.
  intros Keep (A & D & P & E & R & K & Na & Nb). unfold image_at. repeat split.
  all: eapply Mem.load_unchanged_on; [exact Keep| |assumption]; intros; split; [reflexivity|simpl in *; lia].
Qed.

Theorem suffix_image b m i final index r actor id pid ev result kind na nb :
  row_suffix b m i final index -> 0 <= r < i -> image_at m b r actor id pid ev result kind na nb ->
  image_at final b r actor id pid ev result kind na nb.
Proof.
  induction 1 as [m i|m i bytes raw base peer final index From To Size Tail IH|
    m i a d after final index Space Store Tail IH]; intros Range Image; [exact Image| |].
  - apply IH; [exact Range|]. eapply image_import; [exact From|exact To|lia|unfold row_offset; lia|exact Image].
  - apply IH; [lia|]. eapply image_frame; [|exact Image]. eapply Mem.unchanged_on_implies;
      [exact (trace_frame _ _ _ _ _ _ Space Store)|].
    unfold row_region, row_offset, outside_record, TraceRecordWrite.slot_offset. intros; lia.
Qed.

Theorem edit_frame conf tasks b m na nb live i acquire release after xa xb out v r :
  counted conf tasks b m na nb live i -> balanced m b (Input.capacity conf) na nb v -> set_in_range v ->
  checked_batch acquire v = Some (sum_batch acquire v) ->
  queue_edit conf tasks b m na nb live acquire release after xa xb out ->
  0 <= r -> Mem.unchanged_on (row_region b r) m after.
Proof.
  intros (Queue & Read) Balance Range Check Edit Nonnegative. unfold row_region, row_offset.
  destruct Edit as [j job after t side pa Index Match Store|ge n k x written t j after side Apart Get|
    t Zero| |t n after Count Store]; try apply Mem.unchanged_on_refl.
  - assert (Batch : admission_batch (PutOn side) = begin_put_batch t) by (unfold side; destruct t; reflexivity).
    rewrite <- Batch in Check. destruct (committed_admission (PutOn side) _ _ _ _ _ _ Balance Range Check
      ltac:(intros z Eq; discriminate Eq)) as (Room & Lane).
    destruct Queue as (Ok & Words & _).
    destruct (append_effect _ _ _ _ _ _ _ _ _ _ (proj1 Ok) Words Room Lane Store) as (_ & _ & _ & Keep).
    eapply Mem.unchanged_on_implies; [exact Keep|]. intros x z [-> Bounds] Perm.
    destruct (proj1 Ok) as (Cap & Na & Nb & Total). unfold away_from, slot_pos, lane_pos.
    destruct side; cbn [Buffer.lane_index]; lia.
  - destruct Get as (_ & (id & _ & Copy) & _ & _ & _ & Keep & _).
    destruct (task_stores_effect _ _ _ _ _ _ _ _ Copy) as (_ & Private & _).
    eapply Mem.unchanged_on_trans; eapply Mem.unchanged_on_implies; [exact Private| |exact Keep|];
      intros y z [-> Bounds] Perm; unfold away_from; lia.
  - eapply Mem.store_unchanged_on; [exact Store|]. destruct t; cbn [ConfigTask.lane_index size_chunk]; intros; lia.
Qed.
