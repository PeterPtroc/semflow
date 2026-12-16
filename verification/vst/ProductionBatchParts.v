From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ProductionFormatPair ProductionIovecBuild ProductionRowCall ProductionRowParts TraceClight TraceWriteAll TraceWriteHeaderEntry.
From SemFlow Require WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition part_space table row := memory_block Tsh (1536-48*row) (Vptr table (Ptrofs.repr (48*row))).
Definition batch_cells text table row vs F :=
  (descriptors (ptr table) vs * (part_space table row * (text_buffer text * F)))%logic.
Lemma part_space_start text table : trace_rows_at text table = (text_buffer text * part_space table 0)%logic.
Proof.
  unfold trace_rows_at. rewrite <- !memory_block_data_at_ by (unfold field_compatible, size_compatible, align_compatible;
    repeat split; try reflexivity; try exact I; try (apply la_env_cs_sound; reflexivity); vm_compute; congruence).
  reflexivity.
Qed.
Lemma part_space_cell table n : 0 <= n < 96 ->
  data_at_ Tsh t_iovec (Vptr table (Ptrofs.repr (16*n))) = memory_block Tsh 16 (Vptr table (Ptrofs.repr (16*n))).
Proof.
  intro Range. rewrite <- memory_block_data_at_; [reflexivity|].
  unfold field_compatible,size_compatible,align_compatible. rewrite Ptrofs.unsigned_repr by rep_lia.
  repeat split;try reflexivity;try exact I;try (apply la_env_cs_sound;reflexivity).
  all: try (change (16*n + 16 < Ptrofs.modulus);rep_lia).
  apply la_env_cs_sound; [reflexivity|]. change ((16*n mod 8 =? 0) = true). apply Z.eqb_eq. apply Z.mod_divide; [lia|exists (2*n);lia].
Qed.
Lemma part_space_next table row : 0 <= row < 32 ->
  part_space table row = (row_parts table row * part_space table (row+1))%logic.
Proof.
  intro Row. unfold part_space,row_parts,part_cell.
  replace (48*row + 16*0) with (16*(3*row)) by lia.
  replace (48*row + 16*1) with (16*(3*row+1)) by lia.
  replace (48*row + 16*2) with (16*(3*row+2)) by lia.
  rewrite !part_space_cell by lia. rewrite !VST.msl.seplog.sepcon_assoc.
  replace (1536-48*row) with (16+(16+(16+(1536-48*(row+1))))) by lia.
  do 3 rewrite memory_block_split by rep_lia.
  replace (16*(3*row)) with (48*row) by lia. replace (16*(3*row+1)) with (48*row+16) by lia.
  replace (16*(3*row+2)) with (48*row+16+16) by lia. replace (48*row+16+16+16) with (48*(row+1)) by lia. reflexivity.
Qed.
Lemma descriptors_space vs table ofs : 0 <= ofs -> ofs+16*Zlength vs <= 1536 ->
  VST.msl.seplog.derives (descriptors (Vptr table (Ptrofs.repr ofs)) vs)
    (memory_block Tsh (16*Zlength vs) (Vptr table (Ptrofs.repr ofs))).
Proof.
  revert ofs. induction vs as [|h vs IH];intros ofs Low High.
  - rewrite Zlength_nil, Z.mul_0_r,memory_block_zero_Vptr. apply VST.msl.seplog.derives_refl.
  - rewrite Zlength_cons in High |- *. replace (16*(Z.succ (Zlength vs))) with (16+16*Zlength vs) by lia.
    pose proof (Zlength_nonneg vs) as Len. rewrite memory_block_split by rep_lia.
    cbn [descriptors offset_val]. rewrite ptrofs_add_repr. apply VST.msl.seplog.sepcon_derives.
    + exact (data_at_memory_block Tsh t_iovec (vector_repr h) (Vptr table (Ptrofs.repr ofs))).
    + apply IH; lia.
Qed.
Lemma batch_reuse table row vs : 0 <= row <= 32 -> Zlength vs = 3*row ->
  VST.msl.seplog.derives (descriptors (ptr table) vs * part_space table row)%logic (part_space table 0).
Proof.
  intros Row Size. unfold part_space. change Ptrofs.zero with (Ptrofs.repr 0).
  replace (1536-48*0) with (16*Zlength vs+(1536-48*row)) by lia.
  rewrite (memory_block_split Tsh table (48*0)) by rep_lia.
  replace (48*0+16*Zlength vs) with (48*row) by lia. apply VST.msl.seplog.sepcon_derives;
    [apply descriptors_space;lia|apply VST.msl.seplog.derives_refl].
Qed.
Definition batch_side table row vs F := (descriptors (ptr table) vs * (part_space table (row+1) * F))%logic.
Lemma batch_take text table row vs F w : 0 <= row < 32 -> batch_cells text table row vs F (m_phi w) ->
  row_frame table row text (batch_side table row vs F) (m_phi w).
Proof.
  intros Row Own. eapply WritevMemory.use_derives; [|exact Own]. unfold batch_cells,row_frame,batch_side.
  rewrite part_space_next by exact Row. cancel.
Qed.
Lemma batch_put text table row vs F w addr pre key post : Zlength vs = 3*row ->
  (filled_parts table row text addr pre key post * (text_buffer text * batch_side table row vs F))%logic (m_phi w) ->
  batch_cells text table (row+1) (vs ++ row_vecs text row addr pre key post) F (m_phi w).
Proof.
  intros Size Own. eapply WritevMemory.use_derives; [|exact Own]. unfold batch_cells,batch_side,filled_parts.
  rewrite descriptors_append by exact I. unfold cursor. rewrite Size. cbn [offset_val].
  rewrite Ptrofs.add_zero_l. replace (16*(3*row)) with (48*row) by lia. cancel.
Qed.
Lemma batch_close text table row vs F w : 0 <= row <= 32 -> Zlength vs = 3*row -> batch_cells text table row vs F (m_phi w) ->
  (trace_rows_at text table * F)%logic (m_phi w).
Proof.
  intros Row Size Own. rewrite part_space_start. eapply WritevMemory.use_derives; [|exact Own]. unfold batch_cells.
  rewrite <- VST.msl.seplog.sepcon_assoc. sep_apply (batch_reuse table row vs Row Size). cancel.
Qed.
