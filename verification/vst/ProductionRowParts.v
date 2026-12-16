From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem binop_lemmas4.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionFormat ProductionFormatBranch
  ProductionFormatGuard ProductionFormatPrefix ProductionIovecBuild ProductionIovecPath ProductionIovecKey ProductionIovecStore
  ProductionRecordImage ProductionWriteSite TraceClight TraceFormatEntry TraceRecordProof TraceWriteAll.
From SemFlow Require ClightLocal ConfigLibc ProductionDiagnostics ProgramLink TraceRecordWrite TraceRowsCall WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition part_vec addr data := vector (payload addr Tsh data) 0.
Definition row_vecs text row id pre key post := [part_vec (Vptr text (Ptrofs.repr (144*row))) pre;
  part_vec id key; part_vec (Vptr text (Ptrofs.repr (144*row+96))) post].
Definition row_parts table row := (data_at_ Tsh t_iovec (part_cell table row 0) *
  (data_at_ Tsh t_iovec (part_cell table row 1) * data_at_ Tsh t_iovec (part_cell table row 2)))%logic.
Definition filled_parts table row text id pre key post :=
  descriptors (Vptr table (Ptrofs.repr (48*row))) (row_vecs text row id pre key post).
Definition finish_stmt := second_stmt (second_stmt (second_stmt vector_code)).
Definition prefix_code := first_stmt vector_code.
Definition suffix_code := first_stmt (second_stmt (second_stmt vector_code)).
Definition parts_frame (u v s table a : block) (_ : Z) := a <> u /\ a <> v /\ a <> s /\ a <> table.
Lemma part_repr addr data : isptr addr -> vector_repr (part_vec addr data) = pair_repr addr (Int64.repr (Zlength data)).
Proof.
  intro Ptr. unfold vector_repr, vector_address,part_vec. cbn [vector_payload vector_offset payload_address].
  rewrite isptr_offset_val_zero by exact Ptr. reflexivity.
Qed.
Lemma filled_eq table row text id pre key post : isptr id ->
  filled_parts table row text id pre key post =
  (data_at Tsh t_iovec (pair_repr (Vptr text (Ptrofs.repr (144*row))) (Int64.repr (Zlength pre))) (part_cell table row 0) *
   (data_at Tsh t_iovec (pair_repr id (Int64.repr (Zlength key))) (part_cell table row 1) *
    data_at Tsh t_iovec (pair_repr (Vptr text (Ptrofs.repr (144*row+96))) (Int64.repr (Zlength post))) (part_cell table row 2)))%logic.
Proof.
  intro Ptr. unfold filled_parts,row_vecs,part_cell. cbn [descriptors]. rewrite !part_repr by (exact Ptr || exact I).
  rewrite VST.msl.seplog.sepcon_emp. rewrite offset_offset_val. cbn [offset_val].
  rewrite !ptrofs_add_repr. replace (48*row+16*0) with (48*row) by lia. reflexivity.
Qed.

Lemma text_part_path p view k ve te b table row text jm R (front : bool) len :
  let ix := if front then 0 else 2 in let name := if front then ___compound else ___compound__2 in
  let t := if front then _n else _m in let start := if front then 144*row else 144*row+96 in
  let code := if front then prefix_code else suffix_code in
  ProgramLink.linked = Some p -> ve ! name = Some (b,t_iovec) -> te ! _parts = Some (Vptr table (Ptrofs.repr (48*row))) ->
  te ! _text = Some (Vptr text (Ptrofs.repr (144*row))) -> te ! t = Some (vint len) -> 0 <= len <= Int.max_signed ->
  b <> shared_block view -> table <> shared_block view -> b <> table -> 0 <= row < 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> fresh_pair b table row ix R (m_phi jm) ->
  exists after, view_path (globalenv p) view (State fn code k ve te (m_dry jm)) (State fn Sskip k ve te (m_dry after)) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (pair_frame b table) (m_dry jm) (m_dry after) /\
    built_pair b table row ix (Vptr text (Ptrofs.repr start)) (Int64.repr len) R (m_phi after).
Proof.
  intros ix name t start code Link Slot Parts Text Len Bound Private Other Apart Row Sync Own.
  pose proof format_symbols as Symbols. rewrite Link in Symbols. destruct Symbols as (_ & _ & Prefix & Suffix & _).
  set (rhs := field_expr _text __1595 (if front then _prefix else _suffix) (tarray tuchar (if front then 96 else 48))).
  replace code with (build_code name ix rhs (Ecast (Etempvar t tint) tulong)) by (destruct front;reflexivity).
  eapply build_text_pair; [exact Link|exact Slot|exact Parts|exact Private|exact Other|exact Apart|exact Row|
    unfold ix;destruct front;lia|exact Sync| |destruct front;reflexivity|exact Len|exact Bound|exact Own].
  unfold start,rhs. destruct front.
  - replace (144*row) with (144*row+0) by lia. eapply array_field; [exact Prefix|exact Text].
  - eapply array_field; [exact Suffix|exact Text].
Qed.

Theorem write_site_parts points p call run origin view ep fd out i k u v s te b r text table row id ofs pre key post jm R :
  let addr := Vptr id ofs in let ve := format_env u v s in let regs := key_regs te addr (Int64.repr (Zlength key)) in
  ProgramLink.linked = Some p -> execution p (linux points) call run -> fairly_scheduled p (linux points) call run ->
  b = shared_block view -> table <> b -> table <> id -> u <> b -> v <> b -> s <> b ->
  u <> table -> v <> table -> s <> table -> u <> id -> v <> id -> 0 <= r < trace_cap -> 0 <= row < 32 ->
  vector_regs te b r text row (Vptr table (Ptrofs.repr (48*row))) (Zlength pre) (Zlength post) ->
  Zlength pre < 96 -> Zlength post < 48 -> Mem.load Mptr (m_dry jm) b (row_offset r+8) = Some addr ->
  ConfigLibc.dry_cstring (m_dry jm) addr key -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (format_compounds u v s * (row_parts table row * R))%logic (m_phi jm) ->
  write_site call origin view ep fd out (State fn vector_code k ve te (m_dry jm)) (at_state run i) ->
  exists j after, (i < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (parts_frame u v s table) (m_dry jm) (m_dry after) /\
    (format_compounds u v s * (filled_parts table row text addr pre key post * R))%logic (m_phi after) /\
    write_site call origin view ep fd out (State fn finish_stmt k ve regs (m_dry after)) (at_state run j).
Proof.
  intros addr ve regs Link Exec Fair Shared Table Id U V S Ut Vt St Ui Vi Range Row [[[Rec [Text Parts]] N] M]
    Pre Post Read CString Sync Own Site.
  assert (T : table <> shared_block view) by congruence.
  pose proof (Zlength_nonneg pre) as Low. pose proof (Zlength_nonneg post) as Low'.
  set (F := (data_at_ Tsh t_iovec (ptr v) * data_at_ Tsh t_iovec (ptr s) * data_at_ Tsh t_iovec (part_cell table row 1) *
    data_at_ Tsh t_iovec (part_cell table row 2) * R)%logic).
  assert (Before : fresh_pair u table row 0 F (m_phi jm)).
  { unfold fresh_pair,F. eapply WritevMemory.use_derives; [|exact Own]. unfold format_compounds,row_parts. cancel. }
  destruct (text_part_path p view (Kseq (second_stmt vector_code) k) ve te u table row text jm F true (Zlength pre)
    Link eq_refl Parts Text N ltac:(rep_lia) ltac:(congruence) T Ut Row Sync Before) as (first & Init & A & Frame1 & Done1).
  set (rest := second_stmt (second_stmt vector_code)).
  assert (First : view_path (globalenv p) view (State fn vector_code k ve te (m_dry jm))
    (State fn key_stmt (Kseq rest k) ve te (m_dry first))).
  { view_seq Sync. eapply view_then; [exact Init|]. view_skip A. view_seq A. apply Smallstep.star_refl. }
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Site First) as (t & Time & Next).
  set (P := data_at Tsh t_iovec (pair_repr (Vptr text (Ptrofs.repr (144*row))) (Int64.repr (Zlength pre))) (part_cell table row 0)).
  set (G := (data_at_ Tsh t_iovec (ptr u) * data_at_ Tsh t_iovec (ptr s) * P * data_at_ Tsh t_iovec (part_cell table row 2) * R)%logic).
  assert (Middle : fresh_pair v table row 1 G (m_phi first)).
  { unfold fresh_pair,G,P. eapply WritevMemory.use_derives; [|exact Done1]. unfold built_pair,F. cancel. }
  assert (Read' : Mem.load Mptr (m_dry first) b (row_offset r+8) = Some addr).
  { eapply Mem.load_unchanged_on; [exact Frame1|intros;split;congruence|exact Read]. }
  pose proof (key_preserved _ _ id ofs key _ Frame1 ltac:(intro;split;congruence) CString) as String.
  destruct (write_site_key points p call run origin view ep fd out t (Kseq rest k) u v s te b r table row id ofs key first G Link Exec Fair
    ltac:(congruence) V Vt T Vi Range Row Rec Parts Read' String A Middle Next) as (l & second & Later & B & Frame2 & Done2 & At).
  set (K := data_at Tsh t_iovec (pair_repr addr (Int64.repr (Zlength key))) (part_cell table row 1)).
  set (H := (data_at_ Tsh t_iovec (ptr u) * data_at_ Tsh t_iovec (ptr v) * P * K * R)%logic).
  assert (Last : fresh_pair s table row 2 H (m_phi second)).
  { unfold fresh_pair,H,K. eapply WritevMemory.use_derives; [|exact Done2]. unfold built_pair,G. cancel. }
  assert (Parts' : regs ! _parts = Some (Vptr table (Ptrofs.repr (48*row)))).
  { unfold regs,key_regs,strlen_regs. do 3 rewrite PTree.gso by discriminate. exact Parts. }
  assert (Text' : regs ! _text = Some (Vptr text (Ptrofs.repr (144*row)))).
  { unfold regs,key_regs,strlen_regs. do 3 rewrite PTree.gso by discriminate. exact Text. }
  assert (M' : regs ! _m = Some (vint (Zlength post))).
  { unfold regs,key_regs,strlen_regs. do 3 rewrite PTree.gso by discriminate. exact M. }
  destruct (text_part_path p view (Kseq finish_stmt k) ve regs s table row text second H false (Zlength post)
    Link eq_refl Parts' Text' M' ltac:(rep_lia) ltac:(congruence) T St Row B Last) as (after & End & C & Frame3 & Done3).
  assert (Final : view_path (globalenv p) view (State fn Sskip (Kseq rest k) ve regs (m_dry second))
    (State fn finish_stmt k ve regs (m_dry after))).
  { view_skip B. view_seq B. eapply view_then; [exact End|]. view_skip C. apply Smallstep.star_refl. }
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ At Final) as (j & J & Done).
  exists j,after. split; [lia|]. refine (conj C (conj _ (conj _ Done))).
  - eapply Mem.unchanged_on_trans with (m2 := m_dry first); [|eapply Mem.unchanged_on_trans with (m2 := m_dry second)];
      eapply Mem.unchanged_on_implies; [exact Frame1| |exact Frame2| |exact Frame3|];unfold parts_frame,pair_frame;tauto.
  - rewrite filled_eq by exact I. eapply WritevMemory.use_derives; [|exact Done3]. unfold built_pair,H,K,P,format_compounds. cancel.
Qed.
