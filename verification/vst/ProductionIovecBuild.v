From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionFormatGuard ProductionFormatStore ProductionIovecStore
  ProductionIovecPath TraceClight TraceWriteAll.
From SemFlow Require ClightLocal ProcessPrivateStore ProgramLink TraceRowsCall WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition part_cell table row ix := Vptr table (Ptrofs.repr (48*row + 16*ix)).
Definition fresh_pair b table row ix R := (data_at_ Tsh t_iovec (ptr b) *
  (data_at_ Tsh t_iovec (part_cell table row ix) * R))%logic.
Definition built_pair b table row ix addr len R := (data_at_ Tsh t_iovec (ptr b) *
  (data_at Tsh t_iovec (pair_repr addr len) (part_cell table row ix) * R))%logic.
Definition pair_frame (b table : block) (a : block) (_ : Z) := a <> b /\ a <> table.
Definition build_code name ix base len := Ssequence (Ssequence (compound_assign name true base)
  (compound_assign name false len)) (copy_stmt name ix).
Definition end_code name ix rhs k := Kseq (compound_assign name false rhs) (Kseq (copy_stmt name ix) k).
Definition partial_pair b table row ix addr R := (data_at Tsh t_iovec (addr,Vundef) (ptr b) *
  (data_at_ Tsh t_iovec (part_cell table row ix) * R))%logic.

Lemma begin_pair p view k ve te name b table row ix addr rhs jm R : ProgramLink.linked = Some p ->
  ve ! name = Some (b,t_iovec) -> b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  isptr addr -> @Clight.eval_expr (globalenv p) ve te (m_dry jm) rhs addr ->
  Cop.sem_cast addr (typeof rhs) (tptr tvoid) (m_dry jm) = Some addr -> fresh_pair b table row ix R (m_phi jm) ->
  exists mid, view_path (globalenv p) view (State fn (compound_assign name true rhs) k ve te (m_dry jm))
    (State fn Sskip k ve te (m_dry mid)) /\ import_shared (Some view) (m_dry mid) = Some (m_dry mid) /\
    Mem.store Mptr (m_dry jm) b 0 addr = Some (m_dry mid) /\ partial_pair b table row ix addr R (m_phi mid).
Proof.
  intros Link Local Private Sync Ptr Expr Cast Own.
  destruct (iovec_base jm b 0 addr (default_val t_iovec) (data_at_ Tsh t_iovec (part_cell table row ix)*R)%logic
    Ptr ltac:(rep_lia) Own) as (mid & Store & Frame).
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Store) as Import.
  exists mid. split; [eapply compound_step; [exact Link|exact Local|exact Sync|exact Import|exact Expr|exact Cast|exact Store]|].
  exact (conj Import (conj Store Frame)).
Qed.
Lemma end_pair p view k ve te name b table row ix addr len rhs m mid R : ProgramLink.linked = Some p ->
  ve ! name = Some (b,t_iovec) -> te ! _parts = Some (Vptr table (Ptrofs.repr (48*row))) ->
  b <> shared_block view -> table <> shared_block view -> b <> table -> 0 <= row < 32 -> 0 <= ix < 3 ->
  import_shared (Some view) (m_dry mid) = Some (m_dry mid) -> isptr addr ->
  Mem.store Mptr m b 0 addr = Some (m_dry mid) -> @Clight.eval_expr (globalenv p) ve te (m_dry mid) rhs (Vlong len) ->
  typeof rhs = tulong -> partial_pair b table row ix addr R (m_phi mid) ->
  exists after, view_path (globalenv p) view (State fn Sskip (end_code name ix rhs k) ve te (m_dry mid))
    (State fn Sskip k ve te (m_dry after)) /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (pair_frame b table) m (m_dry after) /\ built_pair b table row ix addr len R (m_phi after).
Proof.
  intros Link Local Parts Private Other Apart Row Index Sync Ptr Base Expr Ty Own.
  set (dest := part_cell table row ix) in *.
  destruct (iovec_len mid b 0 addr Vundef len (data_at_ Tsh t_iovec dest * R)%logic ltac:(lia) ltac:(rep_lia) Own)
    as (full & Size & Frame).
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Size) as Import.
  destruct (descriptor_bytes _ _ _ _ _ _ _ Base Size) as [Read Write].
  assert (Ready : (data_at_ Tsh t_iovec dest * (data_at_ Tsh t_iovec (ptr b) * R))%logic (m_phi full)).
  { eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  destruct (iovec_copy_store full table (48*row+16*ix) addr len _ Ptr ltac:(lia) ltac:(rep_lia) Ready)
    as (after & Copy & Done).
  pose proof (private_bytes_sync _ _ _ _ _ _ Import Other Copy) as Final.
  exists after. split.
  - unfold end_code. view_skip Sync. eapply view_then.
    + eapply compound_step; [exact Link|exact Local|exact Sync|exact Import|exact Expr|rewrite Ty;reflexivity|exact Size].
    + view_skip Import. eapply copy_step; [exact Link|exact Local|exact Parts|exact Import|exact Final|exact Apart|exact Row|exact Index|exact Read|exact Copy].
  - split; [exact Final|]. split.
    + eapply Mem.unchanged_on_trans; eapply Mem.storebytes_unchanged_on; [exact Write| |exact Copy|]; unfold pair_frame;intuition.
    + unfold built_pair. unfold dest,part_cell in *. eapply WritevMemory.use_derives; [|exact Done]. cancel.
Qed.

Theorem build_text_pair p view k ve te name b table row ix text ofs rhs t size jm R :
  ProgramLink.linked = Some p -> ve ! name = Some (b,t_iovec) -> te ! _parts = Some (Vptr table (Ptrofs.repr (48*row))) ->
  b <> shared_block view -> table <> shared_block view -> b <> table -> 0 <= row < 32 -> 0 <= ix < 3 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  @Clight.eval_expr (globalenv p) ve te (m_dry jm) rhs (Vptr text ofs) ->
  Cop.sem_cast (Vptr text ofs) (typeof rhs) (tptr tvoid) (m_dry jm) = Some (Vptr text ofs) ->
  te ! t = Some (Vint (Int.repr size)) -> 0 <= size <= Int.max_signed -> fresh_pair b table row ix R (m_phi jm) ->
  exists after, view_path (globalenv p) view
    (State fn (build_code name ix rhs (Ecast (Etempvar t tint) tulong)) k ve te (m_dry jm))
    (State fn Sskip k ve te (m_dry after)) /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (pair_frame b table) (m_dry jm) (m_dry after) /\
    built_pair b table row ix (Vptr text ofs) (Int64.repr size) R (m_phi after).
Proof.
  intros Link Local Parts Private Other Apart Row Index Sync Expr Cast Len Bound Own.
  set (size_expr := Ecast (Etempvar t tint) tulong).
  destruct (begin_pair p view (end_code name ix size_expr k) ve te name b table row ix (Vptr text ofs) rhs jm R
    Link Local Private Sync I Expr Cast Own) as (mid & First & Import & Base & Partial).
  destruct (end_pair p view k ve te name b table row ix (Vptr text ofs) (Int64.repr size) size_expr _ mid R
    Link Local Parts Private Other Apart Row Index Import I Base (length_cast _ _ _ _ _ _ Len Bound) eq_refl Partial)
    as (after & Last & Final).
  exists after. split; [|exact Final]. view_seq Sync. view_seq Sync. eapply view_then; [exact First|exact Last].
Qed.
