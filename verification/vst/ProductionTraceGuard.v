From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionLockedView ProductionParent ProductionTraceAcquire
  ProductionTracePool ProductionTraceRelease TraceClight TraceRecordProof.
From SemFlow Require ProgramLink TraceCall TraceRecordWrite.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma linked_dash : match ProgramLink.linked with Some program =>
  exists dash, Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash
  | None => False end.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma published_block_valid run event pid b i final :
  trace_publication run event pid b i final -> Mem.valid_block (m_dry final) b.
Proof.
  intros (_ & _ & _ & _ & view & _ & _ & Current & Observe).
  eapply Mem.valid_access_valid_block with (chunk := Mint32) (ofs := 788).
  eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact (proj1 (Observe _ _ Current))|constructor].
Qed.

(* Conditions on the mapping at the acquired read. The guard has not
   written yet, so the very same backing can be used at its entry. *)
Definition trace_pool_ready run read t stop pid b base i :=
  protected_view run pid t stop /\
  visible_mapping (at_state run t) (Some pid) = visible_mapping (at_state run read) (Some pid) /\
  0 <= i < trace_cap /\
  forall bytes synced, visible_mapping (at_state run read) (Some pid) = Some (shared_view b bytes) ->
    import_shared (Some (shared_view b bytes)) base = Some synced ->
    824 + 32*i <= Zlength bytes /\ Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable /\
    exists na nb, 0 <= na <= 32 /\ 0 <= nb <= 32 /\
      Mem.load Mint32 synced b 4 = Some (vint na) /\ Mem.load Mint32 synced b 8 = Some (vint nb).

(* The current control already contains the loaded index. Rechecking it in
   the current mapping avoids identifying the backing of an arbitrary earlier
   observation with that of the guard. *)
Definition current_trace_pool run t stop pid b base i :=
  protected_view run pid t stop /\ 0 <= i < trace_cap /\
  exists bytes synced na nb, visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) base = Some synced /\
    824 + 32*i <= Zlength bytes /\ Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable /\
    Mem.load Mint32 synced b 788 = Some (vint i) /\ 0 <= na <= 32 /\ 0 <= nb <= 32 /\
    Mem.load Mint32 synced b 4 = Some (vint na) /\ Mem.load Mint32 synced b 8 = Some (vint nb).

Theorem current_acquired_trace_pool run t stop pid b jm i P :
  current_trace_pool run t stop pid b (m_dry jm) i ->
  private_to b P -> (P * TT)%logic (m_phi jm) ->
  protected_view run pid t stop /\ 0 <= i < trace_cap /\
  exists bytes ready na nb, 0 <= na <= 32 /\ 0 <= nb <= 32 /\
    792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) /\
    visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) (m_dry jm) = Some (m_dry ready) /\
    (trace_count (ptr b) i * (uncommitted (ptr b) i * TraceRecordWrite.occupancy_inputs b na nb (P * TT)))%logic (m_phi ready).
Proof.
  intros (Stable & Space & bytes & synced & na & nb & Map & Import & Fit & Full & Count & Na & Nb & A & B) Private Own.
  destruct (refresh_trace_pool b bytes jm synced P i na nb Import Full (Private bytes) Own Space Fit Count A B)
    as (ready & Dry & _ & Fields).
  refine (conj Stable (conj Space _)). exists bytes, ready, na, nb. refine (conj Na (conj Nb (conj _ _))).
  - change (sizeof t_record) with 32. rewrite Zlength_correct in Fit. lia.
  - rewrite Dry. exact (conj Map (conj Import Fields)).
Qed.

Theorem acquired_trace_pool run read t stop pid b jm i P :
  count_read run read pid b (m_dry jm) i -> trace_pool_ready run read t stop pid b (m_dry jm) i ->
  private_to b P -> (P * TT)%logic (m_phi jm) ->
  protected_view run pid t stop /\ 0 <= i < trace_cap /\
  exists bytes ready na nb, 0 <= na <= 32 /\ 0 <= nb <= 32 /\
    792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) /\
    visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) (m_dry jm) = Some (m_dry ready) /\
    (trace_count (ptr b) i * (uncommitted (ptr b) i * TraceRecordWrite.occupancy_inputs b na nb (P * TT)))%logic (m_phi ready).
Proof.
  intros (_ & _ & bytes & synced & Map & Import & Count & _) (Stable & Same & Space & Good).
  destruct (Good bytes synced Map Import) as (Fit & Full & na & nb & Na & Nb & A & B).
  apply current_acquired_trace_pool. refine (conj Stable (conj Space _)).
  exists bytes, synced, na, nb. rewrite Same.
  exact (conj Map (conj Import (conj Fit (conj Full (conj Count (conj Na (conj Nb (conj A B)))))))).
Qed.
