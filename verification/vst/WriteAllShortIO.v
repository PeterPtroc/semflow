From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceWriteAll WriteAllEntry WriteAllAdvance
  WriteAllIO WriteAllShort WritevMemory.
From SemFlow Require IpcMutexComposition ProcessLinuxFile ProgramLink.

Local Transparent mpred Nveric Sveric.

Theorem scheduled_write_all_short_transfer_retries_suffix program w now sleeps out p caller regs jm view b ofs pre rem original e F n reply :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let table := Vptr b ofs in
  let pos := cursor table pre in
  let count := Int.repr (Zlength rem) in
  let bytes := flatten rem in
  let output := output_file pid fd (file_contents out ++ firstn n bytes) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_write_all_writev caller regs fd pos count (m_dry jm)) ->
  regs ! _fd = Some (Vint fd) -> regs ! _parts = Some pos -> regs ! _count = Some (Vint count) ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  (0 < n < List.length bytes)%nat ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev (Transferred n)) reply ->
  exists final pre' rem' regs',
    let next_pos := cursor table pre' in
    let next_count := Int.repr (Zlength rem') in
    let next := at_write_all_writev caller regs' fd next_pos next_count (m_dry final) in
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running next)) now sleeps) output) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    1 <= Zlength rem' <= Zlength rem /\ cursor_ok original pre' rem' /\
    flatten rem' = skipn n bytes /\
    regs' ! _fd = Some (Vint fd) /\ regs' ! _parts = Some next_pos /\ regs' ! _count = Some (Vint next_count) /\
    vectors_frame table pre' rem' original (errno_cell p) e F (m_phi final) /\
    exists next_ofs, next_pos = Vptr b next_ofs /\
      read_write_vectors (m_dry final) b (Ptrofs.unsigned next_ofs) (Z.to_nat (Int.signed next_count)) = Some (map vector_bytes rem').
Proof.
  cbn zeta. intros Linked Idle Found At Fd Parts Count Mapped Private Current Bounds Cursor Own Short Transfer.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (table := Vptr b ofs) in *.
  set (pos := cursor table pre) in *.
  set (count := Int.repr (Zlength rem)) in *.
  set (bytes := flatten rem) in *.
  set (output := output_file pid fd (file_contents out ++ firstn n bytes)) in *.
  destruct (scheduled_write_all_transferred_reply w now sleeps out p caller regs jm view table pre rem original e F n reply
    Found At Mapped Current I Bounds Cursor Own Transfer) as (Reply & _ & Signed).
  fold pid fd bytes output in Reply. subst reply.
  set (ret := Returnstate (word64 (Z.of_nat n)) (writev_cont caller regs) (m_dry jm)) in *.
  assert (Positive : 0 < Z.of_nat n <= Int64.max_signed) by lia.
  assert (Strict : 0 <= Z.of_nat n < Zlength bytes) by (rewrite Zlength_correct; lia).
  assert (Unsigned : Z.of_nat n <= Int64.max_unsigned) by rep_lia.
  pose proof (linked_write_all_positive_reaches_scan (globalenv program) caller regs _ (m_dry jm) Positive) as Start.
  fold ret in Start.
  set (scan_regs := after_positive_write_regs regs (Z.of_nat n)) in *.
  assert (ScanParts : scan_regs ! _parts = Some pos).
  { unfold scan_regs, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Parts. }
  assert (ScanCount : scan_regs ! _count = Some (count_val rem)).
  { unfold scan_regs, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Count. }
  assert (ScanUsed : scan_regs ! _used = Some (word64 (Z.of_nat n))) by (unfold scan_regs, after_positive_write_regs; apply PTree.gss).
  destruct (linked_write_all_short_scan_retests program caller jm rem view b ofs original _ Linked Private Current
    (proj2 Cursor) (proj2 Bounds) pre scan_regs _ (proj1 Cursor) Strict Unsigned ScanParts ScanCount ScanUsed Own)
    as (final & pre' & rem' & regs' & Scan & Synced & Ghost & _ & RemainBounds & Retained & Suffix & Fd' & Parts' & Count' & Owned).
  assert (FdNext : regs' ! _fd = Some (Vint fd)).
  { rewrite Fd'. unfold scan_regs, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Fd. }
  set (test := at_write_all_test caller regs' (m_dry final)) in *.
  assert (Path : Smallstep.star ProcessSequential.ordinary_view_step (globalenv program) (ret, Some view) E0 (test, Some view)).
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0);
      [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Start Current) | exact Scan | reflexivity]. }
  set (w_ret := update_life w pid p (Running ret)) in *.
  set (p_ret := process (parent_pid p) (errno_cell p) (Running ret)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w_ret p_ret _ _ view now sleeps output
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped Path) as Advance.
  unfold w_ret, p_ret, update_life, replace_processes in Advance. cbn in Advance. rewrite PTree.set2 in Advance.
  set (w_test := update_life w pid p (Running test)) in *.
  set (p_test := process (parent_pid p) (errno_cell p) (Running test)).
  assert (NextBounds : 1 <= Zlength rem' <= 1024) by lia.
  destruct (scheduled_write_all_loop_requests_writev program w_test now sleeps output p_test caller regs' final view table pre' rem'
    original e F Linked Idle (PTree.gss _ _ _) eq_refl FdNext Parts' Count' Mapped Synced I NextBounds Retained Owned)
    as (Request & b' & ofs' & Addr & Decode).
  unfold w_test, p_test, update_life, replace_processes in Request. cbn in Request. rewrite PTree.set2 in Request.
  cbn zeta. exists final, pre', rem', regs'. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Advance | exact Request].
  - split; [exact Synced |]. split; [exact Ghost |]. split; [exact RemainBounds |]. split; [exact Retained |].
    rewrite Nat2Z.id in Suffix. split; [exact Suffix |].
    refine (conj FdNext (conj Parts' (conj Count' (conj Owned _)))).
    change (Vptr b (Ptrofs.add ofs (Ptrofs.repr (16 * Zlength pre'))) = Vptr b' ofs') in Addr.
    injection Addr as <- <-. eexists. exact (conj eq_refl Decode).
Qed.
