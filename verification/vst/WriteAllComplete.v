From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceWriteAll WriteAllEntry WriteAllAdvance WriteAllIO WritevMemory.
From SemFlow Require IpcMutexComposition ProcessLinuxFile ProgramLink.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Theorem scheduled_write_all_full_transfer_returns program w now sleeps out p caller jm view table pre rem original e F :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let pos := cursor table pre in
  let count := Int.repr (Zlength rem) in
  let bytes := flatten rem in
  let result := Returnstate (Vint Int.zero) caller (m_dry jm) in
  let final_out := output_file pid fd (file_contents out ++ bytes) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_write_all caller fd pos count (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  0 < Zlength bytes <= Int64.max_signed ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  exists request reply,
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileWritev (Transferred (List.length bytes))) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running result)) now sleeps) final_out).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Mapped Current Table CountRange Good ByteRange Own.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (pos := cursor table pre) in *.
  set (count := Int.repr (Zlength rem)) in *.
  set (bytes := flatten rem) in *.
  set (regs := write_all_regs fd pos count).
  set (test := at_write_all_test caller regs (m_dry jm)).
  set (req := at_write_all_writev caller regs fd pos count (m_dry jm)).
  set (ret := Returnstate (word64 (Zlength bytes)) (writev_cont caller regs) (m_dry jm)).
  set (final_out := output_file pid fd (file_contents out ++ bytes)).
  pose proof (linked_write_all_enters_loop (globalenv program) caller fd pos count (m_dry jm)) as Entry.
  fold regs test in Entry.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Entry Current) as ViewEntry.
  pose proof (IpcMutexComposition.schedule_in_view program pid w p _ _ view now sleeps out
    Linked Idle Found At Mapped ViewEntry) as Start.
  set (w_test := update_life w pid p (Running test)) in *.
  set (p_test := process (parent_pid p) (errno_cell p) (Running test)).
  assert (Fd : regs ! _fd = Some (Vint fd)).
  { unfold regs, write_all_regs. do 2 (rewrite PTree.gso by discriminate). apply PTree.gss. }
  assert (Parts : regs ! _parts = Some pos).
  { unfold regs, write_all_regs. rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Count : regs ! _count = Some (Vint count)) by (unfold regs, write_all_regs; apply PTree.gss).
  destruct (scheduled_write_all_loop_requests_writev program w_test now sleeps out p_test caller regs jm view table pre rem
    original e F Linked Idle (PTree.gss _ _ _) eq_refl Fd Parts Count Mapped Current Table CountRange Good Own)
    as (Request & b & ofs & AtCursor & Decode).
  fold pos count fd req in Request. fold pos in AtCursor. fold count in Decode.
  unfold w_test, p_test, update_life, replace_processes in Request. cbn in Request. rewrite PTree.set2 in Request.
  set (w_req := update_life w pid p (Running req)) in *.
  set (p_req := process (parent_pid p) (errno_cell p) (Running req)).
  assert (Call : regular_file_writev p_req fd (file_contents out) req
    (Transferred (List.length bytes)) ret (file_contents out ++ bytes)).
  { unfold ret, req, at_write_all_writev. rewrite AtCursor.
    rewrite Zlength_correct.
    replace (file_contents out ++ bytes) with (file_contents out ++ firstn (List.length bytes) bytes)
      by now rewrite firstn_all.
    eapply RegularFileWritev with (vectors := map vector_bytes rem).
    - unfold count. rewrite Int.signed_repr by rep_lia. exact CountRange.
    - exact Decode.
    - assert (SignedBytes : Z.of_nat (List.length bytes) <= Int64.max_signed).
      { rewrite <- Zlength_correct. exact (proj2 ByteRange). }
      exact (TransferBytes p_req (m_dry jm) (map vector_bytes rem) (file_contents out)
        (List.length bytes) (Nat.le_refl _) SignedBytes). }
  assert (Step : ProcessLinuxFile.linux_file_step (file_host (timed_host w_req now sleeps) out)
    (FileWritev (Transferred (List.length bytes)))
    (file_host (timed_host (update_life w pid p (Running ret)) now sleeps) final_out)).
  { replace (update_life w pid p (Running ret)) with
      (update_life (host (processes w_req) (Some view) (semaphore_set w_req) (adjustments w_req)) pid p_req (Running ret)).
    - unfold final_out. eapply ScheduledWritev with (original := req) (synchronized := m_dry jm) (pr := p_req).
      + exact Idle.
      + apply PTree.gss.
      + reflexivity.
      + change (import_shared (mapping w) (m_dry jm) = Some (m_dry jm)). now rewrite Mapped.
      + exact Call.
      + change (export_shared (mapping w) (m_dry jm) = Some (Some view)).
        rewrite Mapped. exact (shared_snapshot_round_trip _ _ _ Current).
    - unfold w_req, p_req, update_life, replace_processes. cbn. rewrite PTree.set2, <- Mapped.
      destruct w. reflexivity. }
  assert (Descriptors : app_pred (descriptors pos rem * (descriptors table pre *
    (payloads original * (errno_word (errno_cell p) e * F))))%logic (m_phi jm)).
  { unfold vectors_frame in Own. fold pos in Own.
    rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (descriptors pos rem)),
      VST.msl.seplog.sepcon_assoc. exact Own. }
  pose proof (linked_write_all_full_reply_returns_success program caller regs jm pos rem _ Linked Caller
    (cursor_positive table pre Table) (proj2 Good) (proj2 CountRange) ByteRange Parts Count Descriptors) as Finish.
  fold bytes ret in Finish.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Finish Current) as ViewFinish.
  set (w_ret := update_life w pid p (Running ret)).
  set (p_ret := process (parent_pid p) (errno_cell p) (Running ret)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w_ret p_ret _ _ view now sleeps final_out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped ViewFinish) as Tail.
  unfold w_ret, p_ret, update_life, replace_processes in Tail. cbn in Tail. rewrite PTree.set2 in Tail.
  exists (file_host (timed_host w_req now sleeps) out), (file_host (timed_host (update_life w pid p (Running ret)) now sleeps) final_out).
  split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Start | exact Request].
  - exact (conj Step Tail).
Qed.

(* This direction consumes the scheduler's actual reply, so it also
   applies to the last call after any number of short writes or retries. *)
Theorem scheduled_write_all_full_reply_returns program w now sleeps out p caller regs jm view table pre rem original e F reply :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let pos := cursor table pre in
  let count := Int.repr (Zlength rem) in
  let bytes := flatten rem in
  let final_out := output_file pid fd (file_contents out ++ bytes) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_write_all_writev caller regs fd pos count (m_dry jm)) ->
  regs ! _parts = Some pos -> regs ! _count = Some (Vint count) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileWritev (Transferred (List.length bytes))) reply ->
  ProcessLinuxFile.linux_file_c_steps pid reply
    (file_host (timed_host (update_life w pid p (Running (Returnstate (Vint Int.zero) caller (m_dry jm)))) now sleeps) final_out).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Parts Count Mapped Current Table Bounds Cursor Own Transfer.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (pos := cursor table pre) in *.
  set (bytes := flatten rem) in *.
  set (final_out := output_file pid fd (file_contents out ++ bytes)) in *.
  destruct (scheduled_write_all_transferred_reply w now sleeps out p caller regs jm view table pre rem original e F
    (List.length bytes) reply Found At Mapped Current Table Bounds Cursor Own Transfer) as (Reply & _ & Signed).
  fold pid fd bytes in Reply. rewrite firstn_all, <- Zlength_correct in Reply. subst reply.
  assert (ByteRange : 0 < Zlength bytes <= Int64.max_signed).
  { split; [|now rewrite Zlength_correct].
    destruct rem as [|h rem]; [rewrite Zlength_nil in Bounds; lia |].
    inversion Cursor as [_ Vectors]. inversion Vectors as [|? ? Vector _]; subst.
    pose proof (vector_size_positive _ Vector) as Extent.
    unfold bytes. rewrite flatten_cons, Zlength_app. pose proof (Zlength_nonneg (flatten rem)).
    change (0 < vector_size h + Zlength (flatten rem)). lia. }
  assert (Descriptors : app_pred (descriptors pos rem * (descriptors table pre *
    (payloads original * (errno_word (errno_cell p) e * F))))%logic (m_phi jm)).
  { unfold vectors_frame in Own. fold pos in Own.
    rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (descriptors pos rem)),
      VST.msl.seplog.sepcon_assoc. exact Own. }
  pose proof (linked_write_all_full_reply_returns_success program caller regs jm pos rem _ Linked Caller
    (cursor_positive table pre Table) (proj2 Cursor) (proj2 Bounds) ByteRange Parts Count Descriptors) as Finish.
  fold bytes in Finish.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Finish Current) as FinishView.
  set (ret := Returnstate (word64 (Zlength bytes)) (writev_cont caller regs) (m_dry jm)).
  set (w_ret := update_life w pid p (Running ret)).
  set (p_ret := process (parent_pid p) (errno_cell p) (Running ret)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w_ret p_ret _ _ view now sleeps final_out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped FinishView) as Tail.
  unfold w_ret, p_ret, update_life, replace_processes in Tail. cbn in Tail. rewrite PTree.set2 in Tail.
  exact Tail.
Qed.
