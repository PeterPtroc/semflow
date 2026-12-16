From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceWriteAll WriteAllEntry WritevMemory.
From SemFlow Require IpcMutexComposition ProcessLinuxFile ProcessPrivateStore ProgramLink WaitOracle.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Theorem scheduled_write_all_loop_requests_writev program w now sleeps out p caller regs jm view table pre rem original e F :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let address := cursor table pre in
  let count := Int.repr (Zlength rem) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_write_all_test caller regs (m_dry jm)) ->
  regs ! _fd = Some (Vint fd) -> regs ! _parts = Some address -> regs ! _count = Some (Vint count) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  let request := at_write_all_writev caller regs fd address count (m_dry jm) in
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running request)) now sleeps) out) /\
  exists b ofs, address = Vptr b ofs /\
    read_write_vectors (m_dry jm) b (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some (map vector_bytes rem).
Proof.
  cbn zeta. intros Linked Idle Found At Fd Parts Count Mapped Current Table Bounds Cursor Own.
  pose proof (decode_at_writev_call jm table pre rem original _ e F Table Bounds Cursor Own) as Decode.
  assert (Signed : 1 <= Int.signed (Int.repr (Zlength rem)) <= 1024) by (rewrite Int.signed_repr by rep_lia; exact Bounds).
  pose proof (linked_write_all_loop_calls_writev program caller regs (file_descriptor out) (cursor table pre)
    (Int.repr (Zlength rem)) (m_dry jm) Linked Signed (cursor_positive table pre Table) Fd Parts Count) as Before.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Before Current) as ViewPath.
  split; [eapply IpcMutexComposition.schedule_in_view; eassumption | exact Decode].
Qed.

Local Lemma scheduled_writev_inv w now sleeps out p original m result after :
  PTree.get (file_owner out) (processes w) = Some p -> life p = Running original ->
  import_shared (mapping w) (state_mem original) = Some m ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev result) after ->
  exists returned bytes region,
    regular_file_writev p (file_descriptor out) (file_contents out) (with_mem original m) result returned bytes /\
    export_shared (mapping w) (state_mem returned) = Some region /\
    after = file_host (timed_host
      (update_life (host (processes w) region (semaphore_set w) (adjustments w)) (file_owner out) p (Running returned))
      now sleeps) (output_file (file_owner out) (file_descriptor out) bytes).
Proof.
  intros Found At Current Step. inversion Step; subst.
  match goal with G : PTree.get _ (processes w) = Some _ |- _ =>
    first [constr_eq G Found; fail 1 | rewrite Found in G; injection G as <-]
  end.
  match goal with L : life p = Running _ |- _ =>
    first [constr_eq L At; fail 1 | rewrite At in L; injection L as <-]
  end.
  match goal with M : import_shared _ _ = Some _ |- _ =>
    first [constr_eq M Current; fail 1 | rewrite Current in M; injection M as <-]
  end.
  eexists _, _, _. repeat split; eassumption || reflexivity.
Qed.

Local Lemma writev_reply_preserves_import p fd out state result ret bytes view :
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  import_shared (Some view) (state_mem state) = Some (state_mem state) ->
  regular_file_writev p fd out state result ret bytes ->
  import_shared (Some view) (state_mem ret) = Some (state_mem ret).
Proof.
  intros Private Current Write. destruct Write. cbn [state_mem syscall] in *.
  match goal with H : transfer _ _ _ _ _ _ _ _ |- _ => destruct H end; [exact Current | ..];
    destruct (Private view eq_refl) as (cell & ofs & At & Apart);
    unfold set_errno in *; rewrite At in *;
    eapply ProcessPrivateStore.private_store_keeps_import; eassumption.
Qed.

Theorem scheduled_write_all_writev_reply w now sleeps out p caller regs jm view table pre rem original e F result after :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let pos := cursor table pre in
  let count := Int.repr (Zlength rem) in
  let req := at_write_all_writev caller regs fd pos count (m_dry jm) in
  PTree.get pid (processes w) = Some p -> life p = Running req ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev result) after ->
  exists n err final,
    let next := Returnstate (word64 n) (writev_cont caller regs) (m_dry final) in
    let bytes := file_contents out ++ firstn (Z.to_nat n) (flatten rem) in
    after = file_host (timed_host (update_life w pid p (Running next)) now sleeps) (output_file pid fd bytes) /\
    (n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem))) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ vectors_frame table pre rem original (errno_cell p) err F (m_phi final).
Proof.
  cbn zeta. intros Found At Mapped Current Private Table Bounds Cursor Own Step.
  set (req := at_write_all_writev caller regs (file_descriptor out) (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm)) in *.
  assert (Sync : import_shared (mapping w) (state_mem req) = Some (m_dry jm)) by (rewrite Mapped; exact Current).
  destruct (scheduled_writev_inv w now sleeps out p req (m_dry jm) result after Found At Sync Step)
    as (ret & bytes & region & Transfer & Export & Reply).
  change (regular_file_writev p (file_descriptor out) (file_contents out) req result ret bytes) in Transfer.
  pose proof (writev_reply_preserves_import p _ _ req result ret bytes view Private Current Transfer) as RetSync.
  destruct (writev_call_memory jm p (file_descriptor out) table pre rem original e (file_contents out) F writev_signature
    WriteAllEntry.writev_types cc_default (writev_cont caller regs) result ret bytes Table Bounds Cursor Own Transfer)
    as (n & err & final & -> & Bound & Frame & Ghost & ->).
  rewrite Mapped, (shared_snapshot_round_trip _ _ _ RetSync) in Export. injection Export as <-.
  assert (Same : host (processes w) (Some view) (semaphore_set w) (adjustments w) = w).
  { destruct w; cbn in Mapped. now subst. }
  rewrite Same in Reply. exists n, err, final. exact (conj Reply (conj Bound (conj RetSync (conj Ghost Frame)))).
Qed.

(* A byte-transfer reply leaves dry memory untouched. Keep the count in
   the event label linked to the return register, including short writes. *)
Theorem scheduled_write_all_transferred_reply w now sleeps out p caller regs jm view table pre rem original e F n after :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let req := at_write_all_writev caller regs fd (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm) in
  PTree.get pid (processes w) = Some p -> life p = Running req ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev (Transferred n)) after ->
  let next := Returnstate (word64 (Z.of_nat n)) (writev_cont caller regs) (m_dry jm) in
  let bytes := file_contents out ++ firstn n (flatten rem) in
  after = file_host (timed_host (update_life w pid p (Running next)) now sleeps) (output_file pid fd bytes) /\
  (n <= List.length (flatten rem))%nat /\ Z.of_nat n <= Int64.max_signed.
Proof.
  cbn zeta. intros Found At Mapped Current Table Bounds Cursor Own Step.
  set (req := at_write_all_writev caller regs (file_descriptor out) (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm)) in *.
  assert (Sync : import_shared (mapping w) (state_mem req) = Some (m_dry jm)) by (rewrite Mapped; exact Current).
  destruct (scheduled_writev_inv w now sleeps out p req (m_dry jm) (Transferred n) after Found At Sync Step)
    as (ret & bytes & region & Transfer & Export & Reply).
  destruct (decode_at_writev_call jm _ _ _ _ _ _ _ Table Bounds Cursor Own) as (b & ofs & AtCursor & Decode).
  unfold req, at_write_all_writev in Transfer. rewrite AtCursor in Transfer.
  inversion Transfer; subst.
  match goal with D : read_write_vectors _ _ _ _ = Some ?vs |- _ =>
    rewrite Decode in D; injection D as <-
  end.
  match goal with T : transfer _ _ _ _ (Transferred n) _ _ _ |- _ => inversion T; subst end.
  cbn [state_mem] in Export. rewrite Mapped, (shared_snapshot_round_trip _ _ _ Current) in Export.
  injection Export as <-.
  assert (Same : host (processes w) (Some view) (semaphore_set w) (adjustments w) = w).
  { destruct w; cbn in Mapped. now subst. }
  rewrite Same. fold (flatten rem) in *. auto.
Qed.
