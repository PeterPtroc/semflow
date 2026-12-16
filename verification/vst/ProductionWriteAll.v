From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessWritev ProductionExecution ProductionStartupFrame ProductionWriteSite
  ProductionWriteVectors ProductionWriteRetry ProductionWriteFailure TraceClight TraceWriteAll WriteAllEntry WriteAllAdvance.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink WaitOracle ProcessLinuxFile WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition written_cells table original eb eo F phi := exists final,
  map vector_payload final = original /\ (descriptors table final * (errno_bytes eb eo * F))%logic phi.

Section Run.
Context (points : _) (program : Clight.program) (call : Invocation) (run : ConcreteRun)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Allowed : allowed_schedule program (linux points) call run) (Healthy : ProductionComposition.fault_free run)
  (Separate : aliased_paths call = false).

(* Each short write consumes bytes. An interrupted write consumes one or
   more steps of the finite prefix in which interruptions are possible. *)
Theorem write_loop_choice origin view eb eo fd caller b ofs original F :
  let table := Vptr b ofs in let ep := Vptr eb eo in
  (failure_seen run -> (align_chunk Mint32 | Ptrofs.unsigned eo)) ->
  is_call_cont caller -> b <> shared_block view -> eb <> shared_block view ->
  forall n jm regs pre rem out,
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> cursor_ok original pre rem -> positioned regs fd table pre rem ->
  payload_images (m_dry jm) b eb original -> write_cells table pre rem eb eo F (m_phi jm) ->
  write_site call origin view ep fd out (at_write_all_test caller regs (m_dry jm)) (at_state run n) ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry after) /\
    written_cells table original eb eo F (m_phi after) /\
    (write_site call origin view ep fd (out ++ flatten rem) (Returnstate (Vint Int.zero) caller (m_dry after)) (at_state run j) \/
     (failure_seen run /\ (exists err, Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (Vint err)) /\
      exists prefix, write_site call origin view ep fd prefix (Returnstate (Vint Int.mone) caller (m_dry after)) (at_state run j))).
Proof.
  intros table ep Aligned Caller Private Errno n jm regs pre rem out.
  destruct Allowed as (Fair & _ & cutoff & Stop).
  remember (length (flatten rem) + (cutoff - n))%nat as budget eqn:Cost.
  revert n jm regs pre rem out Cost. induction budget as [budget IH] using lt_wf_ind.
  intros n jm regs pre rem out Cost Sync Bounds Cursor Position Images Own Site.
  destruct Position as (Fd & Parts & Count).
  set (pos := cursor table pre) in *.
  assert (Pointer : isptr pos) by (unfold pos; apply cursor_positive; exact I).
  set (num := Int.repr (Zlength rem)) in *.
  assert (Signed : Int.signed num = Zlength rem) by (unfold num; rewrite Int.signed_repr by rep_lia; reflexivity).
  assert (Range : 1 <= Int.signed num <= 1024) by lia.
  pose proof (linked_write_all_loop_calls_writev program caller regs fd pos num (m_dry jm)
    Linked Range Pointer Fd Parts Count) as Request.
  destruct (write_site_path _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Site
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Request Sync)) as (t & Reached & At).
  set (R := (descriptors table pre * (errno_bytes eb eo * F))%logic).
  assert (Cells : (descriptors pos rem * R)%logic (m_phi jm)).
  { unfold write_cells in Own. unfold R, pos. eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  set (offset := Ptrofs.add ofs (Ptrofs.repr (16 * Zlength pre))).
  assert (Read : read_write_vectors (m_dry jm) b (Ptrofs.unsigned offset) (Z.to_nat (Int.signed num)) = Some (map vector_bytes rem)).
  { rewrite Signed, Zlength_correct, Nat2Z.id. eapply decode_images; [exact (proj2 Cursor)| |exact Images|exact Cells].
    rewrite <- (proj1 Cursor), map_app. intros p Member. apply in_or_app. now right. }
  assert (Cell : WaitOracle.private_wait_cell (Some view) ep).
  { intros v Eq. injection Eq as <-. exists eb,eo. now split. }
  destruct (write_site_choice _ _ _ _ Exec Fair origin view ep fd out caller regs b offset num (m_dry jm) _ t
    Separate At Sync Cell Range Read) as (u & Wait & [[(k & Size & Limit & Action & Reply)|(m' & Store & Import & Action & Reply)]|Failure]).
  - change (0 < k <= length (flatten rem))%nat in Size.
    destruct (Nat.eq_dec k (length (flatten rem))) as [Full|Short].
    + subst k. unfold flatten in Reply. rewrite firstn_all in Reply. fold (flatten rem) in Reply.
      assert (Bytes : 0 < Zlength (flatten rem) <= Int64.max_signed) by (rewrite Zlength_correct; lia).
      pose proof (linked_write_all_full_reply_returns_success program caller regs jm pos rem R Linked Caller Pointer
        (proj2 Cursor) (proj2 Bounds) Bytes Parts Count Cells) as Return.
      rewrite Zlength_correct in Return.
      destruct (write_site_path _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Reply
        (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Return Sync)) as (j & Later & Done).
      exists j,jm. split; [lia|]. refine (conj Sync (conj (Mem.unchanged_on_refl _ _) (conj _ (or_introl Done)))).
      exists (pre ++ rem). split; [exact (proj1 Cursor)|]. rewrite descriptors_append by exact I.
      rewrite VST.msl.seplog.sepcon_assoc. exact Own.
    + assert (Strict : (0 < k < length (flatten rem))%nat) by lia.
      destruct (short_retry _ _ _ _ Linked Exec Fair origin view eb eo fd _ caller regs b ofs pre rem original jm F k (S u)
        Private Sync Bounds Cursor (conj Fd (conj Parts Count)) Own Strict Limit Reply)
        as (v & next & left & right & te & Time & Current & Keep & Len & Retained & Suffix & Owned & Located & Test).
      assert (Frame : Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry next)).
      { eapply Mem.unchanged_on_implies; [exact Keep|]. unfold off_write. tauto. }
      assert (Less : (length (flatten right) + (cutoff - v) < budget)%nat).
      { rewrite Suffix, length_skipn. lia. }
      destruct (IH _ Less v next te left right _ eq_refl Current Len Retained Located
        (payload_images_frame _ _ _ _ _ Frame Images) Owned Test) as (j & after & Later & Synced & Kept & Final & Done).
      exists j,after. split; [lia|]. refine (conj Synced (conj (Mem.unchanged_on_trans _ _ _ _ Frame Kept) (conj Final _))).
      fold (flatten rem) in Done. rewrite Suffix, <- app_assoc, firstn_skipn in Done. exact Done.
  - assert (Early : (u < cutoff)%nat).
    { destruct (le_lt_dec cutoff u) as [Late|Early]; [exfalso; exact (Stop u _ Late Action I)|exact Early]. }
    destruct (interrupted_retry _ _ _ _ Linked Exec Fair origin view eb eo fd out caller regs table pre rem jm F m' (S u)
      Caller (conj Fd (conj Parts Count)) Own Store Import Reply)
      as (v & next & te & Time & Dry & Keep & Owned & Located & Test).
    assert (Frame : Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry next)).
    { eapply Mem.unchanged_on_implies; [exact Keep|]. unfold off_write. tauto. }
    rewrite <- Dry in Import. assert (Less : (length (flatten rem) + (cutoff - v) < budget)%nat) by lia.
    destruct (IH _ Less v next te pre rem out eq_refl Import Bounds Cursor Located
      (payload_images_frame _ _ _ _ _ Frame Images) Owned Test) as (j & after & Later & Synced & Kept & Final & Done).
    exists j,after. split; [lia|]. exact (conj Synced (conj (Mem.unchanged_on_trans _ _ _ _ Frame Kept) (conj Final Done))).
  - assert (Fault : failure_seen run).
    { destruct Failure as [(Act & _)|(err & mem & _ & _ & _ & _ & Act & _ )]; eexists u,_; exact (conj Act I). }
    set (G := (descriptors table (pre ++ rem) * F)%logic).
    assert (Frame : (errno_bytes eb eo * G)%logic (m_phi jm)).
    { unfold G. rewrite descriptors_append by exact I. eapply WritevMemory.use_derives; [|exact Own]. unfold write_cells. cancel. }
    destruct (writev_failure_return _ _ _ _ Linked Exec Fair origin view eb eo fd out caller regs jm G (S u)
      Caller Errno (Aligned Fault) Sync Frame) as (j & after & Later & Imported & Same & Retained & Load & Done).
    { destruct Failure as [(_ & Zero)|(err & mem & Range' & Other & Store & Import & _ & Negative)].
      - left. exact Zero.
      - right. exists err,mem. exact (conj Range' (conj Other (conj Store (conj Import Negative)))). }
    exists j,after. split; [lia|]. refine (conj Imported (conj _ (conj _ (or_intror (conj Fault (conj Load (ex_intro _ out Done))))))).
    + eapply Mem.unchanged_on_implies; [exact Same|]. unfold off_write. tauto.
    + exists (pre ++ rem). split; [exact (proj1 Cursor)|]. eapply WritevMemory.use_derives; [|exact Retained]. unfold G. cancel.
Qed.
Theorem write_all_choice origin view eb eo fd caller b ofs rem jm F n out :
  let table := Vptr b ofs in let ep := Vptr eb eo in let original := map vector_payload rem in
  (failure_seen run -> (align_chunk Mint32 | Ptrofs.unsigned eo)) ->
  is_call_cont caller -> b <> shared_block view -> eb <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> Forall vector_ok rem -> payload_images (m_dry jm) b eb original ->
  (descriptors table rem * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  write_site call origin view ep fd out (at_write_all caller fd table (Int.repr (Zlength rem)) (m_dry jm)) (at_state run n) ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry after) /\
    written_cells table original eb eo F (m_phi after) /\
    (write_site call origin view ep fd (out ++ flatten rem) (Returnstate (Vint Int.zero) caller (m_dry after)) (at_state run j) \/
     (failure_seen run /\ (exists err, Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (Vint err)) /\
      exists prefix, write_site call origin view ep fd prefix (Returnstate (Vint Int.mone) caller (m_dry after)) (at_state run j))).
Proof.
  intros table ep original Aligned Caller Private Errno Sync Bounds Good Images Own Site.
  pose proof (linked_write_all_enters_loop (globalenv program) caller fd table (Int.repr (Zlength rem)) (m_dry jm)) as Entry.
  destruct (write_site_path _ _ _ _ Linked Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Site
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Entry Sync)) as (t & Reached & Test).
  assert (Position : positioned (write_all_regs fd table (Int.repr (Zlength rem))) fd table [] rem).
  { unfold positioned. rewrite cursor_nil by exact I. repeat split; reflexivity. }
  assert (Cells : write_cells table [] rem eb eo F (m_phi jm)).
  { unfold write_cells. rewrite cursor_nil by exact I. cbn [descriptors]. rewrite VST.msl.seplog.sepcon_comm, VST.msl.seplog.sepcon_emp. exact Own. }
  destruct (write_loop_choice origin view eb eo fd caller b ofs original F Aligned Caller Private Errno t jm _ [] rem out
    Sync Bounds (conj eq_refl Good) Position Images Cells Test) as (j & after & Later & Done).
  exists j,after. split; [lia|exact Done].
Qed.

Theorem fair_write_loop origin view eb eo fd caller b ofs original F :
  let table := Vptr b ofs in let ep := Vptr eb eo in
  is_call_cont caller -> b <> shared_block view -> eb <> shared_block view ->
  forall n jm regs pre rem out,
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> cursor_ok original pre rem -> positioned regs fd table pre rem ->
  payload_images (m_dry jm) b eb original -> write_cells table pre rem eb eo F (m_phi jm) ->
  write_site call origin view ep fd out (at_write_all_test caller regs (m_dry jm)) (at_state run n) ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry after) /\
    written_cells table original eb eo F (m_phi after) /\
    write_site call origin view ep fd (out ++ flatten rem) (Returnstate (Vint Int.zero) caller (m_dry after)) (at_state run j).
Proof.
  intros table ep Caller Private Errno n jm regs pre rem out Sync Bounds Cursor Position Images Own Site.
  destruct (write_loop_choice origin view eb eo fd caller b ofs original F (fun Fault => False_rect _ (Healthy Fault))
    Caller Private Errno n jm regs pre rem out Sync Bounds Cursor Position Images Own Site)
    as (j & after & Later & Import & Frame & Cells & [Done|(Fault & _)]).
  - exists j,after. exact (conj Later (conj Import (conj Frame (conj Cells Done)))).
  - exact (False_rect _ (Healthy Fault)).
Qed.
Theorem fair_write_all origin view eb eo fd caller b ofs rem jm F n out :
  let table := Vptr b ofs in let ep := Vptr eb eo in let original := map vector_payload rem in
  is_call_cont caller -> b <> shared_block view -> eb <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> Forall vector_ok rem -> payload_images (m_dry jm) b eb original ->
  (descriptors table rem * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  write_site call origin view ep fd out (at_write_all caller fd table (Int.repr (Zlength rem)) (m_dry jm)) (at_state run n) ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_write b eb) (m_dry jm) (m_dry after) /\
    written_cells table original eb eo F (m_phi after) /\
    write_site call origin view ep fd (out ++ flatten rem) (Returnstate (Vint Int.zero) caller (m_dry after)) (at_state run j).
Proof.
  intros table ep original Caller Private Errno Sync Bounds Good Images Own Site.
  destruct (write_all_choice origin view eb eo fd caller b ofs rem jm F n out (fun Fault => False_rect _ (Healthy Fault))
    Caller Private Errno Sync Bounds Good Images Own Site) as (j & after & Later & Import & Frame & Cells & [Done|(Fault & _)]).
  - exists j,after. exact (conj Later (conj Import (conj Frame (conj Cells Done)))).
  - exact (False_rect _ (Healthy Fault)).
Qed.
End Run.
