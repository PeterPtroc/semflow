From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessWritev ProductionExecution ProductionStartupFrame ProductionWriteSite
  ProductionWriteVectors TraceClight TraceWriteAll WriteAllEntry WriteAllAdvance WriteAllShort WriteAllErrors.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionWaitFrame ProgramLink WaitOracle
  ProcessLinuxFile WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition write_cells table pre rem eb eo F :=
  (descriptors table pre * (descriptors (cursor table pre) rem * (errno_bytes eb eo * F)))%logic.
Definition positioned regs fd table pre rem :=
  regs ! _fd = Some (Vint fd) /\ regs ! _parts = Some (cursor table pre) /\ regs ! _count = Some (count_val rem).
Definition off_write table eb := fun b : block => fun _ : Z => b <> table /\ b <> eb.

Section Run.
Context (points : _) (program : Clight.program) (call : Invocation) (run : ConcreteRun)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Fair : fairly_scheduled program (linux points) call run).

Theorem interrupted_retry origin view eb eo fd out caller regs table pre rem jm F m' n :
  is_call_cont caller -> positioned regs fd table pre rem ->
  write_cells table pre rem eb eo F (m_phi jm) ->
  Mem.storev Mint32 (m_dry jm) (Vptr eb eo) (int_arg 4) = Some m' ->
  import_shared (Some view) m' = Some m' ->
  write_site call origin view (Vptr eb eo) fd out (Returnstate (Vlong Int64.mone) (writev_cont caller regs) m') (at_state run n) ->
  exists j after regs', (n <= j)%nat /\ m_dry after = m' /\
    Mem.unchanged_on (fun b _ => b <> eb) (m_dry jm) (m_dry after) /\
    write_cells table pre rem eb eo F (m_phi after) /\ positioned regs' fd table pre rem /\
    write_site call origin view (Vptr eb eo) fd out (at_write_all_test caller regs' (m_dry after)) (at_state run j).
Proof.
  intros Caller (Fd & Parts & Count) Own Store Sync Site. cbn [Mem.storev] in Store.
  set (R := (descriptors table pre * (descriptors (cursor table pre) rem * F))%logic).
  assert (Cells : (errno_bytes eb eo * R)%logic (m_phi jm)).
  { unfold write_cells in Own. unfold R. eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Cells Store) as (after & Dry & Frame).
  set (st := Returnstate (Vlong Int64.mone) (writev_cont caller regs) m') in *.
  set (pr := process None (Vptr eb eo) (Running st)).
  assert (Load : Mem.loadv Mint32 m' (errno_cell pr) = Some (Vint (Int.repr 4))).
  { exact (Mem.load_store_same _ _ _ _ _ _ Store). }
  pose proof (linked_write_all_negative_checks_errno program (host_of (at_state run n)) (root_pid call) pr caller regs m'
    (Int.repr 4) Linked Caller Load) as Path.
  destruct (write_site_readonly _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Site Sync Path) as (j & Later & Test).
  exists j,after,(write_all_errno_regs regs (Vptr eb eo) (Int.repr 4)).
  refine (conj Later (conj Dry (conj _ (conj _ (conj _ _))))).
  - rewrite Dry. eapply Mem.store_unchanged_on; [exact Store|]. intros; congruence.
  - unfold R in Frame. unfold write_cells. eapply WritevMemory.use_derives; [|exact Frame]. cancel.
  - unfold positioned, write_all_errno_regs. repeat rewrite PTree.gso by discriminate. auto.
  - rewrite Dry. exact Test.
Qed.

Theorem short_retry origin view eb eo fd out caller regs b ofs pre rem original jm F k n :
  let table := Vptr b ofs in
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  1 <= Zlength rem <= 1024 -> cursor_ok original pre rem -> positioned regs fd table pre rem ->
  write_cells table pre rem eb eo F (m_phi jm) ->
  (0 < k < length (flatten rem))%nat -> Z.of_nat k <= Int64.max_signed ->
  write_site call origin view (Vptr eb eo) fd out
    (Returnstate (word64 (Z.of_nat k)) (writev_cont caller regs) (m_dry jm)) (at_state run n) ->
  exists j after pre' rem' regs', (n <= j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (fun a _ => a <> b) (m_dry jm) (m_dry after) /\
    1 <= Zlength rem' <= 1024 /\ cursor_ok original pre' rem' /\ flatten rem' = skipn k (flatten rem) /\
    write_cells table pre' rem' eb eo F (m_phi after) /\ positioned regs' fd table pre' rem' /\
    write_site call origin view (Vptr eb eo) fd out (at_write_all_test caller regs' (m_dry after)) (at_state run j).
Proof.
  intros table Private Sync Bounds (Order & Good) (Fd & Parts & Count) Own Short Signed Site.
  assert (Positive : 0 < Z.of_nat k <= Int64.max_signed) by lia.
  assert (Strict : 0 <= Z.of_nat k < Zlength (flatten rem)) by (rewrite Zlength_correct; lia).
  assert (Unsigned : Z.of_nat k <= Int64.max_unsigned) by rep_lia.
  pose proof (linked_write_all_positive_reaches_scan (globalenv program) caller regs _ (m_dry jm) Positive) as Start.
  set (te := after_positive_write_regs regs (Z.of_nat k)) in *.
  assert (ScanParts : te ! _parts = Some (cursor table pre)).
  { unfold te, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Parts. }
  assert (ScanCount : te ! _count = Some (count_val rem)).
  { unfold te, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Count. }
  assert (ScanUsed : te ! _used = Some (word64 (Z.of_nat k))) by (unfold te, after_positive_write_regs; apply PTree.gss).
  destruct (linked_write_all_short_scan_retests program caller jm rem view b ofs original _ Linked Private Sync
    Good (proj2 Bounds) pre te _ Order Strict Unsigned ScanParts ScanCount ScanUsed Own)
    as (after & left & right & regs' & Scan & Synced & Ghost & Keep & Range & Retained & Suffix & Fd' & Parts' & Count' & Owned).
  destruct (write_site_path _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Site
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Start Sync)) as (t & Time & Mid).
  destruct (write_site_path _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Mid Scan) as (j & Later & Test).
  rewrite Nat2Z.id in Suffix. exists j,after,left,right,regs'. split; [lia|].
  refine (conj Synced (conj Keep (conj _ (conj Retained (conj Suffix (conj Owned (conj (conj _ (conj Parts' Count')) Test))))))).
  - lia.
  - rewrite Fd'. unfold te, after_positive_write_regs, WriteAllAdvance.after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Fd.
Qed.
End Run.
