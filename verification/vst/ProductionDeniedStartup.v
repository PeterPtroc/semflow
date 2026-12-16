From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionReportReturn ProductionMainInitialize ProductionTraceStorage ProductionCreateReturn ProductionCreateDenied
  ProductionStartupLedger ProductionUnmap.
From SemFlow Require IpcCreateInit IpcCreateEntry ProductionDiagnostics ProductionMainOutput ProgramLink SharedInit WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition creation_return call run ep waiting k view F :=
  exists j w jm, (waiting < j)%nat /\ attached_root call w (at_state run j) /\
    root_alone call ep (Returnstate (Vint Int.mone) (call_cont k) (m_dry jm)) w /\
    mapping w = Some view /\ (cleanup_available run -> semaphore_set w = None) /\
    import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
    (F : mpred) (m_phi jm) /\ (exists err, Mem.loadv Mint32 (m_dry jm) ep = Some (Vint err)) /\
    no_children (acquired_resources (at_state run j)) /\ mapped_length view = SharedInit.shared_size /\
    disk_input (at_state run j) = disk_input (at_state run waiting) /\
    disk_output (at_state run j) = disk_output (at_state run waiting) /\
    active_output (at_state run j) = active_output (at_state run waiting) /\
    output_handle (at_state run j) = output_handle (at_state run waiting) /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run waiting)).

Theorem denied_startup_returns points program call run mapped waiting eb eo k values arg cap view b (R F : mpred) :
  let ep := Vptr eb eo in let owner := reserved_trace (shared_block view) ep in
  let rest := (errno_bytes eb eo * (owner * F))%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  ProductionMainOutput.output_phase_ledger (acquired_resources (at_state run mapped)) ->
  action_at run mapped = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) ->
  root_moves call run (S mapped) waiting -> (S mapped <= waiting)%nat ->
  eb <> shared_block view -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  values <> shared_block view -> arg <> shared_block view ->
  (VST.msl.seplog.derives R rest) -> creation_denied points program call run waiting ep k values arg cap view R ->
  creation_return call run ep waiting k view rest.
Proof.
  intros ep owner rest Link Exec Fair Ledger Mapped Init Le Private Align V A Rearrange
    (n & w & jm & Later & Map & Sync & Writer & Input & Output & Lib & Handle & Choice).
  assert (Reply : setup_span run waiting n /\ attached_root call w (at_state run n) /\
    exists i sem, (n < i)%nat /\ writer_frame (at_state run n) (at_state run i) /\
      (cleanup_available run -> sem = None) /\ error_return call run ep i k view sem rest).
  { destruct Choice as [(Moves & Empty & Frame & Denied)|(z & sid & Time & Before & After & Get & Pos & SetAt & Frame & Denied)].
    - split; [exact (moves_setup _ _ _ _ Moves)|]. split; [destruct Denied as (s & At & _); exact At|].
      destruct (semget_failure_returns points program call run eb eo n w k values arg cap jm view (owner * F)%logic
        Link Exec Fair Denied Map Empty Sync Private V A) as [Resources Result].
      { eapply WritevMemory.use_derives; [|exact Frame]. apply VST.msl.seplog.sepcon_derives; [apply VST.msl.seplog.derives_refl|exact Rearrange]. }
      exists (S n),None. split; [lia|]. exact (conj (attached_writer_frame _ _ Resources) (conj (fun _ => eq_refl) Result)).
    - split.
      + intros t Range. destruct (lt_eq_lt_dec t z) as [[Lt| ->]|Gt].
        * apply (moves_setup _ _ _ _ Before); lia.
        * eexists. exact (conj Get I).
        * apply (moves_setup _ _ _ _ After); lia.
      + split; [destruct Denied as (s & At & _); exact At|].
        apply (setall_failure_returns points program call run eb eo n w k values arg cap sid jm view F
          Link Exec Fair Denied Map SetAt Sync Private Align V A).
        eapply WritevMemory.use_derives; [|exact Frame]. apply VST.msl.seplog.sepcon_derives; [apply VST.msl.seplog.derives_refl|exact Rearrange]. }
  destruct Reply as (Span & At & i & sem & Lt & Keep & Clean & j & after & ready & End & Here & Alone & M & Same & Import & Owned & Load & R2 & Moves).
  destruct (startup_frame points program call run mapped n b Exec Ledger Mapped ltac:(lia)
    ltac:(intros t Range; destruct (Nat.lt_ge_cases t waiting); [apply (moves_setup _ _ _ _ Init)|apply Span]; lia)
    (attached_view _ _ _ At)) as (Empty & v & Image & Len).
  rewrite (attached_host _ _ _ At), Map in Image. injection Image as <-.
  destruct (join_writer_frame _ _ _ Keep (attached_writer_frame _ _ R2)) as (Active & In & Out & _ & Ids & Log & Desc & _).
  exists j,after,ready. split; [lia|]. refine (conj Here (conj Alone (conj M (conj (fun Available => eq_trans Same (Clean Available))
    (conj Import (conj Owned (conj Load _))))))).
  rewrite Log, In, Out, Active, Desc, Ids, Lib. exact (conj Empty (conj Len (conj Input (conj Output (conj Writer (conj Handle eq_refl)))))).
Qed.
