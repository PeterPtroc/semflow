From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.

From VST.veric Require Import juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProcessCore ProcessKernelControls ProcessOrdinaryProjection.
From SemFlow Require IpcCreateInit MainSharedInit ProcessMutex ProgramLink Protocol.

Local Open Scope logic.

(* One real IPC call composes the separation-logic initialization resource
   with the process scheduler and the common-memory control projection. *)
Theorem initialized_pool_setall_projects {Job} program w pid p original jm k cap sid old
    b ofs arg shared F (pa pb : list (list Job)) ca cb j controls view target common :
  let values := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let init_args := IpcCreateInit.setall_memory cap (Vptr b ofs) arg in
  let pool := MainSharedInit.initialized_shared cap shared in
  ProgramLink.linked = Some program ->
  PTree.get pid (processes w) = Some p -> life p = Running original ->
  with_mem original (m_dry jm) = IpcCreateInit.setall_request sid arg k (m_dry jm) ->
  import_shared (mapping w) (state_mem original) = Some (m_dry jm) ->
  2 <= cap <= 32 -> semaphore_set w = Some (sid, old) ->
  app_pred (init_args * (pool * F)) (m_phi jm) ->
  mapping w = Some view -> running_controls_project (globalenv program) w j controls view target common ->
  exists after fd args k' kernel_after,
    clight_production_fragment w pid (SemaphoreConfigured values) after /\
    semaphore_set after = Some (sid, values) /\ ProcessMutex.mutex_refines after sid None /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (Vint Int.zero) k (m_dry jm)))) /\
    app_pred (pool * (init_args * F)) (m_phi jm) /\
    (exists ctl, PTree.get pid controls = Some ctl /\ with_mem ctl common = Callstate fd args k' common) /\
    reduce clight_internal_step (globalenv program) pid p w (Callstate fd args k' common)
      (SemaphoreConfigured values) (Running (Returnstate (Vint Int.zero) k' common)) kernel_after /\
    semaphore_set kernel_after = Some (sid, values) /\ adjustments kernel_after = adjustments after /\
    mapping after = Some view /\ running_controls_project (globalenv program) after j
      (PTree.set pid (Returnstate (Vint Int.zero) k' common) controls) view target common.
Proof.
  cbn zeta. intros Linked Present Live At Import Cap Existing Own Map Project.
  destruct (MainSharedInit.setall_preserves_initialized_pool program w pid p original jm k cap sid old
    b ofs arg shared F pa pb ca cb Linked Present Live At Import Cap Existing Own)
    as (after & Configured & Sem & Lock & Reply & Keep & _).
  destruct (successful_sysv_preserves_controls program w pid _ after Int.zero j controls view target common
    Linked Configured eq_refl Map Project)
    as (caller & fd & args & k' & kernel_after & Caller & Call & Reduction & SemAfter & Undo & MapAfter & ProjectAfter).
  assert (caller = p) as -> by congruence.
  exists after, fd, args, k', kernel_after.
  split; [exact Configured |]. split; [exact Sem |]. split; [exact Lock |]. split; [exact Reply |].
  split; [exact Keep |]. split; [exact Call |]. split; [exact Reduction |].
  split; [congruence |]. split; [symmetry; exact Undo |]. now split.
Qed.
