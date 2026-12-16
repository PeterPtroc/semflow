From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import IpcClight ProcessCore ProcessSequential.
From SemFlow Require IpcCreateEntry IpcCreateInit IpcCreateValues MainSharedInit ProcessMutex ProcessReadOnly ProgramLink Protocol.

Local Open Scope logic.

Definition setall_guard :=
  match snd (IpcCreateInit.setall_parts IpcCreateInit.linked_create) with
  | Ssequence (Ssequence _ guard) _ => guard
  | _ => Sskip
  end.
Definition return_semid := Sreturn (Some (Etempvar _semid tint)).
Definition setall_reply k values arg cap sid :=
  IpcCreateInit.setall_cont IpcCreateInit.linked_create (IpcCreateEntry.stack_bindings values arg)
    (IpcCreateEntry.semget_temps cap sid) setall_guard return_semid k.

Local Lemma linked_setall_symbol :
  match ProgramLink.linked with
  | Some program => exists fn, Genv.find_symbol (globalenv program) _semctl = Some fn /\
      Genv.find_funct_ptr (globalenv program) fn = Some IpcCreateInit.semctl_external
  | None => False
  end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma setup_reaches_setall program w pid p k jm values arg cap sid view F :
  ProgramLink.linked = Some program -> 2 <= cap <= 32 ->
  values <> shared_block view -> arg <> shared_block view ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (IpcCreateEntry.at_setall_setup k values arg cap sid (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (IpcCreateEntry.stack_cells values arg * F) (m_phi jm) ->
  exists at_call ready,
    scheduled_c_steps (globalenv program) pid w at_call /\
    PTree.get pid (processes at_call) = Some (process (parent_pid p) (errno_cell p)
      (Running (IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero)
        (setall_reply k values arg cap sid) (m_dry ready)))) /\
    mapping at_call = Some view /\ semaphore_set at_call = semaphore_set w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    (ScalarImage.scalar_image (m_dry jm) (shared_block view) -> ScalarImage.scalar_image (m_dry ready) (shared_block view)) /\
    IpcCreateValues.outside_arg arg (m_dry jm) (m_dry ready) /\
    writes_only [values;arg] (m_dry jm) (m_dry ready) /\
    app_pred (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * F) (m_phi ready).
Proof.
  intros Linked Bounds ValuesPrivate ArgPrivate Found Live Map Imported Owned.
  destruct (IpcCreateValues.ipc_create_prepares_setall_view program k jm values arg cap sid view F
    Linked Bounds ValuesPrivate ArgPrivate Imported Owned) as (ready & Init & Sync & Frame).
  pose proof (ordinary_view_path_schedules _ pid _ _ Init w p Found Live Map) as Written.
  set (s := State _ _ _ _ _ _) in Written.
  set (middle := install_view w pid p (s, Some view)) in Written.
  pose proof linked_setall_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Sym & Fun).
  pose proof (IpcCreateInit.ipc_create_enters_setall (globalenv program) pid p w
    (IpcCreateEntry.stack_bindings values arg) (IpcCreateEntry.semget_temps cap sid) k (m_dry ready)
    sid arg fn setall_guard return_semid eq_refl (PTree.gss _ _ _) (PTree.gss _ _ _) eq_refl Sym Fun) as Call.
  pose proof (ProcessReadOnly.readonly_c_path_schedules _ _ _ _ _ _ Call middle
    (process (parent_pid p) (errno_cell p) (Running s)) (Some view)
    eq_refl (PTree.gss _ _ _) eq_refl eq_refl Sync) as Called.
  eexists _, ready. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption.
  - split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity |]. now split.
Qed.

(* The actual semget reply determines the ID stored by the initializer.
   Both arrays and the union are private, and both kernel calls share the
   same scheduler as the ordinary C steps. *)
Theorem semget_event_configures_pool {Job} program w replied pid p k jm values arg cap sid view shared F
    (pa pb : list (list Job)) ca cb :
  let initial := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let init_args := IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap shared in
  ProgramLink.linked = Some program ->
  clight_production_fragment w pid (SemaphoreCreated sid) replied ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (IpcCreateEntry.waiting_for_semget k values arg cap (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  2 <= cap <= 32 -> values <> shared_block view -> arg <> shared_block view ->
  app_pred (IpcCreateEntry.stack_cells values arg * (pool * F)) (m_phi jm) ->
  exists at_call configured ready,
    scheduled_c_steps (globalenv program) pid replied at_call /\
    clight_production_fragment at_call pid (SemaphoreConfigured initial) configured /\
    semaphore_set configured = Some (sid, initial) /\ ProcessMutex.mutex_refines configured sid None /\
    PTree.get pid (processes configured) = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (Vint Int.zero) (setall_reply k values arg cap sid) (m_dry ready)))) /\
    mapping configured = Some view /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    0 <= Int.signed sid /\ app_pred (pool * (init_args * F)) (m_phi ready).
Proof.
  cbn zeta. intros Linked Semget Present Live Map Import Bounds ValuesPrivate ArgPrivate Owned.
  destruct (IpcCreateEntry.semget_success_reaches_setup program w replied pid p k values arg cap sid (m_dry jm) view
    Linked Semget Present Live Map Import) as (setup & Prefix & Found & SetupMap & Sem & Sid).
  destruct (setup_reaches_setall program setup pid _ k jm values arg cap sid view _ Linked Bounds
    ValuesPrivate ArgPrivate Found eq_refl SetupMap Import Owned)
    as (at_call & ready & Setup & AtCall & CallMap & CallSem & Sync & _ & _ & _ & Frame).
  rewrite Sem in CallSem.
  assert (CallImport : import_shared (mapping at_call) (m_dry ready) = Some (m_dry ready)) by now rewrite CallMap.
  destruct (MainSharedInit.setall_preserves_initialized_pool program at_call pid _ _ ready
    (setall_reply k values arg cap sid) cap sid zero_adj values Ptrofs.zero (Vptr arg Ptrofs.zero) shared F pa pb ca cb
    Linked AtCall eq_refl eq_refl CallImport Bounds CallSem Frame)
    as (configured & Configured & SemAfter & Free & Reply & Post & MapAfter).
  exists at_call, configured, ready. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption.
  - split; [exact Configured |]. split; [exact SemAfter |]. split; [exact Free |]. split; [exact Reply |].
    split; [congruence |]. split; [exact Sync |]. split; [exact Sid | exact Post].
Qed.
