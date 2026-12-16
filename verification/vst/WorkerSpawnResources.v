From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require predicates_hered predicates_sl sepalg.
From VST.veric Require juicy_mem compcert_rmaps res_predicates mapsto_memory_block.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require ConfigActors ConfigLibc ConfigOwned ConfigTask MainForkReturn MainSpawnInitialization MainSpawnLoop.
From SemFlow Require ClightLocal MainForkEntry ProcessFork ProcessLinuxFile ProcessSequential ProgramLink.
From SemFlow Require SharedImportJuicy WorkerActorResources WorkerClight WorkerEntry WritevMemory.

Local Notation app_pred := predicates_hered.app_pred.
Local Notation m_phi := juicy_mem.m_phi.
Local Notation m_dry := juicy_mem.m_dry.
Local Open Scope logic.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
#[local] Existing Instance ConfigActors.actor_cell_default.

Definition private_assertion region (P : mpred) :=
  forall frame, app_pred P frame -> SharedImportJuicy.frame_outside_mapping region frame.

Local Lemma memory_block_private region sh n b ofs :
  0 <= n -> (forall shared, region = Some shared -> b <> shared_block shared) ->
  private_assertion region (memory_block sh n (Vptr b ofs)).
Proof.
  intros Size Private r [Bounds Range] [other z] Inside.
  destruct region as [view|]; [|exfalso; apply Inside; exact I].
  cbn [SharedImportJuicy.outside_mapping] in Inside.
  destruct (adr_range_dec (shared_block view, 0) (Zlength (shared_bytes view)) (other, z)) as [InRange|Out];
    [|contradiction].
  apply juicy_mem.adr_range_eq_block in InRange. subst other.
  change (app_pred (mapsto_memory_block.memory_block' sh (Z.to_nat n) b (Ptrofs.unsigned ofs)) r) in Range.
  rewrite mapsto_memory_block.memory_block'_eq in Range.
  2: { apply Ptrofs.unsigned_range. }
  2: { change (Ptrofs.unsigned ofs + n < Ptrofs.modulus) in Bounds.
       rewrite Z2Nat.id by exact Size. lia. }
  assert (Distinct : b <> shared_block view) by (apply Private; reflexivity).
  assert (OutOfBlock : ~ adr_range (b, Ptrofs.unsigned ofs) (Z.of_nat (Z.to_nat n)) (shared_block view, z)).
  { intro Alias. now apply juicy_mem.adr_range_eq_block in Alias. }
  unfold mapsto_memory_block.memory_block'_alt in Range.
  destruct (readable_share_dec sh);
    unfold res_predicates.VALspec_range, res_predicates.nonlock_permission_bytes in Range;
    specialize (Range (shared_block view, z));
    rewrite res_predicates.jam_false in Range by exact OutOfBlock;
    exact Range.
Qed.

Lemma data_at_private {cs : compspecs} region sh t v b ofs :
  (forall shared, region = Some shared -> b <> shared_block shared) ->
  private_assertion region (@data_at cs sh t v (Vptr b ofs)).
Proof.
  intros Private r Own. pose proof (data_at_memory_block sh t v (Vptr b ofs)) as Entails.
  rewrite SeparationLogic.derives_eq in Entails.
  apply (memory_block_private region sh (sizeof t) b ofs); [|exact Private | now apply Entails].
  pose proof (@Ctypes.sizeof_pos (@cenv_cs cs) t). change (0 <= Ctypes.sizeof t). lia.
Qed.

Lemma sepcon_private region P Q :
  private_assertion region P -> private_assertion region Q -> private_assertion region (P * Q).
Proof.
  intros Left Right r (r1 & r2 & Joined & Owned1 & Owned2) loc Inside.
  pose proof (compcert_rmaps.RML.resource_at_join _ _ _ loc Joined) as At.
  rewrite <- (Left r1 Owned1 loc Inside _ _ At). exact (Right r2 Owned2 loc Inside).
Qed.

Lemma actor_field_private {cs : compspecs} region sh t path v cfg pos :
  (forall shared, region = Some shared -> cfg <> shared_block shared) ->
  private_assertion region (@field_at cs sh t path v (Vptr cfg pos)).
Proof.
  intros Private r Own.
  pose proof (field_at_local_facts sh t path v (Vptr cfg pos)) as Facts.
  rewrite SeparationLogic.derives_eq in Facts. destruct (Facts _ Own) as [Fit _].
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Fit.
  change (app_pred (data_at sh (nested_field_type t path) v
    (Vptr cfg (Ptrofs.add pos (Ptrofs.repr (nested_field_offset t path))))) r) in Own.
  eapply data_at_private; eassumption.
Qed.

Local Lemma worker_fields_private region run cfg actors i :
  (forall shared, region = Some shared -> cfg <> shared_block shared) ->
  WorkerEntry.worker_ok (WorkerActorResources.selected_worker run cfg actors i) ->
  let worker := WorkerActorResources.selected_worker run cfg actors i in
  private_assertion region (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker).
Proof.
  intros Private (_ & _ & _ & Fit & _) worker.
  apply sepcon_private; unfold WorkerEntry.start_cell, WorkerEntry.role_cell, WorkerEntry.actor_ptr;
    change (WorkerEntry.config_ptr worker) with (Vptr cfg Ptrofs.zero);
    rewrite field_compatible_field_address by exact Fit;
    cbn [offset_val]; apply actor_field_private; exact Private.
Qed.

(* It is enough to partition the actual rmap once. Importing the current
   mapping preserves the same private subresource and replaces the rest. *)
Theorem shared_refresh_preserves_private_assertion region jm synchronized P :
  import_shared region (m_dry jm) = Some synchronized -> private_assertion region P ->
  app_pred (P * TT) (m_phi jm) ->
  exists ready, m_dry ready = synchronized /\ app_pred (P * TT) (m_phi ready).
Proof.
  intros Import Private (part & rest & Joined & Own & Other).
  destruct (SharedImportJuicy.import_shared_preserves_frame region jm synchronized rest part
    Import (sepalg.join_comm Joined) (Private part Own)) as (ready & updated & Dry & _ & Joined' & _).
  exists ready. split; [exact Dry |]. exists part, updated.
  split; [apply sepalg.join_comm; exact Joined' | now split].
Qed.

Theorem worker_snapshot_survives_file_run before events after parent run cfg child i P :
  MainSpawnInitialization.file_run before events after ->
  Forall (fun event => MainSpawnInitialization.file_event_actor (file_output before) event <> Some child) events ->
  MainSpawnLoop.worker_waiting_with_snapshot (timed_process_host (file_timed_host before)) parent run cfg child i P ->
  MainSpawnLoop.worker_waiting_with_snapshot (timed_process_host (file_timed_host after)) parent run cfg child i P.
Proof.
  intros Run Other (ep & k & ve & te & jm & At & Own).
  exists ep, k, ve, te, jm. split; [|exact Own].
  eapply MainSpawnInitialization.file_run_of_peers_preserves_running; [exact Run |exact Other |exact At |reflexivity].
Qed.

(* The Clight call arguments and the VST entry fields come from the same
   fork snapshot. The table can be reassembled when the fields return. *)
Theorem spawned_worker_owns_entry_fields w parent run cfg child actors i R :
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= WorkerActorResources.actor_start (Znth i actors) <= 3000 ->
  MainSpawnLoop.worker_waiting_with_snapshot w parent run cfg child i
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * R) ->
  let worker := WorkerActorResources.selected_worker run cfg actors i in
  exists rest,
    WorkerEntry.worker_ok worker /\
    ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) =
      (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker * rest) /\
    MainSpawnLoop.worker_waiting_with_snapshot w parent run cfg child i
      (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker * (rest * R)).
Proof.
  intros Index Count Delay (ep & k & ve & te & jm & At & Own). cbn zeta.
  rewrite sepcon_assoc in Own.
  destruct (WorkerActorResources.selected_worker_owns_entry_fields jm run cfg actors i (R * TT)
    Index Count Delay Own) as (rest & OK & Table & Cells).
  exists rest. split; [exact OK |]. split; [exact Table |].
  exists ep, k, ve, te, jm. split; [exact At |].
  eapply WritevMemory.use_derives; [|exact Cells]. cancel.
Qed.

Lemma task_ids_private region entries :
  Forall (fun e => ProcessFork.private_id region (ConfigTask.entry_location e)) entries ->
  private_assertion region (ConfigTask.task_texts entries).
Proof.
  induction 1 as [|e entries Private _ IH].
  - intros r Empty loc _. change (app_pred predicates_sl.emp r) in Empty.
    rewrite res_predicates.emp_no in Empty. exact (Empty loc).
  - change (private_assertion region (ConfigTask.entry_text e * ConfigTask.task_texts entries)).
    apply sepcon_private; [|exact IH].
    unfold ConfigTask.entry_text, cstring, ConfigOwned.id_pointer. intros r [_ Text].
    eapply data_at_private; [|exact Text]. intros shared ->. exact Private.
Qed.

Theorem refresh_worker_inputs region jm m run cfg actors entries i R :
  let worker := WorkerActorResources.selected_worker run cfg actors i in
  let cells := (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker) in
  (forall shared, region = Some shared -> cfg <> shared_block shared) ->
  Forall (fun e => ProcessFork.private_id region (ConfigTask.entry_location e)) entries ->
  WorkerEntry.worker_ok worker -> app_pred (cells * (ConfigTask.task_texts entries * R)) (m_phi jm) ->
  import_shared region (m_dry jm) = Some m ->
  exists ready, m_dry ready = m /\
    app_pred (cells * (ConfigTask.task_texts entries * TT)) (m_phi ready) /\
    Forall (fun entry => ConfigLibc.dry_cstring m (ConfigOwned.id_pointer (ConfigTask.entry_location entry))
      (ConfigTask.key entry)) entries.
Proof.
  intros worker cells ConfigPrivate IdsPrivate OK Own Import.
  assert (private_assertion region (cells * ConfigTask.task_texts entries)) as Private.
  { apply sepcon_private; [unfold cells, worker; now apply worker_fields_private | now apply task_ids_private]. }
  assert (app_pred (cells * ConfigTask.task_texts entries * TT) (m_phi jm)) as Inputs.
  { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  destruct (shared_refresh_preserves_private_assertion _ _ _ _ Import Private Inputs) as (ready & Dry & Frame).
  exists ready. split; [exact Dry |]. split; [now rewrite <- sepcon_assoc |].
  rewrite <- Dry. eapply ProcessFork.task_texts_in_memory with (R := cells * TT).
  eapply WritevMemory.use_derives; [|exact Frame]. cancel.
Qed.

(* Peers can publish new shared bytes before this worker is selected.
   Importing those bytes preserves private startup fields and task IDs. *)
Theorem spawned_worker_refreshes_private_inputs w parent run cfg child actors entries i R :
  let worker := WorkerActorResources.selected_worker run cfg actors i in
  let cells := (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker) in
  (forall shared, mapping w = Some shared -> cfg <> shared_block shared) ->
  Forall (fun e => ProcessFork.private_id (mapping w) (ConfigTask.entry_location e)) entries ->
  WorkerEntry.worker_ok worker ->
  MainSpawnLoop.worker_waiting_with_snapshot w parent run cfg child i (cells * (ConfigTask.task_texts entries * R)) ->
  exists ep k ve te jm,
    PTree.get child (processes w) = Some (process (Some parent) ep
      (Running (MainForkReturn.at_worker_call k ve te run cfg i (m_dry jm)))) /\
    forall m, import_shared (mapping w) (m_dry jm) = Some m ->
      exists ready, m_dry ready = m /\
        app_pred (cells * (ConfigTask.task_texts entries * TT)) (m_phi ready) /\
        Forall (fun entry => ConfigLibc.dry_cstring m (ConfigOwned.id_pointer (ConfigTask.entry_location entry))
          (ConfigTask.key entry)) entries.
Proof.
  cbn zeta. intros ConfigPrivate IdsPrivate OK (ep & k & ve & te & jm & At & Own).
  exists ep, k, ve, te, jm. split; [exact At |]. intros m Import.
  rewrite sepcon_assoc, (sepcon_assoc (ConfigTask.task_texts entries)) in Own.
  exact (refresh_worker_inputs _ jm m run cfg actors entries i (R * TT) ConfigPrivate IdsPrivate OK Own Import).
Qed.

Definition worker_body_at k ve te run cfg i m :=
  let f := MainForkReturn.linked_worker_run in
  let temps := PTree.set WorkerClight._index (MainForkEntry.counter i)
      (PTree.set WorkerClight._config (Vptr cfg Ptrofs.zero)
        (PTree.set WorkerClight._run (Vptr run Ptrofs.zero) (create_undef_temps (fn_temps f)))) in
  State f (fn_body f) (MainForkReturn.worker_cont k ve te) empty_env temps m.

Lemma worker_body_entry ge k ve te run cfg i m :
  ClightLocal.ordinary_step ge (MainForkReturn.at_worker_call k ve te run cfg i m)
    (worker_body_at k ve te run cfg i m).
Proof.
  unfold MainForkReturn.at_worker_call, worker_body_at. apply ClightLocal.step_internal_function.
  constructor.
  - constructor.
  - vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]). constructor.
  - unfold list_disjoint. vm_compute. intros x y X Y ->. intuition congruence.
  - constructor.
  - reflexivity.
Qed.

(* The selected child enters its actual linked C body with the private
   resources established for the same imported memory. *)
Theorem spawned_worker_enters_body_with_private_inputs program before events file parent run cfg child actors entries i R :
  let w := timed_process_host (file_timed_host file) in
  let worker := WorkerActorResources.selected_worker run cfg actors i in
  let cells := (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker) in
  ProgramLink.linked = Some program -> PTree.get child (pending_sleeps (file_timed_host file)) = None ->
  (forall shared, mapping w = Some shared -> cfg <> shared_block shared) ->
  Forall (fun e => ProcessFork.private_id (mapping w) (ConfigTask.entry_location e)) entries ->
  MainSpawnInitialization.file_run before events file ->
  Forall (fun event => MainSpawnInitialization.file_event_actor (file_output before) event <> Some child) events ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> 0 <= WorkerActorResources.actor_start (Znth i actors) <= 3000 ->
  MainSpawnLoop.worker_waiting_with_snapshot (timed_process_host (file_timed_host before)) parent run cfg child i
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts entries * R)) ->
  exists ep k ve te archived,
    PTree.get child (processes w) = Some (process (Some parent) ep
      (Running (MainForkReturn.at_worker_call k ve te run cfg i (m_dry archived)))) /\
    forall m, import_shared (mapping w) (m_dry archived) = Some m ->
      exists after ready,
        ProcessLinuxFile.linux_file_step file (FileTimedEvent (ProcessAction child CStep)) after /\
        PTree.get child (processes (timed_process_host (file_timed_host after))) = Some
          (process (Some parent) ep (Running (worker_body_at k ve te run cfg i (m_dry ready)))) /\
        WorkerEntry.worker_ok worker /\
        app_pred (cells * (ConfigTask.task_texts entries * TT)) (m_phi ready) /\
        Forall (fun entry => ConfigLibc.dry_cstring (m_dry ready)
          (ConfigOwned.id_pointer (ConfigTask.entry_location entry)) (ConfigTask.key entry)) entries.
Proof.
  cbn zeta. intros Linked Idle ConfigPrivate IdsPrivate Peers Other Index Count Delay Snap.
  set (w := timed_process_host (file_timed_host file)) in *.
  pose proof (worker_snapshot_survives_file_run _ _ _ _ _ _ _ _ _ Peers Other Snap) as Current.
  destruct (spawned_worker_owns_entry_fields w parent run cfg child actors i _ Index Count Delay Current)
    as (rest & OK & _ & Cells).
  set (cells := (WorkerEntry.start_cell _ * WorkerEntry.role_cell _)) in *.
  assert (MainSpawnLoop.worker_waiting_with_snapshot w parent run cfg child i
    (cells * (ConfigTask.task_texts entries * (rest * R)))) as Inputs.
  { eapply MainSpawnLoop.worker_snapshot_entails; [|exact Cells]. cancel. }
  destruct (spawned_worker_refreshes_private_inputs w parent run cfg child actors entries i (rest * R)
    ConfigPrivate IdsPrivate OK Inputs) as (ep & k & ve & te & archived & At & Refresh).
  exists ep, k, ve, te, archived. split; [exact At |]. intros m Import.
  destruct (Refresh m Import) as (ready & Dry & Own & Strings). rewrite <- Dry in Import, Strings.
  set (s := MainForkReturn.at_worker_call k ve te run cfg i (m_dry archived)) in *.
  set (next := worker_body_at k ve te run cfg i (m_dry ready)).
  set (pr := process (Some parent) ep (Running s)) in *.
  assert (View : ProcessSequential.ordinary_view_step (globalenv program)
    (s, mapping w) E0 (next, mapping w)).
  { eapply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry ready).
    - exact Import.
    - unfold s. cbn [with_mem MainForkReturn.at_worker_call]. apply worker_body_entry.
    - apply (shared_snapshot_round_trip _ (m_dry archived) (m_dry ready)). exact Import. }
  pose proof (ProcessSequential.ordinary_view_step_schedules _ child w pr s (mapping w) _ At eq_refl eq_refl View) as Step.
  set (updated := ProcessSequential.install_view w child pr (next, mapping w)) in *.
  exists (file_host (timed_host updated (monotonic_now (file_timed_host file)) (pending_sleeps (file_timed_host file)))
    (file_output file)), ready. split.
  - destruct file as [[host now sleeps] out]. apply ScheduledTimed, ScheduleOrdinary; [exact Idle |].
    apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. now split.
  - split; [apply PTree.gss |]. split; [exact OK | now split].
Qed.
