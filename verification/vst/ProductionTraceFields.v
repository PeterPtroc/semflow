From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.floyd Require mapsto_memory_block.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigClight ProductionControl ProductionParent ProductionRoleEntry ProductionRoleHead
  ProductionSpawn ProductionTaskLoads ProductionTraceCall ProductionWorkerDispatch TraceRecordProof.
From SemFlow Require ConfigActors ConfigOwned ConfigTask ConfigTaskRefinement ConfigWords Input MainChildEntry MainClose
  ProductionConfigStorage ProductionReap Protocol TraceCall WorkerSpawnResources WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Instance config_to_trace : change_composite_env ConfigWords.CompSpecs TraceRecordProof.CompSpecs.
Proof. make_cs_preserve ConfigWords.CompSpecs TraceRecordProof.CompSpecs. Defined.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation kind a := (Input.kind (ConfigActors.actor_key a)).
Definition lane_bit lane := match lane with Protocol.A => false | Protocol.B => true end.
Definition trace_actor cfg i lane :=
  @field_at TraceRecordProof.CompSpecs Tsh t_actor [StructField _type] (vint (kind_code (lane_bit lane))) (actor_at cfg i).
Definition trace_job cfg j e lane := logged_task (task_pointer cfg j)
  (ConfigOwned.id_pointer (ConfigTask.entry_location e)) (lane_bit lane).

Local Lemma lane_vint lane : ConfigTask.vord (ConfigTask.lane_index lane) = vint (kind_code (lane_bit lane)).
Proof. destruct lane; reflexivity. Qed.

Local Lemma actor_trace_fields cfg actors i :
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  exists F, ConfigActors.actor_array actors (ptr cfg) = (trace_actor cfg i (kind (Znth i actors)) * F)%logic.
Proof.
  intros Index Size. rewrite (ConfigActors.expose_actor _ _ _ Index),
    (ProductionConfigStorage.vacant_actor_address cfg i ltac:(lia)).
  change (Vptr cfg (Ptrofs.repr (40 + 20 * i))) with (actor_at cfg i).
  destruct (ProductionRoleHead.split_fields (Znth i actors) (actor_at cfg i)) as (R & Split).
  rewrite Split. unfold trace_actor, lane_word. rewrite lane_vint.
  rewrite (@field_at_change_composite ConfigWords.CompSpecs TraceRecordProof.CompSpecs config_to_trace
    Tsh ConfigActors.t_actor [StructField _type] (vint (kind_code (lane_bit (kind (Znth i actors)))))
    (vint (kind_code (lane_bit (kind (Znth i actors))))) (JMeq_refl _) eq_refl).
  match goal with |- exists _, ((?l * (?a * ?w * ?r)) * ?h)%logic = _ => exists (l * w * r * h)%logic end.
  change t_actor with ConfigActors.t_actor.
  apply VST.msl.seplog.pred_ext; cancel.
Qed.

Lemma selected_task_storage cfg tasks j :
  0 <= j < Zlength tasks -> Zlength tasks <= 100 ->
  exists F, ConfigTask.task_table tasks (ptr cfg) =
    (data_at Tsh ConfigOwned.t_task (ConfigOwned.task_repr (ConfigTask.slot (Znth j tasks))) (task_pointer cfg j) * F)%logic.
Proof.
  intros Index Size. unfold ConfigTask.task_table. rewrite (ConfigTask.table_entry _ _ _ Index).
  assert (Address : ConfigOwned.task_addr (ptr cfg) j = task_pointer cfg j).
  { unfold ConfigOwned.task_addr. rewrite field_compatible_field_address; [reflexivity|].
    apply ProductionConfigStorage.config_field_compatible, compute_legal_nested_field_spec'.
    simpl_compute_legal_nested_field. constructor; [change (0 <= j < 100); lia|constructor]. }
  rewrite Address. match goal with |- exists _, (?count * (?l * ?item * ?r * ?unused))%logic = _ =>
    exists (count * l * r * unused)%logic end. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Local Lemma split_task cfg j e lane :
  ConfigOwned.task_type (ConfigTask.slot e) = ConfigTask.vord (ConfigTask.lane_index lane) ->
  exists F, data_at Tsh ConfigOwned.t_task (ConfigOwned.task_repr (ConfigTask.slot e)) (task_pointer cfg j) =
    (task_fields (Some (trace_job cfg j e lane)) * F)%logic.
Proof.
  intro TypeWord. set (p := task_pointer cfg j). set (v := ConfigOwned.task_repr (ConfigTask.slot e)).
  unfold data_at at 1. rewrite (@field_at_Tstruct ConfigWords.CompSpecs Tsh ConfigOwned.t_task [] _Task noattr v v p
    eq_refl (JMeq_refl _)). simpl co_members.
  cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer, v. simpl. rewrite TypeWord, lane_vint.
  rewrite (@field_at_change_composite ConfigWords.CompSpecs TraceRecordProof.CompSpecs config_to_trace
    Tsh ConfigOwned.t_task [StructField _type] (vint (kind_code (lane_bit lane))) (vint (kind_code (lane_bit lane)))
    (JMeq_refl _) eq_refl).
  rewrite (@field_at_change_composite ConfigWords.CompSpecs TraceRecordProof.CompSpecs config_to_trace
    Tsh ConfigOwned.t_task [StructField _id] (ConfigOwned.id_pointer (ConfigOwned.id_storage (ConfigTask.slot e)))
    (ConfigOwned.id_pointer (ConfigOwned.id_storage (ConfigTask.slot e))) (JMeq_refl _) eq_refl).
  exists (@field_at ConfigWords.CompSpecs Tsh ConfigOwned.t_task [StructField _value] (ConfigOwned.task_value (ConfigTask.slot e)) p *
    @field_at ConfigWords.CompSpecs Tsh ConfigOwned.t_task [StructField _producer] (stored_index e) p)%logic.
  cbn [task_fields trace_job task_ptr id_ptr b_task]. unfold stored_index, ConfigTask.entry_location.
  change t_task with ConfigOwned.t_task. fold p. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Local Transparent mpred Nveric Sveric.
(* Expose the two arrays once. The closing operation also recovers the
   actual semid from the run structure in the returned memory. *)
Theorem role_array_frame ep b rb cfg actors tasks slot jm sid produces :
  role_snapshot ep b rb cfg actors tasks slot jm -> role_slot b produces slot ->
  TraceCall.semid_load rb sid (m_dry jm) ->
  exists F, let P := (ConfigActors.actor_array actors (ptr cfg) * (ConfigTask.task_table tasks (ptr cfg) * F))%logic in
    private_to b P /\ (P * TT)%logic (m_phi jm) /\
    forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks slot after /\ TraceCall.semid_load rb sid (m_dry after).
Proof.
  intros [Live (eb & eo & saved & conf & producers & status & children & cells & Ptr & Err & Align & Table & Cfg & Private & Own)] Kind Load.
  set (R := spawn_private rb cfg b saved conf actors tasks producers status eb eo) in *.
  set (P := role_frame (spawn_frame children cells cfg (Zlength actors) R) slot) in *.
  assert (Read : forall m, (P * TT)%logic (m_phi m) -> TraceCall.semid_load rb saved (m_dry m)).
  { intros m Frame. apply (proj2 (owned_run_loads m rb b saved TT ltac:(
      assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _);
      rewrite <- Room; eapply WritevMemory.use_derives; [|exact Frame];
      unfold P, R, spawn_frame, table_frame, spawn_private, parent_payload;
      destruct slot; cbn [role_frame]; cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _)))). }
  assert (saved = sid) as Same by (pose proof (Read jm Own); unfold TraceCall.semid_load in *; congruence).
  assert (Expose : exists F, P = (ConfigActors.actor_array actors (ptr cfg) * (ConfigTask.task_table tasks (ptr cfg) * F))%logic).
  { unfold P, R, spawn_frame, table_frame, spawn_private, parent_payload.
    match goal with |- exists _, role_frame (?p * (?q * (?err * ((?a * (?texts * (?tasks * ?tail))) * ?s))))%logic _ = _ =>
      exists (role_frame (p * q * err * texts * tail * s)%logic slot) end.
    destruct slot; cbn [role_frame]; apply VST.msl.seplog.pred_ext; cancel. }
  destruct Expose as (F & Split). exists F. cbn zeta. rewrite <- Split. split.
  - pose proof (ProductionReap.spawn_frame_outside children cells cfg (Zlength actors) b R Table Cfg Private) as Outside.
    unfold P. destruct slot; [|exact Outside]. intro bytes. apply WorkerSpawnResources.sepcon_private.
    + apply WorkerSpawnResources.memory_block_private; [lia|intros view [= <-]; exact (proj2 Kind)].
    + apply Outside.
  - split; [exact Own|]. intros after Valid Frame. split; [|rewrite <- Same; exact (Read after Frame)].
    split; [exact Valid|]. exists eb, eo, saved, conf, producers, status, children, cells.
    exact (conj Ptr (conj Err (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Theorem role_trace_frame ep b rb cfg actors tasks slot jm sid produces i j pa job :
  role_snapshot ep b rb cfg actors tasks slot jm -> role_slot b produces slot -> TraceCall.semid_load rb sid (m_dry jm) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> 0 <= j < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches pa (Znth j tasks) job -> kind (Znth i actors) = Input.task_kind job ->
  exists F, let lane := Input.task_kind job in
    let P := (task_fields (Some (trace_job cfg j (Znth j tasks) lane)) * (trace_actor cfg i lane * F))%logic in
    private_to b P /\ (P * TT)%logic (m_phi jm) /\
    forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks slot after /\ TraceCall.semid_load rb sid (m_dry after).
Proof.
  intros Snap Slot Sid I Actors J Tasks (_ & _ & TypeWord & _) Lane.
  destruct (role_array_frame _ _ _ _ _ _ _ _ _ _ Snap Slot Sid) as (R & Arrays).
  destruct (actor_trace_fields cfg _ i I Actors) as (A & Actor).
  destruct (selected_task_storage cfg _ j J Tasks) as (T & Task).
  destruct (split_task cfg j _ _ TypeWord) as (V & Value).
  rewrite Lane in Actor. exists (V * A * T * R)%logic. cbn zeta in Arrays |- *.
  rewrite Actor, Task, Value in Arrays.
  assert (Order : (task_fields (Some (trace_job cfg j (Znth j tasks) (Input.task_kind job))) *
    (trace_actor cfg i (Input.task_kind job) * (V * A * T * R)))%logic =
    ((trace_actor cfg i (Input.task_kind job) * A) *
      ((task_fields (Some (trace_job cfg j (Znth j tasks) (Input.task_kind job))) * V * T) * R))%logic)
    by (apply VST.msl.seplog.pred_ext; cancel).
  rewrite Order. exact Arrays.
Qed.
