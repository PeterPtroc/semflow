From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.floyd Require mapsto_memory_block.
From VST.msl Require predicates_hered.
From VST.veric Require juicy_mem.
From SemFlow Require Import ConfigActors ConfigClight ConfigOwned.
From SemFlow Require ConfigWords ConfigTask Input WorkerClight WorkerDelay WorkerEntry WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Instance config_to_worker : change_composite_env ConfigWords.CompSpecs WorkerDelay.CompSpecs.
Proof. make_cs_preserve ConfigWords.CompSpecs WorkerDelay.CompSpecs. Defined.
Local Open Scope logic.

Definition actor_is_producer a := match Input.role (actor_key a) with Input.Produces => true | Input.Consumes => false end.
Definition actor_start a := Input.startup_ms (actor_delay a).
Definition selected_worker run cfg actors i := WorkerEntry.worker (Vptr run Ptrofs.zero) (Vptr cfg Ptrofs.zero) i Tsh
  (actor_start (Znth i actors)) (actor_is_producer (Znth i actors)).

Local Definition actor_start_cell a p := field_at Tsh t_actor [StructField _start_ms] (Vint (Int.repr (actor_start a))) p.
Local Definition actor_role_cell a p := field_at Tsh t_actor [StructField _produces] (bool2val (actor_is_producer a)) p.

Local Lemma split_runtime_fields a p :
  exists rest, data_at Tsh t_actor (actor_rep a) p = (actor_start_cell a p * actor_role_cell a p * rest)%logic.
Proof.
  unfold data_at at 1.
  rewrite (@field_at_Tstruct ConfigWords.CompSpecs Tsh t_actor [] _Actor noattr (actor_rep a) (actor_rep a) p
    eq_refl (JMeq_refl _)).
  simpl co_members. cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer. simpl.
  rewrite bool2val_eq.
  exists (@field_at ConfigWords.CompSpecs Tsh t_actor name_path (map Vubyte (actor_name_bytes a ++ [Byte.zero])) p *
    @field_at ConfigWords.CompSpecs Tsh t_actor [StructField _type] (ConfigTask.vord (ConfigTask.lane_index (Input.kind (actor_key a)))) p *
    mapsto_memory_block.spacer Tsh 9 12 p *
    @field_at ConfigWords.CompSpecs Tsh t_actor [StructField _work_ms] (ConfigTask.vord (Input.work_ms (actor_delay a))) p).
  unfold name_path, actor_start_cell, actor_role_cell, actor_start, actor_is_producer, ConfigTask.vord.
  apply pred_ext; cancel.
Qed.

Local Lemma actor_layout_agrees cfg i :
  field_compatible t_config (one_actor i) cfg ->
  @field_compatible WorkerDelay.CompSpecs WorkerEntry.t_config (WorkerEntry.actor_path i) cfg /\
  actor_address cfg i = @field_address WorkerDelay.CompSpecs WorkerEntry.t_config (WorkerEntry.actor_path i) cfg.
Proof.
  intro Fit.
  assert (Preserved : cs_preserve_type ConfigWords.CompSpecs WorkerDelay.CompSpecs (@coeq _ _ config_to_worker) t_config = true)
    by reflexivity.
  pose proof (proj1 (@field_compatible_change_composite ConfigWords.CompSpecs WorkerDelay.CompSpecs config_to_worker
    t_config Preserved (one_actor i) cfg) Fit) as WorkerFit.
  split; [exact WorkerFit |]. unfold actor_address, WorkerEntry.actor_path.
  rewrite !field_compatible_field_address by assumption. reflexivity.
Qed.

(* The residual assertion is sufficient to reassemble the actor table
   after the entry contract returns both fields. The caller frame stays intact. *)
Theorem selected_worker_owns_entry_fields jm run cfg actors i F :
  0 <= i < Zlength actors -> Zlength actors <= 32 -> 0 <= actor_start (Znth i actors) <= 3000 ->
  predicates_hered.app_pred (actor_table actors (Vptr cfg Ptrofs.zero) * F) (juicy_mem.m_phi jm) ->
  let w := selected_worker run cfg actors i in
  exists rest,
    WorkerEntry.worker_ok w /\
    actor_table actors (Vptr cfg Ptrofs.zero) = (WorkerEntry.start_cell w * WorkerEntry.role_cell w * rest) /\
    predicates_hered.app_pred (WorkerEntry.start_cell w * WorkerEntry.role_cell w * (rest * F)) (juicy_mem.m_phi jm).
Proof.
  intros Index Count Delay Own. cbn zeta.
  set (base := Vptr cfg Ptrofs.zero) in *.
  set (a := Znth i actors) in *.
  set (w := selected_worker run cfg actors i).
  assert (field_compatible t_config [StructField _actor_count] base) as CountFit.
  { unfold actor_table, actor_count in Own. rewrite sepcon_assoc in Own.
    pose proof (WritevMemory.from_frame jm _ _ _
      (field_at_local_facts Tsh t_config [StructField _actor_count] (size_word (Zlength actors)) base) Own)
      as (whole & rest & _ & [CountFit _] & _). exact CountFit. }
  assert (field_compatible t_config (one_actor i) base) as Fit.
  { apply field_compatible_cons_Tarray with (t0 := t_actor) (n := 32) (a := noattr); [reflexivity | | lia].
    apply field_compatible_cons. split; [vm_compute; intuition congruence | exact (proj2 (proj1 (field_compatible_cons _ _ _ _) CountFit))]. }
  destruct (actor_layout_agrees _ _ Fit) as [WorkerFit Address].
  assert (WorkerEntry.worker_ok w) as WorkerOK.
  { unfold WorkerEntry.worker_ok, w, selected_worker. cbn.
    split; [exact I |]. split; [exact Delay |]. split; [lia |].
    split; [exact WorkerFit | apply readable_share_top]. }
  destruct (split_runtime_fields a (actor_address base i)) as (fields & Fields).
  assert (ActorSplit : data_at Tsh t_actor (actor_rep a) (actor_address base i) =
    (WorkerEntry.start_cell w * WorkerEntry.role_cell w * fields)).
  { unfold WorkerEntry.start_cell, WorkerEntry.role_cell.
    change (WorkerEntry.actor_ptr w) with (@field_address WorkerDelay.CompSpecs WorkerEntry.t_config
      (WorkerEntry.actor_path i) base).
    rewrite <- Address.
    change (data_at Tsh t_actor (actor_rep a) (actor_address base i) =
      (@field_at WorkerDelay.CompSpecs Tsh t_actor [StructField _start_ms]
        (Vint (Int.repr (actor_start a))) (actor_address base i) *
       @field_at WorkerDelay.CompSpecs Tsh t_actor [StructField _produces]
        (bool2val (actor_is_producer a)) (actor_address base i) * fields)).
    rewrite <- (f_equal (fun cell : val -> mpred => cell (actor_address base i))
      (@field_at_change_composite ConfigWords.CompSpecs WorkerDelay.CompSpecs config_to_worker
        Tsh t_actor [StructField _start_ms] (Vint (Int.repr (actor_start a))) (Vint (Int.repr (actor_start a)))
        (JMeq_refl _) eq_refl)).
    rewrite <- (f_equal (fun cell : val -> mpred => cell (actor_address base i))
      (@field_at_change_composite ConfigWords.CompSpecs WorkerDelay.CompSpecs config_to_worker
        Tsh t_actor [StructField _produces] (bool2val (actor_is_producer a)) (bool2val (actor_is_producer a))
        (JMeq_refl _) eq_refl)).
    exact Fields. }
  assert (exists rest, actor_table actors base = (WorkerEntry.start_cell w * WorkerEntry.role_cell w * rest))
    as (rest & Table).
  { exists (actor_count (Zlength actors) base *
      array_at Tsh t_config actors_path 0 i (sublist 0 i (map actor_rep actors)) base * fields *
      array_at Tsh t_config actors_path (i + 1) (Zlength actors)
        (sublist (i + 1) (Zlength actors) (map actor_rep actors)) base).
    unfold actor_table. rewrite (expose_actor actors base i Index).
    fold a. rewrite ActorSplit. apply pred_ext; cancel. }
  exists rest. split; [exact WorkerOK |]. split; [exact Table |].
  rewrite Table, sepcon_assoc in Own. exact Own.
Qed.
