From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProductionControl ProductionExecution ProductionProducerRequest ProductionProducerScan
  ProductionTaskLoads ProductionWorkerRole.
From SemFlow Require ConfigActors ConfigInit ConfigInitRefinement ConfigReadPrefix ConfigTask
  ConfigTaskRefinement Input Protocol WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Instance key_default : Inhabitant Input.ActorKey := ConfigActors.actor_key default.
#[local] Instance name_default : Inhabitant Strings.String.string := Strings.String.EmptyString.
#[local] Instance job_default : Inhabitant Input.Task := Input.task 0 Protocol.A 0 0.
Local Open Scope Z_scope.
Local Notation key := ConfigActors.actor_key.
Local Notation group := ConfigInit.group_actors.

Local Lemma group_position g n p : 1 <= p <= n -> Znth (p-1) (group g n) = ConfigInit.new_actor g p.
Proof.
  intros Bounds. unfold ConfigInit.group_actors.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  unfold Znth. rewrite if_false by lia. rewrite seq_nth by lia. f_equal. lia.
Qed.

(* Delay records may change the cell, but never its position or its key. *)
Theorem assigned_actor accepted conf records actors entries job :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors entries) ->
  In job (Input.tasks records) ->
  let z := assigned_index (Input.pa_count conf) job in
  0 <= z < Zlength actors /\ key (Znth z actors) =
    Input.actor_key Input.Produces (Input.task_kind job) (Input.producer job).
Proof.
  intros (Tokens & _ & _ & Order & _) Member z.
  assert (Range : 0 <= Input.pa_count conf /\ 0 <= Input.pb_count conf /\
    1 <= Input.producer job <= Input.group_size conf Input.Produces (Input.task_kind job)).
  { destruct Tokens as [kw paw pbw caw cbw k pa pb ca cb tail rs K Pa Pb Ca Cb Data Size Distinct].
    pose proof (Input.configured_task_results _ _ _ Data) as All. rewrite Forall_forall in All.
    specialize (All _ Member). unfold Input.bounded in *. split; [simpl; lia|]. split; [simpl; lia|exact (proj2 (proj2 All))]. }
  rewrite ConfigInitRefinement.four_actor_groups in Order.
  pose proof (f_equal (@Zlength Input.ActorKey) Order) as Size.
  pose proof (Zlength_nonneg (group 2 (Input.ca_count conf) ++ group 3 (Input.cb_count conf))) as Rest.
  rewrite !Zlength_map, Zlength_app, Zlength_app, ConfigInit.group_actors_length, ConfigInit.group_actors_length in Size by lia.
  unfold z, assigned_index, ConfigTask.producer_base. destruct (Input.task_kind job);
    cbn [Input.group_size] in Range; split; try lia;
    rewrite <- (Znth_map _ key actors) by lia; rewrite Order, Znth_map by
      (rewrite Zlength_app, Zlength_app, ConfigInit.group_actors_length, ConfigInit.group_actors_length by lia; lia).
  - rewrite app_Znth1 by (rewrite ConfigInit.group_actors_length by lia; lia).
    rewrite Z.add_0_l, group_position by lia. reflexivity.
  - rewrite app_Znth2, ConfigInit.group_actors_length by (try rewrite ConfigInit.group_actors_length by lia; lia).
    rewrite app_Znth1 by (rewrite ConfigInit.group_actors_length by lia; lia).
    replace (Input.pa_count conf + Input.producer job - 1 - Input.pa_count conf) with (Input.producer job - 1) by lia.
    rewrite group_position by lia. reflexivity.
Qed.

Definition remaining_plan conf records i start :=
  let jobs := Input.tasks records in
  filter (fun job => Z.eqb (assigned_index (Input.pa_count conf) job) i) (sublist start (Zlength jobs) jobs).

Theorem initial_plan accepted conf records actors entries i :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors entries) ->
  0 <= i < Zlength actors -> WorkerActorResources.actor_is_producer (Znth i actors) = true ->
  let a := key (Znth i actors) in
  remaining_plan conf records i 0 = Input.tasks_for (Input.kind a) (Input.ordinal a) records.
Proof.
  intros Prefix Index Producer a. unfold remaining_plan, Input.tasks_for. rewrite sublist_same by reflexivity.
  apply filter_ext_in. intros job Member.
  destruct (assigned_actor _ _ _ _ _ _ Prefix Member) as (Bounds & Owner).
  destruct Prefix as (_ & [_ Unique] & _).
  apply Bool.eq_true_iff_eq. rewrite Bool.andb_true_iff, !Z.eqb_eq. split.
  - intro Eq. unfold a. rewrite <- Eq, Owner. simpl. destruct (Input.task_kind job); auto.
  - intros (Kind & Ordinal). assert (Same : Input.task_kind job = Input.kind a).
    { destruct (Input.task_kind job), (Input.kind a); simpl in Kind; congruence. }
    assert (Role : Input.role a = Input.Produces).
    { unfold WorkerActorResources.actor_is_producer in Producer. unfold a. destruct (Input.role (key (Znth i actors))); congruence. }
    eapply NoDup_Znth_inj with (l := map (fun x => Input.actor_name (key x)) actors); try exact Unique;
      rewrite ?Zlength_map, ?Znth_map by lia; try lia.
    rewrite Owner, Same, Ordinal, <- Role. fold a. destruct a. reflexivity.
Qed.

Theorem scan_plan accepted conf records actors entries i start j :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors entries) ->
  0 <= start -> first_owned (assignments conf records) i start j ->
  if Z.ltb j (Zlength (assignments conf records)) then
    let job := Znth j (Input.tasks records) in
    remaining_plan conf records i start = job :: remaining_plan conf records i (j+1) /\
    ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j entries) job
  else remaining_plan conf records i start = [].
Proof.
  intros (_ & _ & _ & _ & Match & _) Nonneg (Range & Skipped & Hit).
  unfold assignments, remaining_plan in *. rewrite Zlength_map in Range, Hit |- *.
  set (jobs := Input.tasks records) in *.
  set (mine := fun job => Z.eqb (assigned_index (Input.pa_count conf) job) i).
  assert (Empty : filter mine (sublist start j jobs) = []).
  { destruct (filter mine (sublist start j jobs)) as [|x xs] eqn:E; [reflexivity|].
    assert (In x (filter mine (sublist start j jobs))) as Member by (rewrite E; now left).
    apply filter_In in Member as (Member & Owned). unfold mine in Owned. apply Z.eqb_eq in Owned.
    destruct (In_Znth _ _ Member) as (k & Bound & At). rewrite Zlength_sublist in Bound by lia.
    rewrite Znth_sublist in At by lia. exfalso. apply (Skipped (k + start) ltac:(lia)).
    rewrite Znth_map, At by lia. exact Owned. }
  rewrite (sublist_split start j (Zlength jobs) jobs), filter_app, Empty, app_nil_l by lia.
  destruct (Z.ltb j (Zlength jobs)) eqn:Test.
  - apply Z.ltb_lt in Test. split.
    + rewrite (sublist_split j (j+1) (Zlength jobs) jobs), sublist_one by lia.
      specialize (Hit Test). rewrite Znth_map in Hit by lia. cbn [app filter]. unfold mine. rewrite Hit, Z.eqb_refl. reflexivity.
    + eapply Forall2_Znth; [exact Match|]. rewrite (Forall2_Zlength Match). lia.
  - apply Z.ltb_ge in Test. rewrite sublist_nil_gen by lia. reflexivity.
Qed.

Theorem first_request_plan accepted conf records actors entries i run n stop pid parent ep b base k rb cfg ms :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors entries) ->
  0 <= i < Zlength actors -> WorkerActorResources.actor_is_producer (Znth i actors) = true ->
  producer_first run n stop pid parent ep b base k rb cfg i ms actors entries (assignments conf records) ->
  let a := key (Znth i actors) in let cont := role_cont k rb cfg i ms pid true in
  match Input.tasks_for (Input.kind a) (Input.ordinal a) records with
  | [] => exists q, (n <= q < stop)%nat /\
      at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) k) (at_state run q)
  | job :: rest => exists q j te, (n <= q < stop)%nat /\ 0 <= j < Zlength entries /\
      ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j entries) job /\
      remaining_plan conf records i (j+1) = rest /\
      at_control pid parent ep b (m_dry base) (put_request cont te rb cfg i pid j) (at_state run q) /\
      put_acquired run q stop pid parent ep b cont te rb cfg i j actors entries
  end.
Proof.
  intros Prefix Index Producer (j & te & t & First & _ & Time & _ & Result).
  pose proof (scan_plan _ _ _ _ _ i 0 j Prefix ltac:(lia) First) as Plan.
  cbn zeta. rewrite <- (initial_plan _ _ _ _ _ _ Prefix Index Producer).
  destruct (Z.ltb j (Zlength (assignments conf records))) eqn:Test.
  - destruct Plan as (-> & Match). destruct Result as (_ & q & Bound & Call & Lock).
    apply Z.ltb_lt in Test. unfold assignments in Test. rewrite Zlength_map in Test.
    destruct Prefix as (_ & _ & _ & _ & Table & _). destruct First as (Range & _).
    exists q, j, (first_log_regs te). split; [lia|]. split; [rewrite (Forall2_Zlength Table); lia|].
    exact (conj Match (conj eq_refl (conj Call Lock))).
  - rewrite Plan. destruct Result as (q & Bound & At). exists q. split; [lia|exact At].
Qed.
