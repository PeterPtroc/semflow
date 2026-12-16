From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProcessCore ProductionBalances ProductionBalanceScan ProductionExecution ProductionHeldEntry
  ProductionPublicImage ProductionPublicOrigin ProductionPublicScan ProductionSpawn ProductionTraceBudget ProductionTraceReserve.
From SemFlow Require ConfigActors ConfigInit ConfigInitRefinement ConfigReadPrefix Input Protocol ProductionDiagnostics.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Notation key := ConfigActors.actor_key.
Local Notation producer := Input.Produces.
Local Notation consumer := Input.Consumes.

Definition worker_grant records a := match Input.role a with
  | Input.Produces => flat_map task_rows (Input.tasks_for (Input.kind a) (Input.ordinal a) records)
  | Input.Consumes => [FirstGet a]
  end.

Lemma configured_keys accepted conf records actors tasks :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  map key actors = team conf producer ++ team conf consumer.
Proof.
  intros (_ & _ & _ & Order & _). rewrite Order, ConfigInitRefinement.four_actor_groups, !map_app.
  unfold ConfigInit.group_actors, team, members. rewrite !map_map, <- app_assoc. reflexivity.
Qed.

Lemma producer_grants conf records t :
  flat_map (worker_grant records) (members conf producer t) = plan_rows (Input.plans_for conf t records).
Proof.
  unfold members, plan_rows, Input.plans_for. induction (seq 1 (Z.to_nat (Input.group_size conf producer t)))
    as [|n ns IH]; [reflexivity|]. cbn [map flat_map concat]. rewrite List.flat_map_app, IH. reflexivity.
Qed.

Lemma consumer_grants conf records t :
  flat_map (worker_grant records) (members conf consumer t) = map FirstGet (members conf consumer t).
Proof.
  unfold members. induction (seq 1 (Z.to_nat (Input.group_size conf consumer t))) as [|n ns IH];
    [reflexivity|]. cbn [map flat_map]. rewrite IH. reflexivity.
Qed.

Lemma worker_grants conf records :
  flat_map (worker_grant records) (team conf producer ++ team conf consumer) =
  plan_rows (Input.plans_for conf Protocol.A records) ++ plan_rows (Input.plans_for conf Protocol.B records) ++
  map FirstGet (team conf consumer).
Proof.
  unfold team. rewrite !List.flat_map_app, !producer_grants, !consumer_grants, map_app, <- !app_assoc. reflexivity.
Qed.

(* Lookup is by the immutable fork table, never by the parent's partly
   cleared wait table. The default is unreachable for a launched PID. *)
Fixpoint worker_key (ids : list positive) (actors : list ConfigActors.ActorCell) pid :=
  match ids, actors with
  | p :: ps, a :: rest => if Pos.eq_dec pid p then key a else worker_key ps rest pid
  | _, _ => key default
  end.

Lemma worker_keys ids actors : NoDup ids -> length ids = length actors ->
  map (worker_key ids actors) ids = map key actors.
Proof.
  intro Unique. revert actors. induction Unique as [|p ids Fresh Unique IH]; intros [|a rest] Eq;
    try discriminate Eq; [reflexivity|]. cbn [map worker_key]. destruct (Pos.eq_dec p p); [|contradiction].
  f_equal. rewrite <- (IH rest ltac:(now injection Eq)). apply map_ext_in. intros q InQ.
  destruct (Pos.eq_dec q p); congruence.
Qed.

Definition fork_plan root ids actors records order picked :=
  let actor := worker_key ids actors in
  allocation (root :: ids) (fun pid => if Pos.eq_dec pid root then map Report (map actor order)
    else worker_grant records (actor pid)) picked.

Lemma participant_unique call run ep b k ve rb cfg reaped actors tasks start ids finish :
  launch_history (worker_launch call run ep b k ve rb cfg reaped actors tasks) start ids finish ->
  NoDup (root_pid call :: ids).
Proof.
  intro History. destruct (launch_history_index _ _ _ _ History) as (Unique & Find).
  constructor; [|exact Unique]. intro Here. apply In_nth_error in Here as (n & At).
  destruct (Find _ _ At) as (j & _ & _ & Different & _). contradiction.
Qed.

Theorem fork_stock run start accepted conf records actors tasks root ids order picked :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  Zlength ids = Zlength actors -> NoDup (root :: ids) -> Permutation ids order ->
  Permutation (opening_stock conf records) (balances run start (fork_plan root ids actors records order picked) start).
Proof.
  intros Prefix Size Unique Reaped. inversion Unique as [|? ? Fresh Distinct]; subst.
  rewrite !Zlength_correct in Size. pose proof (worker_keys ids actors Distinct ltac:(lia)) as Keys.
  rewrite (configured_keys _ _ _ _ _ Prefix) in Keys.
  rewrite balances_start. unfold fork_plan. cbn [participants grant flat_map].
  destruct (Pos.eq_dec root root); [|contradiction].
  assert (Workers : flat_map (fun pid => if Pos.eq_dec pid root then map Report (map (worker_key ids actors) order)
                      else worker_grant records (worker_key ids actors pid)) ids =
                    flat_map (worker_grant records) (map (worker_key ids actors) ids)).
  { rewrite !flat_map_concat_map, (map_map _ (worker_grant records) ids). f_equal. apply map_ext_in. intros pid Here.
    destruct (Pos.eq_dec pid root); congruence. }
  rewrite Workers, Keys, worker_grants.
  assert (Orders : Permutation (map Report (team conf producer) ++ map Report (team conf consumer))
                     (map Report (map (worker_key ids actors) order))).
  { rewrite <- map_app, <- Keys. now apply Permutation_map, Permutation_map. }
  eapply Permutation_trans; [|apply Permutation_app_tail; exact Orders].
  unfold opening_stock, lifetime. rewrite !app_assoc, <- (app_assoc _ (map Report (team conf producer)) _).
  apply Permutation_app_tail. rewrite <- (app_assoc _ (plan_rows (Input.plans_for conf Protocol.A records)) _).
  apply Permutation_app_comm.
Qed.

Lemma fork_grant root ids actors records order picked i child :
  Zlength ids = Zlength actors -> NoDup (root :: ids) -> nth_error ids i = Some child ->
  grant (fork_plan root ids actors records order picked) child = worker_grant records (key (Znth (Z.of_nat i) actors)).
Proof.
  intros Size Unique At. inversion Unique as [|? ? Fresh Distinct]; subst.
  rewrite !Zlength_correct in Size. pose proof (worker_keys ids actors Distinct ltac:(lia)) as Keys.
  pose proof (f_equal (fun xs => nth_error xs i) Keys) as E. cbn beta in E. rewrite !nth_error_map, At in E.
  cbn [fork_plan grant]. destruct (Pos.eq_dec child root) as [->|Other];
    [exfalso; apply Fresh; eapply nth_error_In; exact At|].
  destruct (nth_error actors i) as [a|] eqn:Cell; [|discriminate E].
  unfold Znth. rewrite if_false by lia. rewrite Nat2Z.id. erewrite List.nth_error_nth by exact Cell. now injection E as ->.
Qed.

Theorem fork_scan points program call run start finish stop ep b k ve rb cfg reaped actors tasks sid ids conf records order picked :
  let plan := fork_plan (root_pid call) ids actors records order picked in
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  pool_origin call conf records (at_state run start) b sid -> Zlength ids = Zlength actors ->
  launch_history (worker_launch call run ep b k ve rb cfg reaped actors tasks) start ids finish -> Permutation ids order ->
  (forall ep st, current_process (at_state run start) (root_pid call) = Some (process None ep (Running st)) ->
    ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st)) ->
  public_interval program b cfg tasks run start stop -> owner_path program run b cfg sid conf records tasks start stop plan ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan).
Proof.
  intros plan Exec Valid Prefix Origin Size Launch Reaped Inputs Interval Owners.
  pose proof (participant_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Unique.
  pose proof (fork_stock run start _ _ _ _ _ _ _ _ picked Prefix Size Unique Reaped) as Stock.
  destruct (accounted_origin _ _ _ _ _ _ _ _ _ _ _ Valid Origin Inputs Stock) as (Initial & Seed).
  refine (conj Initial (conj Interval (conj Seed (conj (balances_idle _ _ _ _) _)))).
  exact (balanced_owners _ _ _ _ _ _ _ _ _ _ _ _ plan Exec Valid (proj1 Interval) Unique Owners).
Qed.
