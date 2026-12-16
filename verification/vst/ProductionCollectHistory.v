From SemFlow Require Import ProductionActionSpan.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainReapTable ProcessCore ProcessSleep ProductionCollectCounts
  ProductionCollectDispatch ProductionCollectFinish ProductionCollectLoop ProductionCollectResume ProductionCollectRun
  ProductionCollectStart ProductionExecution ProductionInitialPool ProductionReapSlots ProductionSpawn.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainIpcReturn ProductionComposition
  ProductionDiagnostics ProductionMainRead ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.

Section History.
Context (call : Invocation) (run : ConcreteRun) (c : Collector) (ids : list positive)
  (actors : list ConfigActors.ActorCell) (launch : Z -> positive -> nat -> Prop) (start finish : nat)
  (payload : list (option positive) -> mpred) (reported : Z -> positive -> nat -> nat -> Prop)
  (closed : bool -> nat -> nat -> Prop) (replay : Z -> positive -> nat -> nat -> Prop).

Definition observed_child n last child := exists i forked j u t s,
  0 <= i < Zlength actors /\ nth_error ids (Z.to_nat i) = Some child /\
  (start <= forked < finish)%nat /\ launch i child forked /\ collect_events call run n j u t child /\
  (t <= s <= last)%nat /\ reported i child t s /\ replay i child forked j.

Definition observed_close n last bit := exists i child j u t s r w,
  0 <= i < Zlength actors /\ nth_error ids (Z.to_nat i) = Some child /\
  role (Znth i actors) = true /\ actor_bit (Znth i actors) = bit /\ collect_events call run n j u t child /\
  (t <= s <= r)%nat /\ reported i child t s /\ (r <= w <= last)%nat /\ closed bit r w.

(* Each close is witnessed by the REAP of the last producer in that lane,
   even when the kernel returns children in a different order than fork. *)
Theorem collection_history slots n order final last :
  Zlength ids = Zlength actors -> tracks_forks ids slots ->
  collection call run c launch start finish payload
    (fun table i child forked j t v => call_history call run actors reported closed table i child forked j t v /\
      replay i child forked j) slots n order final last ->
  (n <= last)%nat /\ (forall child, In child order -> observed_child n last child) /\
  (forall bit, 0 < live_count actors slots bit -> observed_close n last bit).
Proof.
  intros Size Tracked Trace. revert Tracked.
  induction Trace as [slots n Empty Head|slots n j u t v i child forked rest final last Range Entry Time Launch Events Gap
    Site Later Effect Tail IH]; intro Tracked.
  - split; [lia|]. split; [intros child Member; contradiction|]. intros bit Positive.
    pose proof (live_count_bounds actors slots bit). rewrite Empty, Zlength_nil in *. lia.
  - destruct (cleared_slots _ _ _ _ Tracked Range Entry) as (Kept & _).
    destruct (IH Kept) as (End & Children & Closed).
    destruct Tracked as (Length & _ & _ & Lookup). specialize (Lookup i child Range Entry).
    destruct Effect as ((s & Window & Row & Close) & Replay).
    assert (Le : (n <= v)%nat) by (destruct Events as (A & B & _); lia).
    assert (Earlier : forall j' u' t' child', collect_events call run v j' u' t' child' ->
      collect_events call run n j' u' t' child').
    { intros j' u' t' child' (A & B). split; [lia|exact B]. }
    split; [lia|]. split.
    + intros p [<-|Member].
      * exists i, forked, j, u, t, s. refine (conj _ (conj Lookup (conj Time (conj Launch (conj Events
          (conj _ (conj Row Replay))))))); lia.
      * destruct (Children p Member) as (z & f & j' & u' & t' & s' & R & At & T & L & E & More).
        exists z, f, j', u', t', s'. exact (conj R (conj At (conj T (conj L (conj (Earlier _ _ _ _ E) More))))).
    + intros bit Positive. destruct (Z_lt_dec 0 (live_count actors (upd_Znth i slots None) bit)) as [More|Zero].
      * destruct (Closed bit More) as (z & p & j' & u' & t' & s' & r & w & R & At & Role & Lane & E & Rest).
        exists z, p, j', u', t', s', r, w. exact (conj R (conj At (conj Role (conj Lane (conj (Earlier _ _ _ _ E) Rest))))).
      * pose proof (live_count_clear actors slots i child bit ltac:(lia) Range Entry) as Count.
        pose proof (live_count_bounds actors (upd_Znth i slots None) bit).
        destruct (andb (role (Znth i actors)) (Bool.eqb (actor_bit (Znth i actors)) bit)) eqn:Chosen; [|lia].
        apply andb_true_iff in Chosen as [Role Lane]. pose proof (proj1 (Bool.eqb_true_iff _ _) Lane) as Same. subst bit.
        destruct Close as [[NotLast _]|[_ (r & w & Interval & Before & _ & Done & _)]].
        { exfalso. apply NotLast. split; [exact Role|lia]. }
        exists i, child, j, u, t, s, r, w. refine (conj _ (conj Lookup (conj Role (conj eq_refl (conj Events
          (conj _ (conj Row (conj _ Done)))))))); lia.
Qed.
End History.

Theorem fair_collect_history points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n le regs fd sid actors tasks ids,
    let b := shared_addr c in let launch := collector_launch call run c actors tasks in
    let replay := collected_worker program call run c start conf records actors tasks in
    let payload := live_payload c sid conf actors tasks in
    caller c = MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program (config_addr c) tasks (pid_addr c) (counts_addr c) (status_addr c) /\
      ProductionSpawn.root_entry call run start (shared_addr c) (caller c) (collector_env c) le
        (run_addr c) (config_addr c) (flag_addr c) fd tasks) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    collector_private c /\ run_addr c <> b /\ counts_addr c <> b /\ flag_addr c <> b /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    launch_origin program call conf records (at_state run start) b sid (config_addr c) tasks /\
    initial_pool conf records tasks (at_state run start) b sid /\
    4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ tracks_forks ids (map Some ids) /\
    launch_history launch start ids finish /\ (finish <= n)%nat /\ launch_projection run (root_pid call) start finish n ids /\
    collect_boundary call run c (map Some ids) (collector_data c sid conf actors tasks (initial_counts conf)) n /\
    forall reported closed (inv : loop_guard), inv (map Some ids) n -> call_guard call run c ids reported closed inv ->
      report_call_contract call run c ids payload reported inv -> close_call_contract call run c ids actors payload closed inv ->
      exists order final last mark release,
        collection call run c launch start finish payload
          (fun table i child forked j t v => call_history call run actors reported closed table i child forked j t v /\
            replay i child forked j) (map Some ids) n order final last /\
        Permutation ids order /\ tracks_forks ids final /\ outstanding final = [] /\
        (forall child, In child ids -> observed_child call run ids actors launch start finish reported replay n last child) /\
        (forall bit, observed_close call run ids actors reported closed n last bit) /\
        (n <= last <= mark)%nat /\ (mark < release)%nat /\
        action_at run mark = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        action_at run release = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        children_returned call run c sid conf actors tasks (S release).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collect_run _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & le & regs & fd & sid & actors & tasks & ids & Caller & Fd & Result & Prefix & Private &
        Run & Prod & Flag & Text & Unique & Origin & Pool & Bounds & Size & Tracks & History & Later & Quiet & Head & First & Loop).
  exists c, start, finish, n, le, regs, fd, sid, actors, tasks, ids. cbn zeta.
  refine (conj Caller (conj Fd (conj Result (conj Prefix (conj Private (conj Run (conj Prod (conj Flag
    (conj Text (conj Unique (conj Origin (conj Pool (conj Bounds (conj Size (conj Tracks (conj History (conj Later (conj Quiet (conj Head _))))))))))))))))))).
  intros reported closed inv Seed Guard Report Close.
  pose proof (fair_collect_resume points program call run c sid conf actors tasks ids (collector_launch call run c actors tasks)
    start finish reported closed inv Linked Exec (proj1 Allowed) Healthy Private Run Prod Flag Text Size (proj2 Bounds) Guard Report Close)
    as Resume.
  destruct (Loop (live_counts actors) (call_history call run actors reported closed) inv (initial_live_counts _ _ _ _ _ _ Prefix Size) Seed (proj1 Guard) Resume)
    as (order & final & last & mark & release & Trace & Perm & Tracked & Empty & Done).
  destruct (collection_history call run c ids actors _ start finish _ reported closed _ _ n order final last Size Tracks Trace)
    as (_ & All & Closed).
  exists order, final, last, mark, release. refine (conj Trace (conj Perm (conj Tracked (conj Empty (conj _ (conj _ Done)))))).
  - intros child Member. apply All. eapply Permutation_in; eassumption.
  - intro bit. apply Closed. rewrite (initial_live_count _ _ _ _ _ _ _ Prefix Size).
    destruct (Input.valid_input_bounds _ _ _ Valid) as (_ & A & B & _). destruct bit; lia.
Qed.
