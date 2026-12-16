From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessMutex ProductionCollectBack
  ProductionCollectDispatch ProductionCollectLoop ProductionCollectResume ProductionCommitSpan ProductionCritical ProductionExecution
  ProductionFairEvent ProductionFairSemop ProductionHeldEntry ProductionHeldRow ProductionParentFrame ProductionParentOwners
  ProductionPrivateSteps ProductionReapReport ProductionReapSlots ProductionReportFrame ProductionRound ProductionSemop
  ProductionTimedFrame ProductionTraceBudget ProductionTraceReserve SysV.
From SemFlow Require ConfigActors ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink SharedInit.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma parent_surround program run pid b cfg sid conf records tasks t first last u keys :
  let chain := parent_chain program run pid b cfg sid conf records tasks in
  (t <= first)%nat -> private_span run pid t first -> (last < u)%nat -> private_span run pid (S last) u ->
  chain first (S last) keys -> chain t u keys.
Proof.
  intros chain Pre Wait Post Tail Body.
  eapply ProductionParentOwners.parent_join with (t:=first) (left:=[]) (right:=keys).
  - apply parent_gap; [exact Pre|now apply quiet_private].
  - rewrite <- (app_nil_r keys). eapply ProductionParentOwners.parent_join; [exact Body|].
    apply parent_gap; [lia|now apply quiet_private].
Qed.

Section Report.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell).
Let pid := root_pid call.
Let b := shared_addr c.
Let payload := live_payload c sid conf actors tasks.

(* The image is needed at the actual commit only. Before that point peers
   may change both the queue and the available trace credits. *)
Definition parent_admission t (credit : Z -> Prop) :=
  attached_backing (at_state run t) b SharedInit.shared_size /\ private_set run pid t sid /\
  forall first, (t < first)%nat -> private_span run pid t first -> batch_event run first pid sid lock_batch Committed ->
    while_held program b run pid first /\ exists na nb live index,
      free_pool conf tasks (at_state run first) b sid na nb live index /\ credit index.

Definition report_admission (inv : loop_guard) := forall slots i child te jm t,
  inv slots t ->
  tracks_forks ids slots -> 0 <= i < Zlength slots -> Znth i slots = Some child ->
  PTree.get _index te = Some (counter i) -> PTree.get _pid__1 te = Some (pid_result child) ->
  back_site call run c (upd_Znth i slots None) (payload slots) te jm (report_control (caller c) (pid_addr c)
    (counts_addr c) (status_addr c) te (run_addr c) (config_addr c) i child) t ->
  parent_admission t (fun index => exists used pending,
    reserve conf records index used (Report (ConfigActors.actor_key (Znth i actors)) :: pending)).

Definition reported_chain i child t u :=
  parent_chain program run pid b (config_addr c) sid conf records tasks t u [ConfigActors.actor_key (Znth i actors)] /\
  parent_actions run pid t u /\ exists event recorded index na nb, (t < event < u)%nat /\
    (held_slot program run event pid b (config_addr c) i (Znth i actors) tasks index recorded None
      (Int.repr (Z.pos child)) (Report (ConfigActors.actor_key (Znth i actors))) Int.zero na nb /\
      filed run pid b conf tasks t event (Observation.Reaped 0)) /\
    exists first last, (t < first < event /\ event < last < u)%nat /\
      private_span run pid t first /\ batch_event run first pid sid lock_batch Committed /\
      ProductionPermitInterval.permit_interval run (Some pid) (S first) last /\
      batch_event run last pid sid unlock_batch Committed /\ private_span run pid (S last) u.

Theorem fair_report_contract points inv :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> collector_private c ->
  Zlength ids = Zlength actors -> Zlength actors <= 32 -> report_admission inv ->
  report_call_contract call run c ids payload reported_chain inv.
Proof.
  intros Linked Exec Allowed Healthy Valid Private Size Bound Admit slots i child te jm t next Prior Tracked Index Cell Id Pid Site.
  destruct (Admit slots i child te jm t Prior Tracked Index Cell Id Pid Site) as (Attached & Sets & Enter).
  destruct Site as (Ledger & Regs & Outside & Own & At).
  assert (Range : 0 <= i < Zlength actors) by (pose proof (proj1 Tracked); lia).
  set (a := Znth i actors). set (R := saved_collector c next (payload slots)).
  assert (Start : R jm) by (split; [eapply attached_control_valid; [exact Attached|exact At]|exact Own]).
  unfold collector_at in At. rewrite (report_entry c te i child (ConfigActors.actor_key a)) in At.
  destruct (fair_trace_event points program call run conf records tasks b sid (errno_addr c) (errno_offset c) t jm
    (report_cont c te i) (run_addr c) (config_addr c) i a (Int.repr (Z.pos child)) None (Report (ConfigActors.actor_key a))
    Int.zero R Linked Exec Allowed Healthy Valid Sets (proj2 (proj2 (proj2 (proj2 Private)))) I I
    ltac:(reflexivity) (collector_mutex_resources c next sid conf actors tasks _ Private Outside)
    (collector_event_fields c next sid conf actors tasks _ i Private Outside Range Bound) Start At)
    as (first & Time & Wait & Lock & Replay).
  destruct (Enter first Time Wait Lock) as (Clients & na & nb & live & index & Free & used & pending & Credit).
  destruct (Replay na nb live index used pending Free Credit Clients)
    as (event & recorded & last & u & after & Times & End & (Slot & File) & Release & Quiet & _ & _ & _ & _ & Tail & Actions & Saved & Returned).
  exists u,after. split; [lia|]. split.
  - split; [|split; [exact Actions|]; exists event,recorded,index,na,nb; split; [lia|split; [exact (conj Slot (filed_one _ _ _ _ _ t event _ first last ltac:(lia) ltac:(lia) File))|]];
      exists first,last; split; [lia|exact (conj Wait (conj Lock (conj Quiet (conj Release Tail))))]].
    eapply parent_surround with (first:=first) (last:=last); [lia|exact Wait|lia|exact Tail|].
    eapply parent_report; [lia|exact Lock|exact Quiet|exact Release|].
    intros x y q j spent rest Pool Credits.
    destruct (Replay x y q j spent rest Pool Credits Clients)
      as (e & row & other & v & final & Bounds & _ & _ & Unlock & Held & Section & Transfer & _).
    pose proof (release_time_unique run pid first last other sid _ _ ltac:(lia) Quiet Release ltac:(lia) Held Unlock) as Eq.
    subst other. exact (conj Section Transfer).
  - split; [eapply ledger_parent_actions; [exact Exec| |exact Actions|exact Ledger]; lia|].
    exact (conj Regs (conj Outside (conj (proj2 Saved) Returned))).
Qed.
End Report.
