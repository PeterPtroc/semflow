From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import BufferCheckExecution ProcessCore ProcessSequential ProcessSleep ProductionActionSpan ProductionCommitSpan ProductionBufferAppend
  ProductionBufferScan ProductionConsumerBegin ProductionConsumerClose ProductionConsumerFrame ProductionConsumerHistory
  ProductionConsumerLog ProductionConsumerLoop ProductionConsumerRecord ProductionConsumerStart ProductionConsumerWork
  ProductionExecution ProductionGetReturn ProductionLockedView ProductionRoleHead ProductionSemop ProductionSpawn
  ProductionTraceFields ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole SysV WorkerClight.
From SemFlow Require Buffer ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight MainForkReturn
  ProductionComposition ProductionDiagnostics ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation side a := (lane_bit (lane a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).

(* The batch is already committed. Only a closed lane can be empty here.
   Every queue element carries the identity of its original parsed task. *)
Definition consumer_buffer_invariant run stop pid parent ep b k rb cfg i actors tasks x sid conf :=
  let a := Znth i actors in forall begin t base te, (begin < t < stop)%nat ->
    batch_event run begin pid sid (begin_get_batch (lane a)) Committed ->
    get_reserved run pid parent ep b k rb cfg i a x actors tasks sid t base te ->
    protected_view run pid t stop /\ exists bytes synced cap na nb live,
      visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\
      import_shared (Some (shared_view b bytes)) (m_dry base) = Some synced /\ 784 <= Z.of_nat (length bytes) /\
      Buffer.buffer_ok cap na nb live /\ buffer_words synced b cap na nb /\ live_image synced b live /\
      Forall (fun j => exists job, task_origin conf tasks j job) live /\
      (lane_count (side a) na nb = 0 -> closed_load b a synced).

Theorem bounded_consumer_segment points program call run stop pid parent ep b k rb cfg i actors tasks x sid conf :
  let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work a <= 3000 -> work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid ->
  consumer_buffer_invariant run stop pid parent ep b k rb cfg i actors tasks x sid conf ->
  get_segment run stop pid parent ep b k rb cfg i a x actors tasks sid (consumer_row run pid b cfg i a tasks conf).
Proof.
  intros a Linked Exec Healthy End Caller Apart Index Size Range Guard BufferInv n jm regs Time Head.
  destruct (bounded_consumer_begin _ _ _ _ n stop _ _ _ _ jm k regs _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Apart Head)
    as (begin & t & base & te & Order & T & Event & _ & Span & Reserved).
  exists begin. refine (conj _ (conj Event _)); [lia|].
  destruct (BufferInv begin t base te ltac:(lia) Event Reserved)
    as (Stable & bytes & synced & cap & na & nb & live & Map & Import & Length & Ok & Words & Slots & Origins & Closed).
  fold a in Closed. destruct (Z.eq_dec (lane_count (side a) na nb) 0) as [Empty|Nonempty].
  - left. destruct (bounded_consumer_close _ _ _ _ t stop _ _ _ _ base k x te _ _ _ _ _ _ _ bytes synced cap na nb
      Linked Exec Healthy ltac:(lia) End Caller Apart Reserved Stable Map Import (Closed Empty) (proj1 Ok) Words Empty)
      as (unlock & finish & dry & Later & Bound & Release & (u & Window & Local & _ & Tail) & _ & Return).
    exists unlock, finish, dry. split; [lia|]. refine (conj Bound (conj Release (conj _ (conj eq_refl Return)))).
    eapply quiet_join; [exact (quiet_private _ _ _ _ Span)|]. eapply quiet_join with (t:=u); [|exact (quiet_private _ _ _ _ Tail)].
    intros j batch SpanRange Act. pose proof (proj1 (Local j _ SpanRange Act eq_refl)) as Bad. discriminate Bad.
  - right. assert (Pos : 0 < lane_count (side a) na nb).
    { destruct (proj1 Ok) as (_ & A & B & _). unfold lane_count in *. destruct (side a); lia. }
    destruct Reserved as (Regs & Snapshot & Load & At).
    destruct (split_consumer_frame _ _ _ _ i _ _ _ _ _ Snapshot Load Index Size) as (P & Frame & Own).
    destruct (bounded_get_return _ _ _ _ t stop _ _ _ _ base k x te a bytes synced cap na nb live P
      Linked Exec Healthy T End Stable Apart (proj1 (proj1 Frame)) Own At Map Import Length Ok Words Slots Pos)
      as (u & r & written & next & after & U & _ & _ & _ & _ & _ & (First & _) & Valid & Task & Return).
    destruct First as (InRange & Kind & _).
    destruct (proj1 (Forall_Znth _ _) Origins r InRange) as (job & Origin).
    assert (Lane : lane a = Input.task_kind job).
    { destruct Origin as (? & _ & _ & Item). rewrite Item in Kind. cbn [Buffer.item_b] in Kind.
      destruct (lane a), (Input.task_kind job); congruence || discriminate. }
    exists job. pose proof (bounded_consumer_work _ _ _ _ begin u stop _ _ _ _ written k te _ _ _ _ _ _ _ _ _ _ _
      Linked Exec Healthy ltac:(lia) End Apart Index Size Range Guard Origin Lane Frame Regs Valid Task Return) as Work.
    destruct Work as (get & na' & nb' & release & lock & done & request & unlock & k' & after' & regs' & Round & Limit & Next).
    do 11 eexists. exact (conj Round (conj Limit (conj eq_refl Next))).
Qed.

Definition consumer_invariants call run ep b k ve rb cfg reaped actors tasks i child stop conf :=
  let a := Znth i actors in let parent := Some (root_pid call) in
  forall te x, spawn_registers te rb cfg reaped i -> x <> b ->
    let cont := MainForkReturn.worker_cont k ve te in
    request_invariant run stop child parent ep b cont rb cfg i actors tasks x /\
    forall sid, work_guard_invariant run stop child parent ep b rb cfg i actors tasks x sid /\
      consumer_buffer_invariant run stop child parent ep b
        (role_cont cont rb cfg i (WorkerActorResources.actor_start a) child false) rb cfg i actors tasks x sid conf.

Theorem bounded_consumer_run points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> WorkerActorResources.actor_is_producer (Znth i actors) = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  consumer_invariants call run ep b k ve rb cfg reaped actors tasks i child stop conf ->
  finished_consumer call run ep records (Znth i actors) child forked stop (consumer_row run child b cfg i (Znth i actors) tasks conf).
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Consumer Launch Before Reap Shared.
  eapply launched_consumer_history; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|exact Cfg|
    exact Text|exact Index|exact Size|exact Consumer|exact Launch|exact Before|exact Reap|].
  intros te x Regs Apart. destruct (Shared te x Regs Apart) as (Request & Calls). split; [exact Request|].
  intro sid. destruct (Calls sid) as (Guard & BufferInv).
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  pose proof (proj2 (parsed_delays_in_range _ _ _ _ _ _ Prefix Index)) as Range.
  eapply bounded_consumer_segment; [exact Linked|exact Exec|exact Healthy|exact End|exact I|exact Apart|exact Index|
    exact Size|exact Range|exact Guard|exact BufferInv].
Qed.
