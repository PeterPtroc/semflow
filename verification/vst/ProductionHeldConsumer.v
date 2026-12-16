From SemFlow Require Import ProductionTransferCount ProcessMutex.
From SemFlow Require Import ProductionCommitSpan.
From SemFlow Require Import ProductionMutation.
From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply ClightControl.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConsumerHistory ProductionConsumerLoop ProductionConsumerRecord
  ProductionConsumerStart ProductionControl ProductionCritical ProductionExecution ProductionHeldEvent ProductionHeldLoop
  ProductionHeldRow ProductionIntervalPool ProductionMutexInterval ProductionParent ProductionPrivateSteps ProductionPublicImage
  ProductionHeldEntry ProductionPublicStack ProductionQueueReplay ProductionReap ProductionRoleEntry ProductionRoleHead ProductionRound ProductionSemop ProductionSpawn
  ProductionTraceCall ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole SysV WorkerClight.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight MainForkReturn Observation
  ProductionComposition ProductionDiagnostics ProductionTraceBudget ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation key := ConfigActors.actor_key.
Local Notation initial a := (ProductionTraceBudget.FirstGet (key a)).

(* The first acquisition is distinguished from every later DONE lock by
   the uninterrupted private prefix from allocation of the consumer cell. *)
Definition initial_get_pool program run allocated stop pid b tasks conf records a :=
  forall sid first, (allocated < first < stop)%nat -> private_span run pid (S allocated) first ->
    batch_event run first pid sid lock_batch Committed ->
    exists na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i /\
      booked conf records i used (initial a :: pending) q /\ client_interval program b run (S first) stop.

Theorem deadline_held_first_request points program call run n target pid parent ep b base k rb cfg cell x actors tasks conf records :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n <= target)%nat -> private_deadline run pid target ->
  x <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  exists sid first, (n < first <= target)%nat /\ private_span run pid n first /\
    batch_event run first pid sid lock_batch Committed /\
  forall stop, (first < stop)%nat -> private_deadline run pid stop ->
  forall na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i ->
    booked conf records i used (initial a :: pending) q -> client_interval program b run (S first) stop ->
  exists request last, (first < request < last)%nat /\ (last <= stop)%nat /\
    (consumer_row run pid b cfg cell a tasks conf request Observation.RequestGet /\ filing run pid b conf tasks first last request 0 1) /\
    batch_event run last pid sid unlock_batch Committed /\
    section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      booked conf records (i+1) (initial a :: used) pending q /\
      after_commit run pid last (fun next => exists after te,
        consumer_at run pid parent ep b cont rb cfg cell a x actors tasks sid next after te).
Proof.
  intros a cont Linked Exec Healthy Valid Time End Slot Index Size Snapshot At.
  destruct (role_snapshot_frame _ _ _ _ _ _ _ _ false Snapshot (conj eq_refl Slot)) as (sid & P & Frame & Own & _).
  set (R := saved_role ep b rb cfg actors tasks (Some x) sid).
  assert (Fields : event_fields b cfg cell a None R).
  { intros jm (Snap & Read). exact (request_fields _ _ _ _ _ _ _ _ _ cell Snap Slot Read Index Size). }
  destruct (deadline_trace_event points program call run conf records tasks b sid pid parent ep n target base
    (request_cont k rb cfg cell a pid x) rb cfg cell a (Int.repr (Z.pos pid)) None (initial a) Int.zero R Linked Exec Healthy
    Valid ltac:(lia) End I I eq_refl (role_mutex_resources ep b rb cfg actors tasks (Some x) sid false (conj eq_refl Slot)) Fields
    (conj Snapshot (proj2 (proj2 Frame base Own))) At) as (first & B & Before & Lock & Continue).
  exists sid,first. split; [lia|]. split; [exact Before|]. split; [exact Lock|].
  intros stop Strict Done na nb live i used pending q Free Credits Client.
  destruct (Continue stop Strict Done na nb live i used (pending ++ due q) Free Credits Client)
    as (request & recorded & last & Order & Limit & ((dash & Symbol & Na & Nb & (Space & Publish & Write & _) & Row) & File)
      & Unlock & Section & Transfer & Released & Paid & Resume).
  exists request,last. split; [exact Order|]. split; [exact Limit|]. split.
  - split; [|exact File]. exists i,recorded,na,nb. left. split; [reflexivity|]. exists program,dash.
    exact (conj Linked (conj Symbol (conj Space (conj Na (conj Nb (conj Publish (conj Write Row))))))).
  - refine (conj Unlock (conj Section (conj Transfer (conj Released (conj Paid _))))).
    intros limit Bound Fence. destruct (Resume limit Bound Fence) as (t & T & Tail & after & (Snap & Read) & Returned).
    destruct (request_return_path (globalenv program) k rb cfg cell a pid x) as (Regs & Path).
    destruct (deadline_private_guarded_path _ _ _ _ t limit _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy ltac:(lia) Fence
      (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Returned) as (next & N & Span & Head).
    exists next. split; [lia|]. split; [exact (span_join _ _ _ _ _ Tail Span)|].
    exists after,(initial_regs rb cfg cell a pid). exact (conj Regs (conj Snap (conj Read Head))).
Qed.

Theorem held_first_request points program call run n stop pid parent ep b base k rb cfg cell x actors tasks conf records :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n < stop)%nat -> ~ running_at pid (at_state run stop) ->
  x <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  exists sid first, (n < first < stop)%nat /\ private_span run pid n first /\
    batch_event run first pid sid lock_batch Committed /\
  forall na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i ->
    booked conf records i used (initial a :: pending) q -> client_interval program b run (S first) stop ->
  exists request last next after te, (first < request < last)%nat /\ (last < next < stop)%nat /\
    (consumer_row run pid b cfg cell a tasks conf request Observation.RequestGet /\ filing run pid b conf tasks first last request 0 1) /\
    batch_event run last pid sid unlock_batch Committed /\
    consumer_at run pid parent ep b cont rb cfg cell a x actors tasks sid next after te /\
    section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      booked conf records (i+1) (initial a :: used) pending q /\ private_span run pid (S last) next.
Proof.
  intros a cont L E H V T End Slot Index Size Snap At.
  destruct (deadline_held_first_request points program call run n stop pid parent ep b base k rb cfg cell x actors tasks conf records
    L E H V ltac:(lia) (or_introl End) Slot Index Size Snap At) as (sid & first & B & Pre & Lock & Continue).
  assert (first <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Lock)]).
  exists sid,first. split; [lia|]. split; [exact Pre|]. split; [exact Lock|].
  intros na nb live i used pending q Free Credits Client.
  destruct (Continue stop ltac:(lia) (or_introl End) na nb live i used pending q Free Credits Client)
    as (request & last & Order & Limit & Row & Unlock & Section & Transfer & Pool & Paid & Resume).
  assert (last <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Unlock)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (next & N & Span & after & te & Head).
  assert (next <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact (proj2 (proj2 (proj2 Head)))).
  exists request,last,next,after,te. split; [exact Order|]. split; [lia|].
  exact (conj Row (conj Unlock (conj Head (conj Section (conj Transfer (conj Pool (conj Paid Span))))))).
Qed.

Theorem held_consumer_start points program call run allocated n stop pid parent ep b base k rb cfg cell x actors tasks conf records :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (allocated < n < stop)%nat -> ~ running_at pid (at_state run stop) ->
  x <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> private_span run pid (S allocated) n ->
  initial_get_pool program run allocated stop pid b tasks conf records a ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  exists sid first request last next after te, (n < first < request)%nat /\ (request < last < next)%nat /\ (next < stop)%nat /\
    batch_event run first pid sid lock_batch Committed /\ (consumer_row run pid b cfg cell a tasks conf request Observation.RequestGet /\ filing run pid b conf tasks first last request 0 1) /\
    batch_event run last pid sid unlock_batch Committed /\
    consumer_at run pid parent ep b cont rb cfg cell a x actors tasks sid next after te /\
    transfers run pid next = transfers run pid (S allocated) /\
    exists na nb live i used pending q, section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      booked conf records (i+1) (initial a :: used) pending q /\ private_span run pid (S last) next.
Proof.
  intros a cont Linked Exec Healthy Valid Time End Slot Index Size Prefix Pool Snapshot At.
  destruct (held_first_request points program call run n stop pid parent ep b base k rb cfg cell x actors tasks conf records
    Linked Exec Healthy Valid (proj2 Time) End Slot Index Size Snapshot At) as (sid & first & B & Before & Lock & Continue).
  destruct (Pool sid first ltac:(lia) (span_join _ _ _ _ _ Prefix Before) Lock)
    as (na & nb & live & i & used & pending & q & Free & Credits & Client).
  destruct (Continue na nb live i used pending q Free Credits Client)
    as (request & last & next & after & te & Order & Limit & Row & Unlock & Head & Tail).
  exists sid,first,request,last,next,after,te. split; [lia|]. split; [lia|]. split; [lia|].
  refine (conj Lock (conj Row (conj Unlock (conj Head (conj _ _))))).
  2: { exists na,nb,live,i,used,pending,q. exact Tail. }
  destruct Tail as (Round & _ & _ & _ & After).
  rewrite (transfer_private _ _ (S last) next ltac:(lia) After),
    (transfer_held _ _ _ _ _ _ _ (proj1 Round) AcquireLock Lock (proj1 (proj2 Round)) Unlock),
    (transfer_private _ _ n first ltac:(lia) Before), (transfer_private _ _ (S allocated) n ltac:(lia) Prefix).
  apply Nat.add_0_r.
Qed.

Definition consumer_acquisitions program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records :=
  let a := Znth cell actors in let parent := Some (root_pid call) in
  (exists origin bytes common, (origin <= forked)%nat /\
    projected_state (public_pool program b cfg tasks) b bytes b common (at_state run origin) /\
    public_interval program b cfg tasks run origin stop) /\
  forall te allocated x stack, spawn_registers te rb cfg reaped cell -> (forked < allocated < stop)%nat ->
    no_commit run child (S forked) (S allocated) -> action_at run allocated = Some (KernelEvent (ProcessAction child CStep)) ->
    at_control child parent ep b (m_dry stack)
      (role_entry (MainForkReturn.worker_cont k ve te) rb cfg cell (start a) child (Some x)) (at_state run (S allocated)) ->
    initial_get_pool program run allocated stop child b tasks conf records a /\
    forall sid, exists R, get_entry_pool program run forked stop child b cfg tasks sid conf records (Input.kind (key a)) R /\
    work_entry run forked stop child b tasks sid conf records R.

Theorem held_consumer_run points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> WorkerActorResources.actor_is_producer (Znth cell actors) = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  consumer_acquisitions program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records ->
  consumer_post (transfers run child) 1%nat call run ep records (Znth cell actors) child forked stop
    (located_row run child b conf tasks records forked (consumer_row run child b cfg cell (Znth cell actors) tasks conf)).
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Consumer Launch Before Reap Shared.
  eapply dispatched_consumer_history; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
    exact Cfg|exact Text|exact Index|exact Size|exact Consumer|exact Launch|exact Before|exact Reap|exact (transfer_quiet run child)|].
  cbv beta iota zeta delta [consumer_dispatch]. intros te dispatch base Time Early Regs Saved At.
  set (a := Znth cell actors) in *. set (parent := Some (root_pid call)) in *. set (cont := MainForkReturn.worker_cont k ve te) in *.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  destruct Saved as (Live & eb & eo & sem & header & producers & status & children & cells &
    Ptr & Err & Align & Table & Config & Private & Owned).
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Config Private) as Outside.
  destruct (bounded_consumer_allocation _ _ _ _ dispatch stop _ _ _ _ _ cont rb cfg cell (start a) _
    Linked Exec Healthy ltac:(lia) End Live Outside Owned At)
    as (j & x & J & Bound & Slot & Fresh & Allocate & Action & stack & Entry & Frame & Preserve).
  assert (Snapshot : role_snapshot ep b rb cfg actors tasks (Some x) stack).
  { split; [exact (Preserve Live)|]. exists eb,eo,sem,header,producers,status,children,cells.
    exact (conj Ptr (conj Err (conj Align (conj Table (conj Config (conj Private Frame)))))). }
  destruct Shared as ((origin & bytes & common & Start & State & Interval) & Shared).
  pose proof (public_slot_private points program call run origin j b cfg tasks bytes common child x Linked Exec ltac:(lia)
    State (public_slice _ _ _ _ _ _ _ origin j Interval ltac:(lia) ltac:(lia)) Fresh) as Hidden.
  destruct (Shared te j x stack Regs ltac:(lia) (quiet_join _ _ _ _ _ Early Allocate) Action Entry) as (Initial & Calls).
  pose proof (role_field_loads _ _ _ _ _ _ _ _ cell Snapshot Index Size) as Fields.
  destruct (bounded_private_guarded_path _ _ _ _ (S j) stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (role_fields_refresh _ _ _ _ _ Cfg Fields) (consumer_request_path _ cont rb cfg cell a child x Linked) Entry)
    as (t & T & Span & Log).
  destruct (held_consumer_start points program call run j t stop child parent ep b stack cont rb cfg cell x actors tasks
    conf records Linked Exec Healthy Valid ltac:(lia) End Slot Index Size Span Initial Snapshot Log)
    as (sid & lock & request & unlock & n & released & regs & Lock & Unlock & N & Acquired & (Row & File) & Released & Head & Count & _).
  exists x,sid,lock,request,unlock,n,released,regs. split; [lia|].
  refine (conj Unlock (conj N (conj Acquired (conj (conj Row (conj _ I)) (conj Released (conj Head _)))))).
  { eapply filed_one; [| |exact File]; lia. }
  split; [rewrite Count; exact (transfer_quiet run child (S forked) (S j) ltac:(lia) (quiet_join _ _ _ _ _ Early Allocate))|].
  destruct (Calls sid) as (R & Get & Resume).
  eapply held_consumer_segment; [exact Linked|exact Exec|exact Healthy|exact Valid|exact End|exact I|exact Slot|
    exact Hidden|exact Index|exact Size|exact (proj2 (parsed_delays_in_range _ _ _ _ _ _ Prefix Index))|
    exact Get|exact Resume].
Qed.
