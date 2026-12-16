From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionBalances ProductionBufferAppend
  ProductionBufferRemove ProductionCommitSpan ProductionConsumerBegin ProductionConsumerLoop ProductionControl
  ProductionCritical ProductionExecution ProductionGetLabels ProductionHeldClose ProductionHeldEntry ProductionHeldLoop
  ProductionMutexInterval ProductionOwnerInduction ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionQueueReplay ProductionRound ProductionSemop ProductionTraceBudget ProductionTraceFields ProductionWorkerBound SysV.
From SemFlow Require ConfigActors Input Observation ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).

(* The resume path owns the private task but has not yet imported the
   shared image at its next lock. Instantiate it only at that lock. *)
Definition work_phase program run conf records tasks b sid pid parent ep lock stop k rb cfg cell actors x job :=
  forall na nb live i used pending q, free_pool conf tasks (at_state run lock) b sid na nb live i ->
    booked conf records i used (DoneRow job :: Again job :: pending) q -> client_interval program b run (S lock) stop ->
    exists last next after regs, (lock < last < next)%nat /\ (next < stop)%nat /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks lock last na nb live i na nb live (i+2) /\
      public_transfer program b cfg tasks run lock (S last) /\ private_span run pid (S last) next /\
      consumer_at run pid parent ep b k rb cfg cell (Znth cell actors) x actors tasks sid next after regs.

Theorem work_owner program run conf records tasks b sid pid parent ep lock stop k rb cfg cell actors x job
    start horizon plan na nb live i q paid :
  (start <= lock < stop)%nat -> (stop <= horizon)%nat -> In pid (participants plan) ->
  balance run start plan pid lock = [DoneRow job; Again job] ->
  work_phase program run conf records tasks b sid pid parent ep lock stop k rb cfg cell actors x job ->
  free_pool conf tasks (at_state run lock) b sid na nb live i -> public_at program b cfg tasks run lock ->
  public_interval program b cfg tasks run lock stop -> represents conf tasks live q ->
  booked conf records i paid (balances run start plan lock) q ->
  owner_result program run b cfg sid conf tasks start horizon plan lock pid na nb live i q.
Proof.
  intros Time Bound Member Ready Work Free Public Interval Rep Book.
  destruct (balance_available _ _ _ _ _ _ Member Ready) as (rest & Move).
  destruct (Work na nb live i paid rest q Free (rebook _ _ _ _ _ _ _ Book Move)
    ltac:(intros j e B; apply (proj1 Interval); lia))
    as (last & next & after & regs & T & N & Release & Section & Project & _).
  right. exists last,unlock_batch,na,nb,live,(i+2),q. split; [lia|].
  refine (conj Member (conj Release (conj Section (conj _ (conj Rep _))))).
  - apply Project; [eapply public_slice; [exact Interval|lia|lia]|exact Public].
  - rewrite Ready. apply settled_work.
Qed.

Theorem deadline_get_owner points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x q paid start horizon plan :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < t <= stop)%nat -> (stop <= horizon)%nat ->
  private_deadline run pid stop ->
  (forall j, (first < j <= stop)%nat -> running_at pid (at_state run j) ->
    (j < horizon)%nat /\ public_interval program b cfg tasks run first (S j)) ->
  is_call_cont k -> x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  In pid (participants plan) -> balance run start plan pid first = [] ->
  get_labels run b sid conf records tasks horizon (taken_at plan) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> public_at program b cfg tasks run first ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i paid (balances run start plan first) q ->
  owner_result program run b cfg sid conf tasks start horizon plan first pid na nb live i q.
Proof.
  intros a typ side Linked Exec Healthy Valid Time Bound End Through Caller Apart Private Index Size Range Begin Span Reserved
    Member Ready Labels Free (bytes & common & State) Interval Rep Book.
  right. destruct (Z.eq_dec (lane_count side na nb) 0) as [Empty|Nonempty].
  - destruct (deadline_held_empty_get points program call run conf tasks b sid pid parent ep first t stop na nb live i
      base k te rb cfg cell a actors x bytes common Linked Exec Healthy Time End Caller Apart Begin Span Reserved
      Free State Interval Empty) as (last & Later & Unlock & Section & _ & Project & _).
    destruct (Through last ltac:(lia) (deadline_action_running _ _ _ _ _ _ _ Exec (proj1 Unlock))) as (Limit & Window).
    exists last,unlock_batch,na,nb,live,i,q. split; [lia|].
    refine (conj Member (conj Unlock (conj Section (conj _ (conj Rep _))))).
    + exists bytes,common. exact (Project Window).
    + rewrite Ready. apply settled_empty.
  - assert (Positive : 0 < lane_count side na nb).
    { destruct (proj2 (proj2 Free)) as (raw & old & m & v & Map & Import & _).
      destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as ((((( _ & A & B & _) & _) & _) & _) & _).
      unfold lane_count in *. destruct side; lia. }
    destruct (deadline_held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t stop na nb live i
      base k te rb cfg cell actors x bytes common q paid _ Linked Exec Healthy Valid Time End Private Index Size Range
      Begin Span Reserved Free State Interval Rep Book Positive)
      as (job & tail & out & get & last & G & L & _ & Row & Release & Head & Image & _ & Take & Public & _).
    destruct (Through last ltac:(lia) (deadline_action_running _ _ _ _ _ _ _ Exec (proj1 Release))) as (Limit & Window).
    exists last,(finish_get_batch typ),(reduced na side false),(reduced nb side true),out,(i+1),(Observation.replace typ q tail).
    split; [lia|]. refine (conj Member (conj Release (conj Take (conj (Public Window) (conj Image _))))).
    rewrite Ready. refine (label_settlement _ _ _ run b sid conf records tasks horizon plan first pid typ na nb live i q paid _
      last job tail Labels ltac:(lia) Begin (proj1 (proj2 Take)) Release Free Rep Book Head _).
    exists get, cell, a. exact (conj G (proj1 Row)).
Qed.

Theorem get_owner points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x q paid start horizon plan :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < t < stop)%nat -> (stop <= horizon)%nat ->
  ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  In pid (participants plan) -> balance run start plan pid first = [] ->
  get_labels run b sid conf records tasks horizon (taken_at plan) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> public_at program b cfg tasks run first ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i paid (balances run start plan first) q ->
  owner_result program run b cfg sid conf tasks start horizon plan first pid na nb live i q.
Proof.
  intros a typ side L E H V T B End C X P I S R A G D M Ready Labels Free Public Interval Rep Book.
  refine (deadline_get_owner points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x q paid start horizon plan L E H V ltac:(lia) B (or_introl End) _ C X P I S R A G D
    M Ready Labels Free Public Interval Rep Book).
  intros j J Running. assert (j <> stop) by (intro Eq; subst j; contradiction).
  split; [lia|eapply public_slice; [exact Interval|lia|lia]].
Qed.
