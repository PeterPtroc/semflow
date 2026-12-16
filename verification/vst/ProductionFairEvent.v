From SemFlow Require Import ProductionRowReceipt ProductionFiled.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionConsumerRecord ProductionControl
  ProductionCritical ProductionExecution ProductionFairSemop ProductionHeldCall ProductionHeldEntry ProductionHeldEvent
  ProductionHeldMutex ProductionHeldProgress ProductionHeldRead ProductionHeldRow ProductionLockedView ProductionMutexInterval
  ProductionParentFrame ProductionParentTrace ProductionPermitInterval ProductionPrivateSteps ProductionRound
  ProductionSemop ProductionTraceAcquire ProductionTraceReserve ProductionWorkerDispatch SysV TraceRecordProof.
From SemFlow Require Input ProductionComposition ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition while_held program b run pid first := forall t, (first < t)%nat ->
  permit_interval run (Some pid) (S first) t -> parent_actions run pid (S first) t ->
  client_interval program b run (S first) t.

Lemma held_private_set points program call run first n pid b sid ac conf tasks na nb live i :
  execution program (linux points) call run -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  acquire_batch ac -> batch_event run first pid sid ac Committed -> (first < n)%nat ->
  while_held program b run pid first -> permit_interval run (Some pid) (S first) n ->
  parent_actions run pid (S first) n -> private_set run pid n sid.
Proof.
  intros Exec Free Acquire Begin Time Client Quiet Acts.
  destruct (critical_prefix _ _ _ _ first n _ _ _ _ Exec Time (proj1 Free) (proj1 (proj2 Free)) Acquire Begin
    (Client n Time Quiet Acts) Quiet) as (_ & _ & _ & Live).
  eapply pending_private_set with (b:=b); [exact Exec|exact Live|].
  intros t Later Span j e B. eapply Client with (t:=t); [lia|exact (private_permits _ _ _ _ _ Quiet Span)|
    exact (parent_join _ _ _ _ _ Acts (parent_private _ _ _ _ Span))|lia].
Qed.

Lemma release_time_unique run pid first j k sid rel other :
  (first < j)%nat -> permit_interval run (Some pid) (S first) j -> batch_event run j pid sid rel Committed ->
  (first < k)%nat -> permit_interval run (Some pid) (S first) k -> batch_event run k pid sid other Committed -> j = k.
Proof.
  intros J Left L K Right R. destruct (Nat.lt_trichotomy j k) as [Lt|[Eq|Gt]]; [|exact Eq|]; exfalso.
  - exact (proj2 (permit_owner _ _ _ _ j Right ltac:(lia)) rel (proj1 L)).
  - exact (proj2 (permit_owner _ _ _ _ k Left ltac:(lia)) other (proj1 R)).
Qed.

(* The entry prefix is independent of the queue. Supply its image and
   the unspent credit only at the actual successful lock operation. *)
Theorem fair_trace_event points program call run conf records tasks b sid eb eo n base k rb cfg cell a
    who task token result R :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> private_set run pid n sid -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  is_call_cont k -> public_task_id tasks task -> is_pointer_or_null (task_param task) ->
  mutex_resources ep b rb sid R -> event_fields b cfg cell a task R -> R base ->
  at_control pid None ep b (m_dry base) (event_call k rb cfg cell who task token result) (at_state run n) ->
  exists first, (n < first)%nat /\ private_span run pid n first /\ batch_event run first pid sid lock_batch Committed /\
  forall na nb live i used pending, free_pool conf tasks (at_state run first) b sid na nb live i ->
    reserve conf records i used (token :: pending) -> while_held program b run pid first ->
    exists event recorded last t after, (first < event < last)%nat /\ (last < t)%nat /\
      (held_slot program run event pid b cfg cell a tasks i recorded task who token result na nb /\
       filing run pid b conf tasks first last event 0 1) /\
      batch_event run last pid sid unlock_batch Committed /\ permit_interval run (Some pid) (S first) last /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      reserve conf records (i+1) (token :: used) pending /\ private_span run pid (S last) t /\
      parent_actions run pid n t /\ R after /\
      at_control pid None ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros pid ep Linked Exec Allowed Healthy Valid Sets Align Caller Text Ptr Mutex Fields Start At.
  destruct (fair_trace_lock _ _ _ _ n eb eo b base k rb cfg cell who task token result sid R Linked Exec Allowed
    Healthy Sets Align Ptr Mutex Start At) as (first & v & locked & J & Event & Wait & Back & Updated & Readable & Call).
  exists first. split; [lia|]. split; [exact Wait|]. split; [exact Event|].
  intros na nb live i used pending Free Credits Client.
  assert (Before : permit_interval run (Some pid) (S first) v).
  { eapply private_permits; [|exact Back]. intros j p op B; lia. }
  destruct (held_log_begin points program call run conf tasks b sid pid first v na nb live i Linked Exec Free Event
    ltac:(lia) (Client v ltac:(lia) Before (parent_private _ _ _ _ Back)) Back) as (Quiet & Pre & Stage).
  destruct (Fields locked Updated) as (F & Private & Inputs & Saved).
  set (ev := Int.repr (row_code token)). set (actor := actor_at cfg cell). set (arg := task_param task).
  set (kc := locked_cont k rb ev actor who arg result sid).
  assert (Clients : held_clients program b run pid first v (fun _ => True)).
  { intros u Time _ Local. apply Client; [lia|exact (extend_permits _ _ _ _ _ Quiet Local)|
      exact (ProductionParentFrame.parent_join _ _ _ _ _ (parent_private _ _ _ _ Back) (parent_local _ _ _ _ Local))]. }
  destruct (progress_held_trace_locked points program call run conf records tasks b sid pid None ep first v (fun _ => True)
    na nb live i lock_batch unlock_batch na nb live i locked kc rb cfg cell a who task token result F used pending
    Linked Exec Healthy Valid Credits Text Free AcquireLock Event ltac:(lia) I
    (or_intror (conj eq_refl (conj eq_refl (proj1 Allowed)))) Clients Quiet Stage Private Inputs Readable I Call)
    as (read & event & u & recorded & Times & Limit & _ & _ & Local & Row & Held & (Slot & Flow) & Paid & New & Fresh & Kept & Logged).
  pose proof (ProductionParentFrame.parent_join _ _ _ _ _ (parent_private _ _ _ _ Back) (parent_local _ _ _ _ Local)) as PrefixActions.
  pose proof (held_private_set _ _ _ _ first u _ _ _ _ _ _ _ _ _ _ Exec Free AcquireLock Event ltac:(lia) Client Held PrefixActions) as ReleaseSet.
  destruct (fair_trace_unlock _ _ _ _ u eb eo b recorded k rb (Vint ev) actor (Vint who) arg (Vint result) sid R
    Linked Exec Allowed Healthy ReleaseSet Align Caller Mutex (Saved recorded Fresh Kept) Logged)
    as (last & t & after & Unlock & Release & Span & Tail & Res & Returned).
  pose proof (private_permits _ _ _ _ _ Held Span) as Silent.
  destruct (held_log_end points program call run conf tasks b sid pid first u last na nb live i lock_batch unlock_batch
    na nb live (i+1) Linked Exec Free AcquireLock Event ltac:(lia) ltac:(lia) (Client last ltac:(lia) Silent
      (ProductionParentFrame.parent_join _ _ _ _ _ PrefixActions (parent_private _ _ _ _ Span)))
    Held New Span Release) as (Section & Pool & Post).
  exists event,recorded,last,t,after. split; [lia|]. split; [lia|].
  refine (conj (conj Slot (file_first _ _ _ _ _ _ _ _ 1 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ (proj1 Flow) Post))) (conj Release (conj Silent (conj Section (conj _ (conj Pool (conj Paid (conj Tail
    (conj _ (conj Res Returned)))))))))).
  - eapply transfer_frame with (t:=v) (u:=u); [exact Linked|exact Exec|lia|lia|exact Pre|exact Row|exact Post].
  - eapply parent_join; [apply parent_private; exact Wait|].
    eapply parent_join; [eapply parent_batch; exact Event|].
    eapply parent_join; [apply parent_private; exact Back|].
    eapply parent_join; [apply parent_local; exact Local|].
    eapply parent_join; [apply parent_private; exact Span|].
    eapply parent_join; [eapply parent_batch; exact Release|apply parent_private; exact Tail].
Qed.
