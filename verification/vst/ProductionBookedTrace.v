From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionControl ProductionCritical
  ProductionCriticalImage ProductionEntryOrigin ProductionExecution ProductionHeldProgress ProductionLockedView ProductionMutexInterval
  ProductionParent ProductionPermitInterval ProductionQueuePool ProductionRound
  ProductionSectionWrites ProductionSemop ProductionTraceAcquire ProductionTraceFields
  ProductionTraceGuard ProductionTracePool ProductionTraceRecord ProductionTraceRelease ProductionWorkerBound
  ProductionConsumerRecord ProductionWorkerDispatch SysV TraceRecordProof TraceRecordWrite.
From SemFlow Require ConfigActors Input ProductionComposition ProductionDiagnostics ProductionRunningPool ProgramLink
  SharedProjection TraceCall TraceClight TraceLockedEntry WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation ptr b := (Vptr b Ptrofs.zero).

(* The observed counter, both occupancies, and the fresh juicy frame
   refer to the same guard. Nothing is assumed about subsequent writers. *)
Theorem booked_guard points program call run conf tasks b sid pid parent ep first read t stop na nb live i acquire release
    xa xb out index base k rb ev actor who task code r P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> 0 <= index < trace_cap ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < read < t)%nat -> (t <= stop)%nat ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) t ->
  staged run b conf tasks first read na nb live i acquire release xa xb out index ->
  count_read run read pid b (m_dry base) r -> mapping (host run t) = mapping (host run read) ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k rb ev actor who task code b r)
    (at_state run t) ->
  r = index /\ protected_view run pid t stop /\ 0 <= index < trace_cap /\
  0 <= xa <= 32 /\ 0 <= xb <= 32 /\
  exists bytes ready, 792 + index * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) /\
    visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    import_shared (backing b bytes) (m_dry base) = Some (m_dry ready) /\
    (trace_count (ptr b) index * (uncommitted (ptr b) index * TraceRecordWrite.occupancy_inputs b xa xb (P * TT)))%logic (m_phi ready).
Proof.
  intros Linked Exec Space Free Acq Begin Time Limit Client Quiet
    (old & raw & m & after & bytes & src & final & Map & Import & Edit & Rows & View & Direct)
    Read Same Private Own (prior & current & archived & Found & Idle & Visible & Len & Original).
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free)) Acq Begin)
    as (_ & _ & Attached & Held); [intros j e R; apply Client; lia|exact Quiet|].
  assert (Stable : protected_view run pid t stop).
  { eapply owner_protected_view; [exact Linked|exact Exec|exact Attached|exact Held|intros j e R; apply Client; lia]. }
  destruct Attached as (_ & (actual & Mapped & Size) & Rights).
  rewrite Same, View in Mapped. injection Mapped as <-. change (Z.of_nat (length bytes) = 18328) in Size.
  pose proof (visible_backing _ _ _ _ Visible) as Current. rewrite Same, View in Current. injection Current as <-.
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (Image & _ & v & Values & Range & Balance).
  destruct (counted_edit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Balance Range
    (proj2 (committed_values _ _ _ _ _ _ Values Begin)) Edit) as (Middle & _).
  destruct (counted_suffix _ _ _ _ _ _ _ _ _ _ Rows Middle) as (Last & _).
  pose proof (read_index _ _ _ _ _ _ _ _ _ _ Read View Direct ltac:(lia) (proj2 Last) ltac:(lia)) as Eq.
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Original) as (synced & Sync & Refresh).
  destruct (counted_peer _ _ _ _ _ _ _ _ _ _ _ _ Direct Sync ltac:(lia) Last)
    as (((((K & Na & Nb & _) & _) & (_ & A & B) & _) & Count) & _).
  assert (Full : Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable).
  { rewrite Zlength_correct, Size. intros z R. eapply Mem.perm_storebytes_1; [exact Refresh|].
    exact (proj2 (Rights pid _ _ Found eq_refl) z R). }
  assert (Fit : 824 + 32*index <= Zlength bytes) by (rewrite Zlength_correct; unfold trace_cap in Space; lia).
  destruct (refresh_trace_pool _ _ _ _ _ _ _ _ Sync Full (Private bytes) Own Space Fit Count A B)
    as (ready & Dry & _ & Fields).
  refine (conj Eq (conj Stable (conj Space (conj _ (conj _ _))))); try lia.
  exists bytes, ready. rewrite Dry. refine (conj _ (conj Visible (conj Sync Fields))).
  change (sizeof t_record) with 32. rewrite Zlength_correct in Fit. lia.
Qed.

(* The scheduler's selected process and the PID recorded in a REAP row
   need not coincide. The actor field is the same for all call sites. *)
Theorem progress_booked_record points program call run conf tasks b sid pid parent ep first read t (cut : nat -> Prop) na nb live i acquire release
    xa xb out index base k rb cfg cell a who task ev result r F :
  let actor := actor_at cfg cell in let typ := lane_bit (Input.kind (ConfigActors.actor_key a)) in
  let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  0 <= index < trace_cap -> 0 <= ev <= 5 -> (match task with Some x => isptr (id_ptr x) | None => True end) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < read < t)%nat -> cut t ->
  view_progress program (linux points) call run pid cut -> held_clients program b run pid first t cut ->
  permit_interval run (Some pid) (S first) t ->
  staged run b conf tasks first read na nb live i acquire release xa xb out index ->
  count_read run read pid b (m_dry base) r -> mapping (host run t) = mapping (host run read) ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k rb (vint ev) actor
    (Vint who) (task_param task) (Vint result) b r) (at_state run t) ->
  r = index /\ 0 <= xa <= 32 /\ 0 <= xb <= 32 /\
  exists event u final dash, let id := record_id task (ptr dash) in
    (t < event < u)%nat /\ cut u /\ local_interval run pid t u /\
    Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash /\
    trace_publication run event pid b index final /\ row_write_at run t event pid b index actor id final /\
    staged run b conf tasks first (S event) na nb live i acquire release xa xb out (index+1) /\
    mapping (host run u) = mapping (host run (S event)) /\
    (trace_count (ptr b) (index+1) * (record_slot (ptr b) index actor id who ev result
      (kind_byte ev (record_kind task typ)) xa xb * TT))%logic (m_phi final) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run u).
Proof.
  intros actor typ P Linked Exec Healthy Space Event Id Free Acq Begin Time Limit Progress Clients Quiet Stage Read Same Private Own At.
  pose proof (held_clients_here _ _ _ _ _ _ _ Clients Limit) as Client.
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free)) Acq Begin Client Quiet)
    as (_ & _ & Attached & Mutex).
  pose proof (held_guarded_view _ _ _ _ first t _ _ _ _ Linked Exec ltac:(lia) Attached Mutex Clients) as Stable.
  destruct (booked_guard points program call run conf tasks b sid pid parent ep first read t t na nb live i acquire release
    xa xb out index base k rb _ _ _ _ _ r P
    Linked Exec Space Free Acq Begin Time (le_n t) Client Quiet Stage Read Same Private Own At)
    as (Eq & _ & _ & Na & Nb & bytes & ready & Size & Map & Import & Fields).
  subst r. pose proof linked_dash as Dash. rewrite Linked in Dash. destruct Dash as (dash & Symbol).
  assert (Inputs : (trace_count (ptr b) index * (uncommitted (ptr b) index *
    trace_record_inputs actor typ b task xa xb (F * TT)))%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Fields]. unfold P, consumer_fields, trace_record_inputs,
      TraceRecordWrite.occupancy_inputs, trace_actor, typ, actor. cancel. }
  destruct (progress_trace_record _ _ _ _ t cut pid parent ep (m_dry base) k rb cfg (actor_ofs cell) b index dash task
    who ev result typ xa xb ready bytes (F * TT)%logic Linked Exec Healthy Limit Progress Stable Symbol Id Space Event
    Na Nb Size Map Import Inputs At)
    as (event & u & final & Bounds & U & Published & Effect & (next & Mapped & Len & Direct) & Visible & _ & Written & Local & Returned).
  refine (conj eq_refl (conj Na (conj Nb _))). exists event, u, final, dash. cbn zeta.
  refine (conj Bounds (conj U (conj Local (conj Symbol (conj Published (conj _ (conj _ (conj _ (conj _
    (conj (published_block_valid _ _ _ _ _ _ Published) (conj _ Returned))))))))))).
  - exists (m_dry base), bytes, (m_dry ready), next.
    refine (conj (proj1 Bounds) (conj Map (conj Import (conj _ (conj Size (conj Effect (conj Mapped (conj Len Direct)))))))).
    intro inj. eapply ProductionRunningPool.control_member; [exact At|intro; reflexivity|exact Map|exact Import].
  - destruct Stage as (old & src & m & after & current & raw & before & Start & From & Edit & Rows & View & Sync).
    rewrite <- Same, (visible_backing _ _ _ _ Map) in View. injection View as <-.
    exists old, src, m, after, next, (m_dry final), (m_dry final).
    refine (conj Start (conj From (conj Edit (conj _ (conj Mapped Direct))))).
    eapply suffix_join; [exact Rows|]. eapply rows_import; [exact Sync|exact Import| |].
    + change (792 + index * 32 + 32 <= Z.of_nat (length bytes)) in Size. lia.
    + eapply rows_store; [exact Space|exact Effect|constructor].
  - rewrite Mapped. exact (visible_backing _ _ _ _ (eq_trans Visible Mapped)).
  - eapply WritevMemory.use_derives; [|exact Written]. unfold actor, actor_at. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Written].
    unfold P, consumer_fields, trace_record_inputs, TraceRecordWrite.occupancy_inputs, trace_actor, typ, actor_at. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Theorem booked_record points program call run conf tasks b sid pid parent ep first read t stop na nb live i acquire release
    xa xb out index base k rb cfg cell a who task ev result r F :
  let actor := actor_at cfg cell in let typ := lane_bit (Input.kind (ConfigActors.actor_key a)) in
  let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  0 <= index < trace_cap -> 0 <= ev <= 5 -> (match task with Some x => isptr (id_ptr x) | None => True end) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < read < t)%nat -> (t < stop)%nat ->
  ~ running_at pid (at_state run stop) -> client_interval program b run (S first) stop ->
  permit_interval run (Some pid) (S first) t ->
  staged run b conf tasks first read na nb live i acquire release xa xb out index ->
  count_read run read pid b (m_dry base) r -> mapping (host run t) = mapping (host run read) ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k rb (vint ev) actor
    (Vint who) (task_param task) (Vint result) b r) (at_state run t) ->
  r = index /\ 0 <= xa <= 32 /\ 0 <= xb <= 32 /\
  exists event u final dash, let id := record_id task (ptr dash) in
    (t < event < u)%nat /\ (u < stop)%nat /\ local_interval run pid t u /\
    Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash /\
    trace_publication run event pid b index final /\ row_write_at run t event pid b index actor id final /\
    staged run b conf tasks first (S event) na nb live i acquire release xa xb out (index+1) /\
    mapping (host run u) = mapping (host run (S event)) /\
    (trace_count (ptr b) (index+1) * (record_slot (ptr b) index actor id who ev result
      (kind_byte ev (record_kind task typ)) xa xb * TT))%logic (m_phi final) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run u).
Proof.
  intros actor typ P Linked Exec Healthy Space Event Id Free Acq Begin Time Limit End Client Quiet Stage Read Same Private Own At.
  destruct (progress_booked_record points program call run conf tasks b sid pid parent ep first read t
    (fun z => (z <= stop)%nat) na nb live i acquire release xa xb out index base k rb cfg cell a who task ev result r F
    Linked Exec Healthy Space Event Id Free Acq Begin Time (Nat.lt_le_incl _ _ Limit) (or_introl (ex_intro _ stop (conj eq_refl (or_introl End))))
    (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Read Same Private Own At)
    as (Eq & Na & Nb & event & u & final & dash & J & T & Rest).
  assert (u <> stop).
  { intro Done. subst u. destruct Rest as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  refine (conj Eq (conj Na (conj Nb _))). exists event,u,final,dash. split; [exact J|]. split; [lia|exact Rest].
Qed.
