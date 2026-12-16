From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBufferAppend ProductionBufferRemove ProductionCritical
  ProductionEntryOrigin ProductionExecution ProductionGetReturn ProductionMutexInterval ProductionPermitInterval ProductionPutSource
  ProductionQueueImage ProductionQueuePool ProductionRound ProductionSemop ProductionTaskLoads ProductionTraceAcquire
  ProductionTraceFields ProductionTraceRecord SysV TraceRecordProof.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input ProductionDiagnostics ProgramLink Protocol.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* An execution prefix within one critical section. Its last import is
   retained so the next row may start from another process-local frame. *)
Definition staged run b conf tasks first t na nb live i acquire release xa xb out index :=
  exists bytes base m after next raw final,
    mapping (host run first) = backing b bytes /\ import_shared (backing b bytes) base = Some m /\
    queue_edit conf tasks b m na nb live acquire release after xa xb out /\ row_suffix b after i final index /\
    mapping (host run t) = backing b next /\ import_shared (backing b next) raw = Some final.

Lemma staged_edit run b conf tasks first t na nb live i acquire release xa xb out bytes base m next raw after :
  mapping (host run first) = backing b bytes -> import_shared (backing b bytes) base = Some m ->
  queue_edit conf tasks b m na nb live acquire release after xa xb out ->
  mapping (host run t) = backing b next -> import_shared (backing b next) raw = Some after ->
  staged run b conf tasks first t na nb live i acquire release xa xb out i.
Proof.
  intros Map Import Edit View Direct. exists bytes, base, m, after, next, raw, after.
  exact (conj Map (conj Import (conj Edit (conj (rows_end _ _ _) (conj View Direct))))).
Qed.

Lemma staged_log run b conf tasks first na nb live i sid :
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  staged run b conf tasks first first na nb live i lock_batch unlock_batch na nb live i.
Proof.
  intros (_ & _ & bytes & raw & m & v & Map & Import & _).
  eapply staged_edit; [exact Map|exact Import|constructor|exact Map|exact Import].
Qed.

Theorem staged_put run b conf tasks first t na nb live i r job bytes base next raw after :
  let side := lane_bit (Input.task_kind job) in let pa := Input.pa_count conf in
  0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches pa (Znth r tasks) job ->
  mapping (host run first) = backing b bytes -> mapping (host run t) = backing b next ->
  (exists synced, import_shared (backing b bytes) base = Some synced /\
    appended synced b na nb (id_of (Znth r tasks)) side (Input.task_value job) (assigned_index pa job) after) ->
  import_shared (backing b next) raw = Some after ->
  staged run b conf tasks first t na nb live i (begin_put_batch (Input.task_kind job))
    (publish_batch (Input.task_kind job) 1) (bumped na side false) (bumped nb side true)
    (live ++ [queued_task conf tasks r job]) i.
Proof.
  intros side pa Range Match Map View (synced & Import & Edit) Direct.
  eapply staged_edit; [exact Map|exact Import|apply edited_put; [exact Range|exact Match|exact Edit]|exact View|exact Direct].
Qed.

Theorem staged_get run b conf tasks first t na nb live i ge k x written lane r bytes base next raw after :
  let side := lane_bit lane in
  mapping (host run first) = backing b bytes -> mapping (host run t) = backing b next ->
  (exists synced, import_shared (backing b bytes) base = Some synced /\ x <> b /\
    get_effect ge b (Z.of_nat (length bytes)) k x synced written after (Input.capacity conf) na nb live side r) ->
  import_shared (backing b next) raw = Some after ->
  staged run b conf tasks first t na nb live i (begin_get_batch lane) (finish_get_batch lane)
    (reduced na side false) (reduced nb side true) (remove_Znth r live) i.
Proof.
  intros side Map View (synced & Import & Apart & Edit) Direct.
  eapply staged_edit; [exact Map|exact Import|eapply edited_get; [exact Apart|exact Edit]|exact View|exact Direct].
Qed.

Lemma staged_empty run b conf tasks first na nb live i sid side :
  free_pool conf tasks (at_state run first) b sid na nb live i -> lane_count (lane_bit side) na nb = 0 ->
  staged run b conf tasks first first na nb live i (begin_get_batch side) unlock_batch na nb live i.
Proof.
  intros (_ & _ & bytes & raw & m & v & Map & Import & _) Empty.
  eapply staged_edit; [exact Map|exact Import|constructor; exact Empty|exact Map|exact Import].
Qed.

Lemma staged_close run b conf tasks first t na nb live i side n bytes base m next raw after :
  0 <= n -> mapping (host run first) = backing b bytes -> import_shared (backing b bytes) base = Some m ->
  Mem.store Mbool m b (784 + kind_code (lane_bit side)) (Vint Int.one) = Some after ->
  mapping (host run t) = backing b next -> import_shared (backing b next) raw = Some after ->
  staged run b conf tasks first t na nb live i lock_batch (publish_batch side n) na nb live i.
Proof.
  intros Count Map Import Store View Direct. eapply staged_edit; [exact Map|exact Import| |exact View|exact Direct].
  apply edited_close; [exact Count|destruct side; exact Store].
Qed.

Lemma staged_move run b conf tasks first t u na nb live i acquire release xa xb out index :
  staged run b conf tasks first t na nb live i acquire release xa xb out index ->
  mapping (host run u) = mapping (host run t) ->
  staged run b conf tasks first u na nb live i acquire release xa xb out index.
Proof. unfold staged. intros Before Same. now rewrite Same. Qed.

(* The acquiring event itself only updates the semaphore set. A later
   quiet subinterval can therefore start at the acquisition, or at the
   publication of any intermediate shared write. *)
Theorem staged_quiet points program call run b sid conf tasks first t u pid na nb live i acquire release xa xb out index :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first <= t <= u)%nat -> (first < u)%nat ->
  client_interval program b run (S first) u -> permit_interval run (Some pid) (S first) u ->
  quiet_owner program b run (Some pid) (Nat.max (S first) t) u ->
  staged run b conf tasks first t na nb live i acquire release xa xb out index ->
  staged run b conf tasks first u na nb live i acquire release xa xb out index.
Proof.
  intros Linked Exec (Full & Free & _) Acq Begin Order Later Client Quiet Owner Stage.
  set (j := Nat.max (S first) t) in *.
  assert (Range : (first < j <= u)%nat) by (unfold j; lia).
  destruct (critical_prefix _ _ _ _ first j _ _ _ _ Exec (proj1 Range) Full Free Acq Begin)
    as (Map & _ & Attached & Held); [intros a e R; apply Client; lia|intros a p op R; apply Quiet; lia|].
  destruct (quiet_mapping _ _ _ _ j u _ _ _ Linked Exec (proj2 Range) Attached Held)
    as (Same & _); [intros a e R; apply Client; lia|intros a p op R; apply Quiet; lia|exact Owner|].
  eapply staged_move; [exact Stage|]. rewrite Same. unfold j.
  destruct (Nat.eq_dec t first) as [->|Ne]; [rewrite Nat.max_l by lia; exact Map|now rewrite Nat.max_r by lia].
Qed.

Lemma suffix_join b m i middle k final index :
  row_suffix b m i middle k -> row_suffix b middle k final index -> row_suffix b m i final index.
Proof.
  intros Prefix Tail. induction Prefix; [exact Tail|eapply rows_import|eapply rows_store]; eauto.
Qed.

(* The origin of the write and the post-publication mapping are selected
   from the same row_write witness, not from an arbitrary simulated run. *)
Theorem staged_row run event pid b index actor id final :
  row_write run event pid b index actor id final -> 0 <= index < trace_cap ->
  exists t, (t < event)%nat /\ forall conf tasks first na nb live i acquire release xa xb out,
    staged run b conf tasks first t na nb live i acquire release xa xb out index ->
    staged run b conf tasks first (S event) na nb live i acquire release xa xb out (index+1).
Proof.
  intros (t & base & bytes & synced & next & Lt & Visible & Import & _ & Size & Store & Map & _ & Direct) Space.
  exists t. split; [exact Lt|]. intros conf tasks first na nb live i acquire release xa xb out
    (old & src & m & after & current & raw & before & Start & From & Edit & Rows & At & Read).
  rewrite (visible_backing _ _ _ _ Visible) in At. injection At as <-.
  exists old, src, m, after, next, (m_dry final), (m_dry final).
  refine (conj Start (conj From (conj Edit (conj _ (conj Map Direct))))).
  eapply suffix_join; [exact Rows|]. eapply rows_import; [exact Read|exact Import| |].
  - change (792 + index * 32 + 32 <= Z.of_nat (length bytes)) in Size. lia.
  - eapply rows_store; [exact Space|exact Store|constructor].
Qed.

Lemma staged_guard run pid b conf tasks first j t na nb live i acquire release xa xb out index base r :
  staged run b conf tasks first j na nb live i acquire release xa xb out index ->
  (first < j < t)%nat -> count_read run j pid b base r -> mapping (host run t) = mapping (host run j) ->
  index < trace_cap -> log_prefix run first t pid b conf tasks acquire na nb live i r.
Proof.
  intros (bytes & raw & m & after & next & src & final & Map & Import & Edit & Rows & View & Direct) Lt Read Same Space.
  exists j, base, bytes, raw, m, release, after, xa, xb, out, index, next, src, final.
  exact (conj Lt (conj Read (conj Map (conj Import (conj Edit (conj Rows (conj View (conj Direct (conj Same Space))))))))).
Qed.

Theorem staged_release run pid b sid conf tasks first last na nb live i acquire release xa xb out index :
  (first < last)%nat -> permit_interval run (Some pid) (S first) last ->
  batch_event run first pid sid acquire Committed -> batch_event run last pid sid release Committed ->
  staged run b conf tasks first last na nb live i acquire release xa xb out index ->
  section run pid b sid conf tasks first last na nb live i xa xb out index.
Proof.
  intros Order Quiet Begin End (bytes & base & m & after & next & raw & final & Effects).
  split; [exact Order|]. split; [exact Quiet|]. exists acquire, release, bytes, base, m, after, next, raw, final.
  exact (conj Begin (conj End Effects)).
Qed.
