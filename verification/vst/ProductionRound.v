From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionBalance ProductionBufferAppend
  ProductionBufferRemove ProductionCritical ProductionCriticalImage ProductionExecution ProductionGetReturn
  ProductionLockedPool ProductionMutexInterval ProductionPermitInterval ProductionPutSource ProductionQueueImage
  ProductionQueuePool ProductionSemop ProductionTaskLoads ProductionTraceFields ProductionTraceRecord SysV TraceRecordProof.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input Protocol ProductionDiagnostics SharedInit.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* The next call can start from a different private memory. A change of
   representative requires imports of exactly the same published bytes. *)
Inductive row_suffix b : mem -> Z -> mem -> Z -> Prop :=
| rows_end m i : row_suffix b m i m i
| rows_import m i bytes raw base peer final index :
    import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
    792 + 32 * Z.max 0 i <= Z.of_nat (length bytes) -> row_suffix b peer i final index -> row_suffix b m i final index
| rows_store m i actor id after final index : 0 <= i < trace_cap -> trace_effect b i actor id m after ->
    row_suffix b after (i+1) final index -> row_suffix b m i final index.

Theorem counted_suffix conf tasks b m na nb live i final index :
  row_suffix b m i final index -> counted conf tasks b m na nb live i ->
  counted conf tasks b final na nb live index /\ flags_kept m b final /\ i <= index.
Proof.
  induction 1 as [m i|m i bytes raw base peer final index From To Size Tail IH|
    m i actor id after final index Space Store Tail IH]; intros Image.
  - split; [exact Image|]. split; [intros t Read; exact Read|lia].
  - destruct (counted_peer _ _ _ _ _ _ _ _ _ _ _ _ From To ltac:(lia) Image) as (Middle & Keep).
    destruct (IH Middle) as (Out & More & Le). exact (conj Out (conj (fun t H => More t (Keep t H)) Le)).
  - destruct (counted_trace _ _ _ _ _ _ _ _ _ _ _ Image Space Store) as (Middle & Keep).
    destruct (IH Middle) as (Out & More & Le). split; [exact Out|]. split; [exact (fun t H => More t (Keep t H))|lia].
Qed.

Inductive queue_edit conf tasks b m na nb live : list SemOp -> list SemOp -> mem -> Z -> Z -> list Buffer.item -> Prop :=
| edited_put r job after :
    let t := Input.task_kind job in let side := lane_bit t in let pa := Input.pa_count conf in
    0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches pa (Znth r tasks) job ->
    appended m b na nb (id_of (Znth r tasks)) side (Input.task_value job) (assigned_index pa job) after ->
    queue_edit conf tasks b m na nb live (begin_put_batch t) (publish_batch t 1) after
      (bumped na side false) (bumped nb side true) (live ++ [queued_task conf tasks r job])
| edited_get ge n k x written t r after : let side := lane_bit t in x <> b ->
    get_effect ge b n k x m written after (Input.capacity conf) na nb live side r ->
    queue_edit conf tasks b m na nb live (begin_get_batch t) (finish_get_batch t) after
      (reduced na side false) (reduced nb side true) (remove_Znth r live)
| edited_empty t : lane_count (lane_bit t) na nb = 0 ->
    queue_edit conf tasks b m na nb live (begin_get_batch t) unlock_batch m na nb live
| edited_log : queue_edit conf tasks b m na nb live lock_batch unlock_batch m na nb live
| edited_close t n after : 0 <= n -> Mem.store Mbool m b (784 + ConfigTask.lane_index t) (Vint Int.one) = Some after ->
    queue_edit conf tasks b m na nb live lock_batch (publish_batch t n) after na nb live.

Theorem counted_edit conf tasks b m na nb live i acquire release after xa xb out v :
  counted conf tasks b m na nb live i -> balanced m b (Input.capacity conf) na nb v -> set_in_range v ->
  checked_batch acquire v = Some (sum_batch acquire v) ->
  queue_edit conf tasks b m na nb live acquire release after xa xb out ->
  counted conf tasks b after xa xb out i /\ flags_kept m b after /\ settlement b after na nb acquire release xa xb.
Proof.
  intros Image Balance Range Check Edit. destruct Edit as [r job after t side pa Index Match Store|
    ge n k x written t r after side Apart Get|t Zero| |t n after Count Store].
  - assert (Batch : admission_batch (PutOn side) = begin_put_batch t) by (unfold side; destruct t; reflexivity).
    rewrite <- Batch in Check. destruct (committed_admission (PutOn side) _ _ _ _ _ _ Balance Range Check
      ltac:(intros z Eq; discriminate Eq)) as (Room & Lane).
    destruct (counted_put _ _ _ _ _ _ _ _ _ _ _ Image Index Match Room Lane Store) as (Result & Flags).
    exact (conj Result (conj Flags (put_settled _ _ _ _ t))).
  - destruct (counted_get _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Apart Get) as (Result & Flags).
    exact (conj Result (conj Flags (get_settled _ _ _ _ t))).
  - exact (conj Image (conj (fun _ H => H) (empty_settled _ _ _ _ _ Zero))).
  - exact (conj Image (conj (fun _ H => H) (log_settled _ _ _ _))).
  - destruct (counted_close _ _ _ _ _ _ _ _ _ _ Image Store) as (Result & Flags & Closed).
    exact (conj Result (conj Flags (close_settled _ _ _ _ _ _ Count Closed))).
Qed.

Definition section run pid b sid conf tasks first last na nb live i xa xb out index :=
  (first < last)%nat /\ permit_interval run (Some pid) (S first) last /\
  exists acquire release bytes base m after next raw final,
    batch_event run first pid sid acquire Committed /\ batch_event run last pid sid release Committed /\
    mapping (host run first) = backing b bytes /\ import_shared (backing b bytes) base = Some m /\
    queue_edit conf tasks b m na nb live acquire release after xa xb out /\ row_suffix b after i final index /\
    mapping (host run last) = backing b next /\ import_shared (backing b next) raw = Some final.

Lemma free_image conf tasks s b sid na nb live i bytes base m :
  free_pool conf tasks s b sid na nb live i -> mapping (host_of s) = backing b bytes ->
  import_shared (backing b bytes) base = Some m ->
  counted conf tasks b m na nb live i /\ 792 <= Z.of_nat (length bytes) /\
  exists v, semaphore_set (host_of s) = Some (sid,v) /\ set_in_range v /\ balanced m b (Input.capacity conf) na nb v.
Proof.
  intros ((_ & (actual & Map & Size) & _) & (Mutex & _) & old & raw & synced & v & View & Import & Queue & Count & Values & Balance)
    Back Direct. rewrite Back in Map, View. injection Map as <-. injection View as <-.
  change (Z.of_nat (length bytes) = 18328) in Size.
  destruct Mutex as (w & Sem & Range & _). rewrite Values in Sem. injection Sem as <-.
  split; [|split; [lia|exists v; split; [exact Values|split; [exact Range|]]]].
  - apply (proj1 (counted_peer conf tasks b synced na nb live i _ _ _ _ Import Direct ltac:(lia)
      (conj (read_queue_view _ _ _ _ _ _ _ _ _ _ Queue Import ltac:(lia)) Count))).
  - eapply peer_balance; [exact Import|exact Direct|lia|exact Balance].
Qed.

Theorem section_free_pool points program call run first last pid b sid conf tasks na nb live i xa xb out index :
  execution program (linux points) call run -> client_interval program b run (S first) last ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  section run pid b sid conf tasks first last na nb live i xa xb out index ->
  free_pool conf tasks (at_state run (S last)) b sid xa xb out index /\ i <= index.
Proof.
  intros Exec Client Free (Order & Quiet & acquire & release & bytes & base & m & after & next & raw & final &
    Begin & End & Map & Import & Edit & Rows & View & Direct).
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (Image & Size & v & Values & Range & Balance).
  destruct (counted_edit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Balance Range
    (proj2 (committed_values _ _ _ _ _ _ Values Begin)) Edit) as (Middle & Flags & Done).
  destruct (counted_suffix _ _ _ _ _ _ _ _ _ _ Rows Middle) as ((Queue & Count) & More & Le).
  split; [|exact Le]. eapply critical_round; [exact Exec|exact Order|exact Free|exact Begin|exact End|
    exact Client|exact Quiet|exact View|exact Direct|exists raw, final; now split|exact Count| |].
  - intros old src synced At Read t Flag. rewrite Map in At. injection At as <-.
    apply More, Flags. exact (peer_flags _ _ _ _ _ _ Read Import ltac:(lia) t Flag).
  - destruct Done; constructor; auto.
Qed.
