From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps.
From compcert Require Import Clight Events Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionConcurrentFork ProductionControl
  ProductionExecution ProductionCFrame ProductionLockedView ProductionRootKernel ProductionTraceAcquire ProductionWorkerBound
  TraceRecordProof TraceRelease.
From SemFlow Require MmapGuard ProcessLinuxFile ProcessPublication ProductionComposition ProductionDiagnostics
  ProgramLink SharedStoreView TraceAtomic.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

(* The row's linearization point is the selected atomic store. Its
   post-state is the source of the bytes seen by any importing reader. *)
Definition trace_publication run j pid b i final :=
  let w := host_of (at_state run j) in
  let next := host_of (at_state run (S j)) in
  let offset := 792 + i * sizeof t_record in
  action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
  ProcessPublication.at_release_store w pid b TraceAtomic.trace_count_offset (Int.repr (i+1)) /\
  production_fragment_step MmapGuard.linux_step w pid CStep next /\
  (exists view m, mapping w = Some view /\ shared_block view = b /\
    import_shared (Some view) m = Some m /\ Mem.load Mint32 m b 788 = Some (vint i)) /\
  exists view, mapping next = Some view /\ shared_block view = b /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    forall reader synced, import_shared (Some view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).

(* Importing this whole shared view already witnesses write permission
   for the count field. A successful store must also admit an export. *)
Lemma trace_release_ready program ext call pid parent ep k regs b i m view :
  ProgramLink.linked = Some program -> shared_block view = b -> 792 <= Z.of_nat (length (shared_bytes view)) ->
  import_shared (Some view) m = Some m -> forall s, pid = root_pid call ->
  exact_view pid parent ep (at_trace_store k regs b i m, Some view) s ->
  ~ returned call s /\ pid_enabled program ext pid s.
Proof.
  intros Linked Block Size Current s Root (Found & Idle & Map). cbn [fst snd] in Found, Map. split.
  - intros (status & pr & mem & Present & _ & Return). rewrite Root in Found.
    assert (pr = process parent ep (Running (at_trace_store k regs b i m))) as -> by congruence. discriminate Return.
  - unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate Map].
    assert (Access : Mem.valid_access m Mint32 b 788 Writable).
    { split; [|change (4 | 788); exists 197; reflexivity].
      change (Mem.storebytes m (shared_block view) 0 (shared_bytes view) = Some m) in Current.
      rewrite Block in Current. intros z R. apply (Mem.storebytes_range_perm _ _ _ _ _ Current). cbn [size_chunk] in R. lia. }
    destruct (Mem.valid_access_store _ _ _ _ (vint (i+1)) Access) as (out & Store).
    destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ Current Store)
      as (next & Export & _).
    eapply attached_schedule_enabled; [exact Linked|exact Uses|exact Idle|].
    eapply Scheduled with (p := process parent ep (Running (at_trace_store k regs b i m)))
      (original := at_trace_store k regs b i m) (synchronized := m) (w' := host_of s) (region := Some next)
      (l := Running (Returnstate Vundef (release_cont k regs) out)).
    + exact Found.
    + reflexivity.
    + rewrite Map. exact Current.
    + unfold at_trace_store, TraceAtomic.trace_release_call, syscall. cbn [with_mem]. apply ReduceReleaseStore. exact Store.
    + cbn [reconcile state_mem]. rewrite Map. exact Export.
Qed.

Theorem progress_trace_release points program call run start n (cut : nat -> Prop) pid parent ep k regs b i jm view
    actor id who ev result kind na nb F :
  let slot := record_slot (ptr b) i actor id who ev result kind na nb in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (start <= n)%nat -> cut n -> view_progress program (linux points) call run pid cut -> guarded_view run pid start cut ->
  local_interval run pid start n -> shared_block view = b ->
  792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length (shared_bytes view)) -> 0 <= i < trace_cap ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count (ptr b) i * (slot * F))%logic (m_phi jm) ->
  exact_view pid parent ep (at_trace_store k regs b i (m_dry jm), Some view) (at_state run n) ->
  exists j t final, (n <= j < t)%nat /\ cut t /\ trace_publication run j pid b i final /\
    Mem.store Mint32 (m_dry jm) b 788 (vint (i+1)) = Some (m_dry final) /\
    (exists bytes, mapping (host_of (at_state run (S j))) = Some (shared_view b bytes) /\
      length bytes = length (shared_bytes view) /\ import_shared (Some (shared_view b bytes)) (m_dry final) = Some (m_dry final)) /\
    visible_mapping (at_state run t) (Some pid) = mapping (host_of (at_state run (S j))) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ (trace_count (ptr b) (i+1) * (slot * F))%logic (m_phi final) /\
    local_interval run pid start t /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run t).
Proof.
  intros slot Linked Exec Healthy From Time Progress Stable Prefix Block Fit Space Current Own At.
  assert (Size : sizeof t_record = 32) by reflexivity.
  destruct (progress_view_selects _ _ _ _ _ _ _ _ _ _ _ Exec Progress From Time Stable Prefix At
    (trace_release_ready _ _ _ _ _ _ _ _ _ _ _ _ Linked Block ltac:(rewrite Size in Fit; lia) Current))
    as (j & event & Bounds & Cut & Limit & Local & (Found & Idle & Map) & Action & Self & Step).
  cbn [fst snd] in Found, Map. set (s := at_state run j) in *.
  unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  set (st := at_trace_store k regs b i (m_dry jm)) in *.
  set (p := process parent ep (Running st)) in *.
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  assert (Kernel : kernel_control st) by (do 6 right; now left).
  destruct (selected_attached_kernel points program s pid p st event _ Linked Found eq_refl Idle Uses Kernel Step Self Clean)
    as (op & next & -> & Schedule & Project).
  assert (Fragment : production_fragment_step MmapGuard.linux_step (host_of s) pid op next) by (exists program; now split).
  assert (Release : ProcessPublication.at_release_store (host_of s) pid b TraceAtomic.trace_count_offset (Int.repr (i+1))).
  { exists p, TraceRelease.release_sig, TraceRelease.release_types, tvoid, cc_default, (release_cont k regs), (m_dry jm).
    exact (conj Found eq_refl). }
  destruct (ProcessPublication.production_release_transition _ _ _ _ _ _ _ _ _ Fragment Release Map)
    as (-> & pr & original & cont & synced & updated & published & Present0 & Life & Import0 & Store & _ & _ & Change).
  assert (Old : Mem.load Mint32 (m_dry jm) b 788 = Some (vint i)).
  { exact (ScalarStore.load_owned_scalar jm tuint Mint32 (Vptr b TraceAtomic.trace_count_offset) (vint i)
      (slot * F)%logic (vint i) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate)
      (TraceAtomic.owned_count_scalar _ _ _ _ Own)). }
  assert (Cert : c_ticket s pid).
  { split; [|left; exact (proj1 Stable j ltac:(lia) Cut Local)].
      intros prog a Link _ _ whole Permit q src fresh Present Active Before out reduced Reduce _.
    change (current_process s pid = Some q) in Present. rewrite Found in Present. injection Present as <-.
    change (Running st = Running src) in Active. injection Active as <-.
    change (reduce MmapGuard.linux_step (globalenv prog) pid p (host_of s) (at_trace_store k regs b i fresh)
      CStep (Running out) reduced) in Reduce.
    destruct (ProcessPublication.reduction_release_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reduce)
      as (_ & _ & updated' & Write & Returned). injection Returned as ->.
    destruct (peq a b) as [->|Other].
    - right. split.
      + intro All. apply (Permit All (shared_bytes view));
          [destruct view as [blk data]; cbn [shared_block] in Block; subst blk; exact Map|].
        exact (proj1 Stable j ltac:(lia) Cut Local).
      + change (import_shared (mapping (host_of s)) (m_dry jm) = Some fresh) in Before.
        rewrite Map, Current in Before. injection Before as <-. exists i. split; [unfold trace_cap in Space; rep_lia|].
        split; [exact Old|]. exact (Mem.load_store_same _ _ _ _ _ _ Write).
    - left. eapply Mem.store_unchanged_on; [exact Write|]. intros off Bound [Eq _]. congruence. }
  specialize (Limit eq_refl Cert).
  set (out := output_file pid Int.zero []).
  assert (Actual : ProcessLinuxFile.linux_file_step (file_host (timed_host (host_of s) (monotonic_now (runtime s))
    (pending_sleeps (runtime s))) out) (FileTimedEvent (ProcessAction pid CStep))
    (file_host (timed_host next (monotonic_now (runtime s)) (pending_sleeps (runtime s))) out)).
  { apply ScheduledTimed. apply ScheduleOrdinary; assumption. }
  destruct (TraceAtomic.scheduled_trace_count_publish _ _ _ _ pid p TraceRelease.release_sig TraceRelease.release_types
    tvoid cc_default b (release_cont k regs) (m_dry jm) jm view i actor id who ev result kind na nb F _ Found eq_refl
    Map Block ltac:(rewrite Size in Fit; lia) Space Current Own Actual)
    as (final & new & Eq & Synced & Mapped & Len & Ghost & Updated & Count).
  injection Eq as Eq. rewrite Eq in Change. subst next.
  assert (Write : Mem.store Mint32 (m_dry jm) b 788 (vint (i+1)) = Some (m_dry final)).
  { change (PTree.get pid (processes (host_of s)) = Some p) in Found.
    assert (pr = p) as -> by congruence. change (Running st = Running original) in Life. injection Life as <-.
    change (import_shared (Some view) (m_dry jm) = Some synced) in Import0.
    rewrite Current in Import0. injection Import0 as <-.
    apply (f_equal (fun w => PTree.get pid (processes w))) in Change.
    cbn [update_life replace_processes processes] in Change. rewrite !PTree.gss in Change.
    injection Change as _ Dry. subst updated. exact Store. }
  clear Change Present0 Life Import0 Store synced updated.
  set (reply := Returnstate Vundef (release_cont k regs) (m_dry final)) in *.
  set (host' := update_life (replace_mapping (host_of s) new) pid p (Running reply)) in *.
  assert (Host : host_of (at_state run (S j)) = host').
  { rewrite Project. exact (attached_reply_host _ _ _ _ host' (process parent ep (Running reply)) reply
      Uses ltac:(apply PTree.gss) eq_refl). }
  assert (Published : trace_publication run j pid b i final).
  { unfold trace_publication. cbn zeta. rewrite Host. refine (conj Action (conj Release (conj Fragment _))).
    split; [exists view, (m_dry jm); exact (conj Map (conj Block (conj Current Old)))|].
    exists new. refine (conj eq_refl (conj Mapped (conj Synced _))). intros reader synced Import.
    split; [exact (Count _ _ Import)|].
    pose proof (imported_view_is_current _ _ _ Synced) as Writer.
    pose proof (imported_view_is_current _ _ _ Import) as Reader.
    rewrite Mapped, Len in Writer, Reader.
    eapply ProcessPublication.same_mapped_subrange; [exact Reader|exact Writer| | |exact Fit]; rewrite Size; lia. }
  assert (Resumed : exact_view pid parent ep (reply, Some new) (at_state run (S j))).
  { unfold exact_view, current_process, visible_mapping. rewrite Host. split; [apply PTree.gss|].
    rewrite Project. split; [exact Idle|]. change ((if uses_shared_view s (Some pid) then mapping host' else None) = Some new).
    now rewrite Uses. }
  assert (More : local_interval run pid start (S j)) by (apply local_interval_step; [exact Local|intros; split; [congruence|exact Cert]]).
  pose proof (TraceRelease.trace_release_reply_returns (globalenv program) k regs (m_dry final)) as Reply.
  pose proof (unchanged_view_path _ _ _ _ Reply Synced) as Path.
  destruct (progress_view_path _ _ _ _ start cut pid parent ep _ _ Linked Exec Healthy Progress Stable Path (S j)
    ltac:(lia) Limit More ltac:(discriminate) Resumed) as (t & T & TimeT & _ & Interval & Present & Free & Visible).
  exists j, t, final. split; [lia|]. refine (conj TimeT (conj Published (conj Write (conj _ (conj _ (conj Ghost (conj Updated (conj Interval _)))))))).
  { rewrite Host. exists (shared_bytes new). destruct new as [x data]. cbn [shared_block] in Mapped. subst x.
    exact (conj eq_refl (conj Len Synced)). }
  { rewrite Host. exact Visible. }
  destruct new as [block bytes]. cbn [shared_block] in Mapped. subst block.
  exists bytes, bytes, (m_dry final). exact (conj Present (conj Free (conj Visible (conj eq_refl Synced)))).
Qed.

Theorem bounded_trace_release points program call run start n stop pid parent ep k regs b i jm view
    actor id who ev result kind na nb F :
  let slot := record_slot (ptr b) i actor id who ev result kind na nb in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (start <= n <= stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid start stop ->
  local_interval run pid start n -> shared_block view = b ->
  792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length (shared_bytes view)) -> 0 <= i < trace_cap ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count (ptr b) i * (slot * F))%logic (m_phi jm) ->
  exact_view pid parent ep (at_trace_store k regs b i (m_dry jm), Some view) (at_state run n) ->
  exists j t final, (n <= j < t)%nat /\ (t < stop)%nat /\ trace_publication run j pid b i final /\
    Mem.store Mint32 (m_dry jm) b 788 (vint (i+1)) = Some (m_dry final) /\
    (exists bytes, mapping (host_of (at_state run (S j))) = Some (shared_view b bytes) /\
      length bytes = length (shared_bytes view) /\ import_shared (Some (shared_view b bytes)) (m_dry final) = Some (m_dry final)) /\
    visible_mapping (at_state run t) (Some pid) = mapping (host_of (at_state run (S j))) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ (trace_count (ptr b) (i+1) * (slot * F))%logic (m_phi final) /\
    local_interval run pid start t /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run t).
Proof.
  intros slot Linked Exec Healthy Time End Stable Prefix Block Fit Space Current Own At.
  destruct (progress_trace_release _ _ _ _ start n (fun t => (t <= stop)%nat) pid parent ep k regs b i jm view
    actor id who ev result kind na nb F Linked Exec Healthy (proj1 Time) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_guarded_view _ _ _ _ Stable)
    Prefix Block Fit Space Current Own At) as (j & t & final & J & T & Rest).
  assert (t <> stop).
  { intro Eq. subst t. destruct Rest as (_ & _ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists j,t,final. split; [exact J|]. split; [lia|exact Rest].
Qed.
