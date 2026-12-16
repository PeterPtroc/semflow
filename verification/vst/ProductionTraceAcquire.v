From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConcurrentFork ProductionControl ProductionExecution
  ProductionMutex ProductionMutexEntry ProductionParent ProductionRootKernel ProductionSemop ProductionStartupFrame
  ProductionTraceCall ProductionWorkerBound SysV.
From SemFlow Require IpcMutexEntry MainReapReport MmapGuard ProductionComposition ProductionDiagnostics ProductionUnmap
  ProgramLink SharedProjection TraceAtomic TraceCall TraceClight TraceLockedEntry TraceRecordProof.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero).
Local Notation vint := TraceRecordProof.vint.
Local Notation acquire := TraceLockedEntry.at_trace_count_acquire.
Local Notation check_index := TraceLockedEntry.at_trace_count_guard.
Local Notation resume := TraceLockedEntry.load_index_cont.

Lemma attached_reply_host ext s pid op next p st :
  uses_shared_view s (Some pid) = true -> PTree.get pid (processes next) = Some p -> life p = Running st ->
  host_of (projected_action ext s pid op next) = next.
Proof.
  intros Uses Found Active.
  change (host_mapping next (if root_mapping_detached s then retain_child_mapping (launch s) next
    (if uses_shared_view s (Some pid) then mapping next else mapping (host_of s)) else mapping next) = next).
  rewrite Uses. destruct (root_mapping_detached s) eqn:Detached; [|now destruct next].
  assert (Child : has_running_child (launch s) next = true).
  { apply ProductionUnmap.running_child_characterizes_mapping_retention. exists pid, p, st.
    split; [|now split]. intro Eq. unfold uses_shared_view in Uses. rewrite Detached, Eq, Pos.eqb_refl in Uses. discriminate. }
  unfold retain_child_mapping. rewrite Child. now destruct next.
Qed.

Lemma selected_count_acquire ge w pid parent ep k run ev actor who task code b bytes archived fresh op next :
  let p := process parent ep (Running (acquire k run ev actor who task code b archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  schedule MmapGuard.linux_step ge w pid op next ->
  exists i, 0 <= i <= Int.max_unsigned /\ op = CStep /\
    Mem.loadv Mint32 fresh (Vptr b TraceAtomic.trace_count_offset) = Some (vint i) /\
    next = update_life w pid p (Running (Returnstate (vint i) (resume k run ev actor who task code b) fresh)).
Proof.
  intros p Found Map Refresh Step.
  inversion Step as [w0 reduced self proc original synchronized event life' region Present Active Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (acquire k run ev actor who task code b archived) = Running original) in Active. injection Active as <-.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = fresh) as -> by congruence.
  change (reduce MmapGuard.linux_step ge pid p w (acquire k run ev actor who task code b fresh) op life' reduced) in Reduce.
  unfold acquire, TraceAtomic.trace_acquire_call in Reduce.
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  cbn [reconcile state_mem] in Export. rewrite Map, (shared_snapshot_round_trip _ _ _ Refresh) in Export.
  injection Export as <-. rewrite <- Map.
  lazymatch goal with Load : Mem.loadv Mint32 _ _ = Some (Vint ?word) |- _ =>
    exists (Int.unsigned word); split; [apply Int.unsigned_range_2|];
    unfold vint; rewrite Int.repr_unsigned; split; [reflexivity|split; [exact Load|destruct reduced; reflexivity]]
  end.
Qed.

Definition count_transition w next pid b bytes fresh i :=
  mapping w = Some (shared_view b bytes) /\ mapping next = mapping w /\
  exists p archived k ev actor who task code rb,
    PTree.get pid (processes w) = Some p /\
    life p = Running (acquire k rb ev actor who task code b archived) /\
    import_shared (mapping w) archived = Some fresh /\
    processes next = processes (update_life w pid p
      (Running (Returnstate (vint i) (resume k rb ev actor who task code b) fresh))).

Definition count_read run j pid b base i :=
  action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\ 0 <= i <= Int.max_unsigned /\
  exists bytes fresh, visible_mapping (at_state run j) (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) base = Some fresh /\
    Mem.loadv Mint32 fresh (Vptr b TraceAtomic.trace_count_offset) = Some (vint i) /\
    count_transition (host_of (at_state run j)) (host_of (at_state run (S j))) pid b bytes fresh i.

Theorem selected_trace_read points program run j pid parent ep b base k rb ev actor who task code event :
  ProgramLink.linked = Some program ->
  at_control pid parent ep b base (acquire k (ptr rb) ev actor who task code b) (at_state run j) ->
  action_at run j = Some event -> event_process event = Some pid -> ~ fault_event event ->
  production_step program (linux points) (at_state run j) event (at_state run (S j)) ->
  exists i, count_read run j pid b base i /\
    at_control pid parent ep b base (Returnstate (vint i) (resume k (ptr rb) ev actor who task code b)) (at_state run (S j)).
Proof.
  intros Linked (old & bytes & archived & Found & Idle & Map & Size & Import) Action Selected Clean Move.
  set (s := at_state run j) in *. pose proof Map as Visible. unfold visible_mapping in Map.
  destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  set (c := acquire k (ptr rb) ev actor who task code b) in *.
  set (p := process parent ep (Running (c archived))) in *.
  assert (Kernel : kernel_control (c archived)) by (do 5 right; now left).
  destruct (selected_attached_kernel points program s pid p (c archived) event _ Linked Found eq_refl Idle Uses
    Kernel Move Selected Clean) as (op & next & -> & Schedule & Project).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (selected_count_acquire _ _ pid parent ep k (ptr rb) ev actor who task code b bytes archived fresh _ _
    Found Map Refresh Schedule) as (i & Range & -> & Load & ->).
  set (d := Returnstate (vint i) (resume k (ptr rb) ev actor who task code b)).
  assert (Reply : at_control pid parent ep b base d (at_state run (S j))).
  { rewrite Project. exact (projected_running_control (linux points) s pid CStep (host_of s) p d base fresh b bytes
      Uses Idle Map Direct). }
  exists i. refine (conj (conj Action (conj Range _)) Reply).
  exists bytes, fresh. refine (conj Visible (conj Direct (conj Load _))).
  rewrite Project, (attached_reply_host _ _ _ _ (update_life (host_of s) pid p (Running (d fresh)))
    (process parent ep (Running (d fresh))) (d fresh)
    Uses ltac:(apply PTree.gss) eq_refl).
  split; [exact Map|]. split; [reflexivity|].
  exists p, archived, k, ev, actor, who, task, code, (ptr rb). split; [exact Found|].
  split; [reflexivity|]. split; [rewrite <- Map in Refresh; exact Refresh|reflexivity].
Qed.

Theorem bounded_trace_acquire points program call run n stop pid parent ep b base k rb ev actor who task code :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  at_control pid parent ep b base (acquire k (ptr rb) ev actor who task code b) (at_state run n) ->
  exists j t i, (n <= j < t)%nat /\ (t < stop)%nat /\ count_read run j pid b base i /\
    at_control pid parent ep b base (check_index k (ptr rb) ev actor who task code b i) (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Start.
  destruct (bounded_phase_selects _ _ _ _ _ _ _ _ Exec Time Start (at_control_peer points program _ _ _ _ _ _)
    (fun H => End (control_running _ _ _ _ _ _ _ H))) as (j & event & Bounds & At & Action & Selected & Move).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (selected_trace_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked At Action Selected Clean Move)
    as (i & Read & Reply).
  destruct (bounded_control_path _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 Bounds) End
    (TraceLockedEntry.trace_count_guard_path _ k (ptr rb) ev actor who task code b i) Reply) as (t & Order & Next).
  exists j, t, i. split; [lia|]. exact (conj (proj2 Order) (conj Read Next)).
Qed.

Definition locked_cont k rb ev actor who task code sid := TraceCall.trace_locked_cont k
  (PTree.set TraceClight._t'1 (Vint Int.zero)
    (TraceCall.trace_lock_temps (ptr rb) (Vint ev) actor (Vint who) task (Vint code) sid)).

Definition logged_guard k rb ev actor who task code sid b :=
  check_index (locked_cont k rb ev actor who task code sid) (ptr rb) (Vint ev) actor (Vint who) task (Vint code) b.

Theorem bounded_trace_guard points program call run n stop pid parent eb eo b base k rb ev actor who task code sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  eb <> b -> isptr actor -> is_pointer_or_null task -> trace_frame b rb sid R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (Callstate (Ctypes.Internal MainReapReport.log_fn) [ptr rb; Vint ev; actor; Vint who; task; Vint code] k) (at_state run n) ->
  exists j u t after i, (n < j < u)%nat /\ (u < t < stop)%nat /\
    batch_event run j pid sid (IpcMutexEntry.mutex_batch false) Committed /\ count_read run u pid b (m_dry after) i /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (logged_guard k rb ev actor who task code sid b i) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Err Actor Task Frame Own At.
  destruct (bounded_trace_call _ _ _ _ n stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Frame Own At)
    as (l & L & Lock).
  set (lk := TraceCall.trace_lock_cont k (ptr rb) (Vint ev) actor (Vint who) task (Vint code) sid).
  destruct (bounded_mutex _ _ _ _ l stop pid parent eb eo b base lk false sid P Linked Exec Healthy ltac:(lia)
    End Live I Err (proj1 Frame) Own Lock) as (j & r & after & J & T & Event & _ & _ & Valid & Updated & Return).
  pose proof (TraceCall.trace_lock_route_path program k (ptr rb) ev actor who task code sid true Linked
    (fun _ => conj I (conj Actor Task))) as Route.
  destruct (bounded_control_path _ _ _ _ r stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Route Return)
    as (v & V & Locked).
  set (kc := locked_cont k rb ev actor who task code sid).
  pose proof (TraceLockedEntry.trace_locked_acquire_path program kc rb (Vint ev) actor (Vint who) task (Vint code) b Linked)
    as Path.
  assert (Readable : refresh_guard b (m_dry after) (TraceLockedEntry.shared_load rb b)).
  { eapply private_frame_guard; [exact (proj1 Frame)|exact Updated|]. intros jm F. exact (proj1 (proj2 Frame jm F)). }
  destruct (bounded_guarded_path _ _ _ _ v stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Readable Path Locked)
    as (w & W & Acquire).
  destruct (bounded_trace_acquire _ _ _ _ w stop pid parent ep b _ kc rb _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Acquire)
    as (u & t & i & Order & Limit & Load & Guard).
  exists j, u, t, after, i. split; [lia|]. split; [lia|].
  exact (conj Event (conj Load (conj Valid (conj Updated Guard)))).
Qed.
