From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps.
From compcert Require Import Clight Events Maps Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionControl ProductionExecution ProductionLockedView ProductionTraceRelease
  ProductionRunningPool ProductionWorkerBound TraceClight TraceRecordProof TraceRecordWrite.
From SemFlow Require ProcessLinuxFile ProcessProjectionLifecycle ProductionComposition ProductionDiagnostics ProgramLink
  TraceCall TraceLockedEntry TraceRelease WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Local Lemma framed_record ge b i src dst : 0 <= i < trace_cap -> Smallstep.star (record_motion b i) ge src E0 dst ->
  option_map shared_block (snd src) = Some b -> Smallstep.star framed_view_step ge src E0 dst.
Proof.
  intro Space. refine (@Smallstep.star_E0_ind Clight.genv process_view (record_motion b i) ge
    (fun s t => option_map shared_block (snd s) = Some b -> Smallstep.star framed_view_step ge s E0 t) _ _ src dst).
  - intros s _. apply Smallstep.star_refl.
  - intros s mid t (Move & Sync & Block & Edit) Tail Start.
    eapply Smallstep.star_left with (t1:=E0); [|apply Tail; congruence|reflexivity].
    split; [exact Move|]. intros fresh Import a Stack whole Away. rewrite Sync in Import. injection Import as <-.
    destruct Edit as [Same|(actor & id & ch & d & val & Lo & Hi & _ & Store)]; [rewrite Same; apply Mem.unchanged_on_refl|].
    unfold TraceRecordWrite.slot_offset in Store. unfold trace_cap in Space.
    pose proof (size_chunk_pos ch). rewrite ptrofs_add_repr, Ptrofs.unsigned_repr in Store by rep_lia.
    eapply Mem.store_unchanged_on; [exact Store|]. intros off Bound [Eq [All|Range]]; [subst a|lia].
    destruct (snd s) as [[x bs]|]; [|discriminate Start]. injection Start as <-. exact (Away All bs eq_refl).
Qed.

Definition trace_effect b i actor id m final := exists filled,
  record_stores b i actor id m filled /\ Mem.store Mint32 filled b 788 (vint (i+1)) = Some final.

(* Per-row witness retained in complete worker histories. *)
Definition row_write_at run t event pid b i actor id final :=
  exists base bytes synced next, (t < event)%nat /\
    visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) base = Some synced /\
    (forall j, running_family j (host_of (at_state run t)) b bytes (j pid) base) /\
    792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) /\
    trace_effect b i actor id synced (m_dry final) /\
    mapping (host_of (at_state run (S event))) = Some (shared_view b next) /\
    length next = length bytes /\ import_shared (Some (shared_view b next)) (m_dry final) = Some (m_dry final).

Definition row_write run event pid b i actor id final :=
  exists t, row_write_at run t event pid b i actor id final.

(* One guard-to-return rule for every call to trace_locked. The frame
   travels through all field stores and the release of trace_count. *)
Theorem progress_trace_record points program call run n (cut : nat -> Prop) pid parent ep base k rb ab ao b i dash j
    who ev result typ na nb jm bytes F :
  let actor := Vptr ab ao in
  let inputs := trace_record_inputs actor typ b j na nb F in
  let slot := record_slot (ptr b) i actor (record_id j (ptr dash)) who ev result (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cut n -> view_progress program (linux points) call run pid cut -> guarded_view run pid n cut ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) base = Some (m_dry jm) ->
  (trace_count (ptr b) i * (uncommitted (ptr b) i * inputs))%logic (m_phi jm) ->
  at_control pid parent ep b base (TraceLockedEntry.at_trace_count_guard k rb (vint ev) actor (Vint who)
    (task_param j) (Vint result) b i) (at_state run n) ->
  exists event t final, (n < event < t)%nat /\ cut t /\ trace_publication run event pid b i final /\
    trace_effect b i actor (record_id j (ptr dash)) (m_dry jm) (m_dry final) /\
    (exists next, mapping (host_of (at_state run (S event))) = Some (shared_view b next) /\
      length next = length bytes /\ import_shared (Some (shared_view b next)) (m_dry final) = Some (m_dry final)) /\
    visible_mapping (at_state run t) (Some pid) = mapping (host_of (at_state run (S event))) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ (trace_count (ptr b) (i+1) * (slot * inputs))%logic (m_phi final) /\
    local_interval run pid n t /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run t).
Proof.
  intros actor inputs slot Linked Exec Healthy Time Progress Stable Dash IdPtr Space Ev Na Nb Fit Map Import Owned At.
  assert (WriteOwn : (uncommitted (ptr b) i * trace_record_inputs actor typ b j na nb
    (trace_count (ptr b) i * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold inputs, trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel. }
  pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Import) as Synced.
  destruct (linked_trace_guard_writes_record program k rb ab ao b i dash j who ev result typ na nb jm _ _
    Linked Dash IdPtr Space Ev Na Nb Synced WriteOwn)
    as (after & next & regs & Fill & Stores & Shared & Index & Current & Block & Size & Ghost & Updated).
  pose proof (TraceRelease.linked_trace_publish_calls_release program k regs b i (m_dry after) Linked Shared Index Space) as Call.
  pose proof (unchanged_view_path _ _ _ _ Call Current) as CallView.
  pose proof (Smallstep.star_trans (framed_record _ _ _ _ _ Space Fill eq_refl) CallView eq_refl) as Path.
  set (entry := TraceLockedEntry.at_trace_count_guard k rb (vint ev) actor (Vint who) (task_param j) (Vint result) b i) in *.
  set (release := TraceRelease.at_trace_store k regs b i (m_dry after)) in *.
  assert (Different : forall m, entry m <> release).
  { intros m E. exact (eq_ind (entry m) (fun st => match st with State _ _ _ _ _ _ => True | _ => False end) I release E). }
  destruct (progress_locked_call _ _ _ _ n cut pid parent ep b base entry bytes (m_dry jm) (release, Some next)
    Linked Exec Healthy Time Progress Stable At Map Import ltac:(intro; split; reflexivity) Different Path)
    as (u & U & LimitU & Local & Store).
  assert (ReleaseOwn : (trace_count (ptr b) i * (slot * inputs))%logic (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact Updated]. unfold slot, actor, inputs, trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel. }
  destruct (progress_trace_release _ _ _ _ n u cut pid parent ep k regs b i after next actor (record_id j (ptr dash))
    who ev result (kind_byte ev (record_kind j typ)) na nb inputs Linked Exec Healthy ltac:(lia) LimitU Progress Stable Local Block
    ltac:(rewrite Size; exact Fit) Space Current ReleaseOwn Store)
    as (event & t & final & Bounds & Limit & Published & Count & (out & Mapped & Len & Sync) & Returned & Ghost' & Rest).
  exists event, t, final. split; [lia|]. refine (conj Limit (conj Published (conj _ (conj _ (conj Returned (conj (eq_trans Ghost' Ghost) Rest)))))).
  - exists (m_dry after). now split.
  - exists out. exact (conj Mapped (conj (eq_trans Len Size) Sync)).
Qed.

Theorem bounded_trace_record points program call run n stop pid parent ep base k rb ab ao b i dash j
    who ev result typ na nb jm bytes F :
  let actor := Vptr ab ao in
  let inputs := trace_record_inputs actor typ b j na nb F in
  let slot := record_slot (ptr b) i actor (record_id j (ptr dash)) who ev result (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid n stop ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length bytes) ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) base = Some (m_dry jm) ->
  (trace_count (ptr b) i * (uncommitted (ptr b) i * inputs))%logic (m_phi jm) ->
  at_control pid parent ep b base (TraceLockedEntry.at_trace_count_guard k rb (vint ev) actor (Vint who)
    (task_param j) (Vint result) b i) (at_state run n) ->
  exists event t final, (n < event < t)%nat /\ (t < stop)%nat /\ trace_publication run event pid b i final /\
    trace_effect b i actor (record_id j (ptr dash)) (m_dry jm) (m_dry final) /\
    (exists next, mapping (host_of (at_state run (S event))) = Some (shared_view b next) /\
      length next = length bytes /\ import_shared (Some (shared_view b next)) (m_dry final) = Some (m_dry final)) /\
    visible_mapping (at_state run t) (Some pid) = mapping (host_of (at_state run (S event))) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ (trace_count (ptr b) (i+1) * (slot * inputs))%logic (m_phi final) /\
    local_interval run pid n t /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run t).
Proof.
  intros actor inputs slot Linked Exec Healthy Time End Stable Dash IdPtr Space Ev Na Nb Fit Map Import Owned At.
  destruct (progress_trace_record _ _ _ _ n (fun t => (t <= stop)%nat) pid parent ep base k rb ab ao b i dash j
    who ev result typ na nb jm bytes F Linked Exec Healthy Time (or_introl (ex_intro _ stop (conj eq_refl (or_introl End))))
    (bounded_guarded_view _ _ _ _ Stable) Dash IdPtr Space Ev Na Nb Fit Map Import Owned At)
    as (event & t & final & J & T & Rest).
  assert (t <> stop).
  { intro Eq. subst t. destruct Rest as (_ & _ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists event,t,final. split; [exact J|]. split; [lia|exact Rest].
Qed.
