From Coq Require Import Bool Lia List PArith Relation_Operators.
From compcert Require Import Clight Events Maps Memory.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionExecution ProductionOrdinary ProductionPeer.
From SemFlow Require ClightLocal ProcessSequential ProductionComposition ProductionDiagnostics ProductionProgress
  ProductionUnmap ProgramLink SharedProjection.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition local_step_contract program ext pid (P Q : ProductionState -> Prop) :=
  forall s, P s -> exists p source next view,
    current_process s pid = Some p /\ life p = Running source /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    ProcessSequential.ordinary_view_step (globalenv program)
      (source, visible_mapping s (Some pid)) E0 (next, view) /\
    Q (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view)).

Theorem fair_local_contract program ext call run n pid P Q :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.fault_free run -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  local_step_contract program ext pid P Q ->
  (exists j, (n <= j)%nat /\ P (at_state run j) /\ returned call (at_state run j)) \/
  exists j, (n <= j)%nat /\ P (at_state run j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    Q (at_state run (S j)).
Proof.
  intros Linked Exec Fair Healthy Start Peers Contract.
  assert (Enabled : forall s, P s -> pid_enabled program ext pid s).
  { intros s Here. destruct (Contract s Here) as (p & source & next & view & Found & Live & Idle & Move & _).
    eexists _, _. split; [|exact (ordinary_view_enables_production _ ext _ _ _ _ _ _ Linked Found Live Idle Move)].
    reflexivity. }
  destruct (ProductionProgress.fair_phase_selects_or_returns _ _ _ _ _ _ P Exec Fair Start Enabled Peers)
    as [Done|(j & event & Later & Here & Action & Selected & Step)]; [now left|].
  destruct (Contract _ Here) as (p & source & next & view & Found & Live & Idle & Move & Post).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Selected Clean) as (-> & After).
  right. exists j. rewrite After. auto.
Qed.

Lemma resumed_visible ext s pid p st b bytes :
  uses_shared_view s (Some pid) = true ->
  visible_mapping (project_kernel ext s (ProcessAction pid CStep)
    (ordinary_resume s pid p st (Some (shared_view b bytes)))) (Some pid) = Some (shared_view b bytes).
Proof.
  intro Uses. set (r := ordinary_resume s pid p st (Some (shared_view b bytes))).
  change ((if uses_shared_view s (Some pid) then mapping (timed_process_host (merge_runtime s (Some pid) r))
    else None) = Some (shared_view b bytes)). rewrite Uses. unfold merge_runtime. cbn [timed_process_host host_mapping mapping].
  destruct (root_mapping_detached s) eqn:Detached; [|reflexivity].
  assert (Active : has_running_child (launch s) (timed_process_host r) = true).
  { apply ProductionUnmap.running_child_characterizes_mapping_retention.
    exists pid, (process (parent_pid p) (errno_cell p) (Running st)), st.
    split; [|split; [apply PTree.gss|reflexivity]]. intro Eq.
    unfold uses_shared_view in Uses. rewrite Detached, Eq, Pos.eqb_refl in Uses. discriminate. }
  unfold retain_child_mapping. now rewrite Active, Uses.
Qed.

(* The original private memory stays fixed throughout the path. The local
   copy and the currently published image may be from different steps. *)
Definition at_control pid parent ep b base (c : control) s :=
  exists old current archived,
    current_process s pid = Some (process parent ep (Running (c archived))) /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    visible_mapping s (Some pid) = Some (shared_view b current) /\ length old = length current /\
    import_shared (Some (shared_view b old)) base = Some archived.

Lemma at_control_peer points program pid parent ep b base c s event s' :
  at_control pid parent ep b base c s -> production_step program (linux points) s event s' ->
  event_process event <> Some pid -> at_control pid parent ep b base c s'.
Proof.
  intros (old & current & m & Found & Idle & Map & Size & Import) Step Other.
  destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Other Found eq_refl) as (At & Sleeps).
  destruct (linux_step_frames_peer_backing _ _ _ _ _ _ _ _ Step Other Found eq_refl b current Map) as (next & View & Len).
  exists old, next, m. rewrite Sleeps. exact (conj At (conj Idle (conj View (conj (eq_trans Size Len) Import)))).
Qed.

Definition refresh_guard b base (P : mem -> Prop) := forall bytes m,
  import_shared (Some (shared_view b bytes)) base = Some m -> P m.

Lemma guarded_step_contract program ext pid parent ep b base c d P :
  refresh_guard b base P -> guarded_step (globalenv program) P c d ->
  local_step_contract program ext pid (at_control pid parent ep b base c) (at_control pid parent ep b base d).
Proof.
  intros Guard (Step & Source & Target) s (old & current & m & Found & Idle & Map & Size & Import).
  destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
  set (region := Some (shared_view b current)) in *.
  exists (process parent ep (Running (c m))), (c m), (d fresh), region.
  refine (conj Found (conj eq_refl (conj Idle (conj _ _)))).
  - rewrite Map. eapply ProcessSequential.OrdinaryViewStep with (synchronized := fresh).
    + now rewrite (proj1 (Source m)).
    + rewrite (proj2 (Source m) fresh). apply Step. exact (Guard _ _ Direct).
    + rewrite (proj1 (Target fresh)). exact (ProcessCore.shared_snapshot_round_trip _ _ _ Refresh).
  - exists current, current, fresh. split.
    { exact (ordinary_resume_process ext s pid (process parent ep (Running (c m))) (d fresh) region). }
    split.
    + unfold ordinary_resume, runtime_for. cbn [project_kernel merge_runtime pending_sleeps runtime].
      destruct (uses_shared_view s (Some pid)); exact Idle.
    + split; [|now split]. apply resumed_visible. unfold visible_mapping in Map.
      destruct uses_shared_view; [reflexivity|discriminate].
Qed.

Lemma pure_step_contract program ext pid parent ep b base c d :
  control_step (globalenv program) c d ->
  local_step_contract program ext pid (at_control pid parent ep b base c) (at_control pid parent ep b base d).
Proof.
  intros (Step & Source & Target). eapply guarded_step_contract with (P := fun _ => True).
  - intros ? ? ?. exact I.
  - split; [intros; apply Step|now split].
Qed.

(* A root-local segment may interleave with any peer action. A frame can
   remember the unreaped children without freezing their control states. *)
Definition local_frame program ext pid (F : ProductionState -> Prop) := forall s event s',
  F s -> production_step program ext s event s' ->
  (event_process event <> Some pid \/ event = KernelEvent (ProcessAction pid CStep)) -> F s'.

Theorem fair_root_contract program ext call run n P Q F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.fault_free run -> local_frame program ext pid F -> F (at_state run n) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  local_step_contract program ext pid P Q ->
  exists j, (n <= j)%nat /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Start Peers Contract.
  assert (Framed : local_step_contract program ext pid (fun s => F s /\ P s) (fun s => F s /\ Q s)).
  { intros s [Inv Here]. destruct (Contract s Here) as (p & st & next & view & Found & Live & Idle & Move & Post).
    exists p, st, next, view. refine (conj Found (conj Live (conj Idle (conj Move (conj _ Post))))).
    eapply Stable; [exact Inv|exact (ordinary_view_enables_production _ ext _ _ _ _ _ _ Linked Found Live Idle Move)|now right]. }
  destruct (fair_local_contract program ext call run n pid (fun s => F s /\ P s) (fun s => F s /\ Q s)
    Linked Exec Fair Healthy (conj Frame Start)
    (fun s event s' H Step Other => conj (Stable s event s' (proj1 H) Step (or_introl Other))
      (Peers s event s' (proj2 H) Step Other)) Framed)
    as [(j & _ & [_ Here] & status & p & m & At & _ & End)|(j & Later & _ & Action & Post)].
  - destruct (Contract _ Here) as (pr & source & next & view & Found & Live & _ & Move & _).
    unfold pid in Found. assert (pr = p) as -> by congruence.
    assert (source = Returnstate (Values.Vint status) Kstop m) as -> by congruence.
    inversion Move; subst. match goal with H : ClightLocal.ordinary_step _ _ _ |- _ => inversion H end.
  - exists j. auto.
Qed.

Theorem fair_root_guarded_path points program call run n ep b base c d P F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) -> refresh_guard b base P ->
  guarded_path (globalenv program) P c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, (n <= j)%nat /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Guard Path. revert n Frame.
  induction Path as [c|c mid d Step Tail IH]; intros n Frame Start.
  - exists n. auto.
  - destruct (fair_root_contract program _ call run n _ _ _ Linked Exec Fair Healthy Stable Frame Start
      (at_control_peer points program pid None ep b base c)
      (guarded_step_contract program (linux points) pid None ep b base c mid P Guard Step))
      as (j & Later & Action & Kept & Next).
    destruct (IH (S j) Kept Next) as (k & K & End). exists k. split; [lia|exact End].
Qed.

Theorem fair_root_control_path points program call run n ep b base c d F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  control_path (globalenv program) c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, (n <= j)%nat /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Path Start.
  exact (fair_root_guarded_path _ _ _ _ _ _ _ _ _ _ (fun _ => True) _ Linked Exec Fair Healthy Stable Frame
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Start).
Qed.

Definition live_at_return call run pid parent ep n := exists j st,
  (n <= j)%nat /\ returned call (at_state run j) /\ current_process (at_state run j) pid = Some (process parent ep (Running st)).

Theorem fair_control_path points program call run n pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  control_path (globalenv program) c d -> at_control pid parent ep b base c (at_state run n) ->
  live_at_return call run pid parent ep n \/
  exists j, (n <= j)%nat /\ at_control pid parent ep b base d (at_state run j).
Proof.
  intros Linked Exec Fair Healthy Path. revert n.
  induction Path as [c|c mid d Step Tail IH]; intros n Start.
  - right. exists n. now split.
  - destruct (fair_local_contract _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Start
      (at_control_peer points program pid parent ep b base c)
      (pure_step_contract program (linux points) pid parent ep b base c mid Step))
      as [(j & Later & (old & current & archived & Found & _) & Done)|(j & Later & _ & Action & Next)].
    + left. exists j, (c archived). auto.
    + destruct (IH (S j) Next) as [(k & st & K & Done & Found)|(k & K & End)].
      * left. exists k, st. split; [lia|auto].
      * right. exists k. split; [lia|exact End].
Qed.
