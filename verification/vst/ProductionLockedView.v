From Coq Require Import Arith Classical_Prop Lia List PArith.
From compcert Require Import Clight Events Maps Memory.
From compcert Require Smallstep.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProcessSleep ProductionControl
  ClightStackPrivate ProductionMutexSchedule ProductionPrivateReply ProductionExecution ProductionOrdinary ProductionPrivateSteps ProductionPeer ProductionWorkerBound.
From SemFlow Require ClightLocal ProcessLinuxFile ProductionComposition ProductionDiagnostics ProgramLink SharedProjection.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation tick pid := (KernelEvent (ProcessAction pid CStep)).

(* The owner has not crossed another syscall boundary. Other processes
   may take arbitrarily many steps, including blocking and waking. *)
Definition local_interval run pid start n := forall j event,
  start <= j < n -> action_at run j = Some event -> event_process event = Some pid -> event = tick pid /\ c_ticket (at_state run j) pid.

Definition peer_view run pid start stop := forall j event,
  start <= j < stop -> local_interval run pid start j -> action_at run j = Some event ->
  event_process event <> Some pid ->
  visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid).

Definition owner_view run pid start (cut : nat -> Prop) := forall j,
  start <= j -> cut j -> local_interval run pid start j -> holds (host_of (at_state run j)) pid.
Definition protected_view run pid start stop :=
  owner_view run pid start (fun t => t <= stop) /\ peer_view run pid start stop.

(* The left endpoint may be archived. A frame is judged in the memory
   that the scheduler imports, including the actual stack at that point. *)
Definition framed_view_step ge (v : process_view) tr (w : process_view) :=
  ordinary_view_step ge v tr w /\
  forall fresh, import_shared (snd v) (state_mem (fst v)) = Some fresh ->
    forall a, apart_stack below_main a (with_mem (fst v) fresh) ->
    forall whole : Prop, (whole -> forall bytes, snd v <> Some (shared_view a bytes)) ->
    Mem.unchanged_on (protected_bytes whole a) fresh (state_mem (fst w)).

Lemma unchanged_view_path ge s t region : ProcessLinuxFile.unchanged_c_steps ge s t ->
  import_shared region (state_mem s) = Some (state_mem s) ->
  Smallstep.star framed_view_step ge (s, region) E0 (t, region).
Proof.
  induction 1 as [s|s mid t (Step & Same) Tail IH]; intro Import.
  - apply Smallstep.star_refl.
  - eapply Smallstep.star_left with (s2:=(mid,region)) (t1:=E0) (t2:=E0); [|apply IH; now rewrite <- Same|reflexivity].
    split.
    + eapply OrdinaryViewStep with (synchronized:=state_mem s); [exact Import| |rewrite <- Same; exact (shared_snapshot_round_trip _ _ _ Import)].
      replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
    + cbn [fst snd]. intros fresh Sync a _ whole _. rewrite Import in Sync. injection Sync as <-.
      rewrite Same. apply Mem.unchanged_on_refl.
Qed.

Definition exact_view pid parent ep (v : process_view) s :=
  current_process s pid = Some (process parent ep (Running (fst v))) /\
  PTree.get pid (pending_sleeps (runtime s)) = None /\
  visible_mapping s (Some pid) = snd v.

Lemma local_interval_step run pid start j :
  local_interval run pid start j ->
  (forall event, action_at run j = Some event -> event_process event = Some pid -> event = tick pid /\ c_ticket (at_state run j) pid) ->
  local_interval run pid start (S j).
Proof.
  intros Before Last i event Range. destruct (Nat.eq_dec i j) as [->|Other].
  - apply Last.
  - apply Before. lia.
Qed.

(* The scheduler refreshes the archived memory before the first step.
   A nonempty path can thus start from the imported VST snapshot. *)
Lemma archived_view_path ge c archived synced v last :
  memory_parametric c -> import_shared (Some v) archived = Some synced ->
  import_shared (Some v) synced = Some synced -> (c synced, Some v) <> last ->
  Smallstep.star framed_view_step ge (c synced, Some v) E0 last ->
  Smallstep.star framed_view_step ge (c archived, Some v) E0 last.
Proof.
  intros Param Refresh Current Different Path.
  inversion Path as [|src tr mid tr' dst total Move Tail Cat]; subst; [contradiction|].
  destruct Move as [Move Frame]. inversion Move as [s t reg reg' m Import Step Export]; subst.
  rewrite (proj1 (Param synced)), Current in Import. injection Import as <-.
  eapply Smallstep.star_left with (t1 := E0); [|exact Tail|exact Cat].
  split.
  2: { cbn [fst snd] in Frame |- *. intros fresh Sync. rewrite (proj1 (Param archived)), Refresh in Sync.
       injection Sync as <-. rewrite (proj2 (Param archived) synced), <- (proj2 (Param synced) synced).
       apply Frame. now rewrite (proj1 (Param synced)). }
  eapply OrdinaryViewStep with (synchronized := synced).
  - now rewrite (proj1 (Param archived)).
  - rewrite (proj2 (Param archived) synced). now rewrite (proj2 (Param synced) synced) in Step.
  - exact Export.
Qed.

(* A worker's exit or next commit bounds its replay. For main each
   proposed transition must instead witness readiness under fair scheduling. *)
Definition view_progress program ext call run pid (cut : nat -> Prop) :=
  (exists stop, cut = (fun t => t <= stop) /\ private_deadline run pid stop) \/
  (cut = (fun _ => True) /\ pid = root_pid call /\ fairly_scheduled program ext call run).

Definition guarded_view run pid start (cut : nat -> Prop) := owner_view run pid start cut /\ forall j event,
  start <= j -> cut (S j) -> local_interval run pid start j -> action_at run j = Some event ->
  event_process event <> Some pid ->
  visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid).

Lemma cut_prefix program ext call run pid cut :
  view_progress program ext call run pid cut -> forall n t, n <= t -> cut t -> cut n.
Proof. intros [(stop & -> & _)|(-> & _)] n t Time Limit; [lia|exact I]. Qed.

Lemma bounded_guarded_view run pid start stop :
  protected_view run pid start stop -> guarded_view run pid start (fun t => t <= stop).
Proof. intros [Owner Stable]. split; [exact Owner|]. intros j event Time Limit. apply Stable. lia. Qed.

Lemma view_prefix points program call run start n stop pid parent ep v :
  execution program (linux points) call run -> start <= n <= stop -> peer_view run pid start stop ->
  local_interval run pid start n -> exact_view pid parent ep v (at_state run n) ->
  (local_interval run pid start stop /\ exact_view pid parent ep v (at_state run stop)) \/
  exists j event, n <= j < stop /\ local_interval run pid start j /\ exact_view pid parent ep v (at_state run j) /\
    action_at run j = Some event /\ event_process event = Some pid /\
    production_step program (linux points) (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec (From & Time) Stable Local Here.
  assert (Claim : forall t, n <= t -> t <= stop ->
    (local_interval run pid start t /\ exact_view pid parent ep v (at_state run t)) \/
    exists j event, n <= j < t /\ local_interval run pid start j /\ exact_view pid parent ep v (at_state run j) /\
      action_at run j = Some event /\ event_process event = Some pid /\
      production_step program (linux points) (at_state run j) event (at_state run (S j))).
  { intros t H. induction H as [|t H IH]; intro Limit; [now left|].
    destruct (IH ltac:(lia)) as [(Prefix & At)|(j & event & Bounds & Rest)]; [|right; exists j, event; split; [lia|exact Rest]].
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
    - assert (Dec : {event_process event = Some pid} + {event_process event <> Some pid}) by (decide equality; apply Pos.eq_dec).
      destruct Dec as [Self|Other].
      + right. exists t, event. split; [lia|exact (conj Prefix (conj At (conj Action (conj Self (proj2 Step)))))].
      + left. split; [apply local_interval_step; [exact Prefix|congruence]|].
        destruct At as (Found & Idle & Map).
        destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ (proj2 Step) Other Found eq_refl) as (Next & Sleeps).
        unfold exact_view. rewrite Sleeps, (Stable t event ltac:(lia) Prefix Action Other). auto.
    - left. split; [apply local_interval_step; [exact Prefix|congruence]|now rewrite (proj1 Step)]. }
  exact (Claim stop Time (le_n stop)).
Qed.

Theorem bounded_view_selects points program call run start n stop pid parent ep v :
  execution program (linux points) call run -> start <= n <= stop -> ~ running_at pid (at_state run stop) ->
  protected_view run pid start stop -> local_interval run pid start n -> exact_view pid parent ep v (at_state run n) ->
  exists j event, n <= j < stop /\ local_interval run pid start j /\ exact_view pid parent ep v (at_state run j) /\
    action_at run j = Some event /\ event_process event = Some pid /\
    production_step program (linux points) (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec (From & Time) End Stable Local Here.
  destruct (view_prefix _ _ _ _ _ _ _ _ _ _ _ Exec (conj From Time) (proj2 Stable) Local Here) as [(_ & Found & _)|Result]; [|exact Result].
  exfalso. apply End. eexists _, _. exact (conj Found eq_refl).
Qed.

Theorem progress_view_selects points program call run start n cut pid parent ep v :
  execution program (linux points) call run -> view_progress program (linux points) call run pid cut ->
  start <= n -> cut n -> guarded_view run pid start cut -> local_interval run pid start n ->
  exact_view pid parent ep v (at_state run n) ->
  (forall s, pid = root_pid call -> exact_view pid parent ep v s ->
    ~ returned call s /\ pid_enabled program (linux points) pid s) ->
  exists j event, n <= j /\ cut j /\ (event = tick pid -> c_ticket (at_state run j) pid -> cut (S j)) /\ local_interval run pid start j /\ exact_view pid parent ep v (at_state run j) /\
    action_at run j = Some event /\ event_process event = Some pid /\
    production_step program (linux points) (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec [(stop & -> & End)|(-> & Root & Fair)] From Time [_ Stable] Local At Ready.
  - destruct (view_prefix _ _ _ _ start n stop _ _ _ _ Exec (conj From Time)
      ltac:(intros j e B; apply Stable; lia) Local At) as [(Before & Here)|(j & event & Bounds & Rest)].
    + destruct End as [Gone|(event & Action & Actor & Bad)].
      * exfalso. apply Gone. destruct Here as (Found & _). eexists _, _. exact (conj Found eq_refl).
      * pose proof (proj2 Exec stop) as Step. rewrite Action in Step.
        exists stop, event.
        split; [exact Time|]. split; [lia|]. split; [intros -> Cert; contradiction (Bad Cert)|].
        exact (conj Before (conj Here (conj Action (conj Actor (proj2 Step))))).
    + exists j,event. split; [lia|]. split; [lia|]. exact (conj (fun _ _ => proj2 Bounds) Rest).
  - apply NNPP. intro Never.
    assert (Pending : forall t, n <= t -> local_interval run pid start t /\ exact_view pid parent ep v (at_state run t)).
    { intros t T. destruct (view_prefix _ _ _ _ start n t _ _ _ _ Exec (conj From T)
        ltac:(intros j e B; apply Stable; [lia|exact I]) Local At) as [Here|(j & event & Bounds & Rest)]; [exact Here|].
      exfalso. apply Never. exists j,event. exact (conj (proj1 Bounds) (conj I (conj (fun _ _ => I) Rest))). }
    destruct (Fair pid n) as [(j & J & Done)|(j & e & J & Act & Sel)].
    + intros j J _. exact (proj2 (Ready _ Root (proj2 (Pending j J)))).
    + exact (proj1 (Ready _ Root (proj2 (Pending j J))) Done).
    + pose proof (proj2 Exec j) as Step. rewrite Act in Step. destruct (Pending j J) as (L & H).
      apply Never. exists j,e. exact (conj J (conj I (conj (fun _ _ => I) (conj L (conj H (conj Act (conj Sel (proj2 Step)))))))).
Qed.

(* Replay the given path inside the given execution. Only the selected
   thread's steps are forced. Its own writes are exported at every step. *)
Theorem progress_view_path points program call run start cut pid parent ep first last :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  ProductionComposition.fault_free run -> view_progress program (linux points) call run pid cut -> guarded_view run pid start cut ->
  Smallstep.star framed_view_step (globalenv program) first E0 last ->
  forall n, start <= n -> cut n -> local_interval run pid start n -> snd first <> None ->
    exact_view pid parent ep first (at_state run n) ->
    exists t, n <= t /\ cut t /\ (n = t -> first = last) /\ local_interval run pid start t /\
      exact_view pid parent ep last (at_state run t).
Proof.
  intros Linked Exec Healthy Progress Stable.
  refine (@Smallstep.star_E0_ind Clight.genv process_view framed_view_step (globalenv program)
    (fun first last => forall n, start <= n -> cut n -> local_interval run pid start n -> snd first <> None ->
      exact_view pid parent ep first (at_state run n) ->
      exists t, n <= t /\ cut t /\ (n = t -> first = last) /\ local_interval run pid start t /\
        exact_view pid parent ep last (at_state run t)) _ _ first last).
  - intros v n From Time Local Here At. exists n. auto.
  - intros [st region] [next view] target [Move Frame] IH n From Time Local Mapped At.
    assert (Ready : forall s, pid = root_pid call -> exact_view pid parent ep (st,region) s ->
      ~ returned call s /\ pid_enabled program (linux points) pid s).
    { intros s Root (Found & Idle & Map). cbn [fst snd] in Found, Map. split.
      - intros (status & pr & m & Present & _ & Return). rewrite Root in Found.
        assert (pr = process parent ep (Running st)) as -> by congruence.
        change (Running st = Running (Returnstate (Values.Vint status) Kstop m)) in Return.
        injection Return as ->. inversion Move; subst.
        match goal with H : ClightLocal.ordinary_step _ _ _ |- _ => inversion H end.
      - rewrite <- Map in Move. eexists _, _. split; [|exact (ordinary_view_enables_production _ _ _ _ _ _ _ _ Linked Found eq_refl Idle Move)].
        reflexivity. }
    destruct (progress_view_selects _ _ _ _ _ _ _ _ _ _ _ Exec Progress From Time Stable Local At Ready)
      as (j & event & Bounds & Cut & Limit & Prefix & (Found & Idle & Map) & Action & Self & Step).
    cbn [fst snd] in Found, Map, Mapped. destruct region as [v|]; [|contradiction].
    assert (View : view <> None).
    { inversion Move as [s t reg reg' synced Import Ordinary Export]; subst.
      cbn [export_shared] in Export. destruct (Mem.loadbytes _ _ _ _) in Export; cbn in Export; congruence. }
    destruct view as [[b bytes]|]; [|contradiction].
    assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
    rewrite <- Map in Move.
    destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found eq_refl Idle Move Step Self Clean) as (-> & After).
    assert (Cert : c_ticket (at_state run j) pid).
    { split; [|left; exact (proj1 Stable j ltac:(lia) Cut Prefix)].
      eapply ordinary_ticket; [exact Linked|exact Found|reflexivity|exact Move|].
      intros fresh Sync a Valid Stack whole Permit. rewrite Map in Sync, Permit. cbn [fst snd] in Frame.
      apply (Frame fresh Sync a); [now destruct st|].
      intros All bs Eq. exact (Permit All bs Eq (proj1 Stable j ltac:(lia) Cut Prefix)). }
    specialize (Limit eq_refl Cert).
    assert (Resumed : exact_view pid parent ep (next, Some (shared_view b bytes)) (at_state run (S j))).
    { rewrite After. unfold exact_view. cbn [fst snd].
      split; [apply ordinary_resume_process|]. split.
      - unfold ordinary_resume, runtime_for. cbn [project_kernel merge_runtime pending_sleeps runtime].
        destruct (uses_shared_view _ _); exact Idle.
      - apply resumed_visible. unfold visible_mapping in Map. destruct uses_shared_view; [reflexivity|discriminate]. }
    assert (More : local_interval run pid start (S j)) by (apply local_interval_step; [exact Prefix|intros; split; [congruence|exact Cert]]).
    destruct (IH (S j) ltac:(lia) Limit More ltac:(discriminate) Resumed) as (u & U & B & _ & Rest).
    exists u. split; [lia|]. split; [exact B|]. split; [lia|exact Rest].
Qed.

(* Replay the given path inside the given execution. Only the selected
   thread's steps are forced. Its own writes are exported at every step. *)
Theorem bounded_view_path points program call run start stop pid parent ep first last :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  ProductionComposition.fault_free run -> ~ running_at pid (at_state run stop) -> protected_view run pid start stop ->
  Smallstep.star framed_view_step (globalenv program) first E0 last ->
  forall n, start <= n <= stop -> local_interval run pid start n -> snd first <> None ->
    exact_view pid parent ep first (at_state run n) ->
    exists t, n <= t < stop /\ (n = t -> first = last) /\ local_interval run pid start t /\
      exact_view pid parent ep last (at_state run t).
Proof.
  intros Linked Exec Healthy End Stable.
  intros Path n Time Local Map At.
  destruct (progress_view_path _ _ _ _ start (fun t => t <= stop) pid parent ep _ _ Linked Exec Healthy
    (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_guarded_view _ _ _ _ Stable) Path n
    (proj1 Time) (proj2 Time) Local Map At) as (u & U & Limit & Zero & More & Last).
  assert (u <> stop) by (intro Eq; subst u; apply End; eexists _, _; exact (conj (proj1 Last) eq_refl)).
  exists u. split; [lia|auto].
Qed.

Theorem progress_locked_call points program call run n (cut : nat -> Prop) pid parent ep b base c bytes synced last :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  ProductionComposition.fault_free run -> cut n -> view_progress program (linux points) call run pid cut ->
  guarded_view run pid n cut -> at_control pid parent ep b base c (at_state run n) ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) base = Some synced -> memory_parametric c ->
  (forall m, c m <> fst last) ->
  Smallstep.star framed_view_step (globalenv program) (c synced, Some (shared_view b bytes)) E0 last ->
  exists t, n < t /\ cut t /\ local_interval run pid n t /\ exact_view pid parent ep last (at_state run t).
Proof.
  intros Linked Exec Healthy Time Progress Stable (old & current & m & Found & Idle & Map & Size & Import)
    Visible Refresh Param Different Path.
  assert (current = bytes) as -> by congruence.
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Reload).
  assert (fresh = synced) as -> by congruence.
  destruct (SharedProjection.import_new_backing _ _ bytes _ _ eq_refl Refresh) as (same & Direct' & Current).
  assert (same = synced) as -> by congruence.
  assert (Distinct : forall mem, (c mem, Some (shared_view b bytes)) <> last).
  { intros mem Eq. apply (Different mem). exact (f_equal fst Eq). }
  pose proof (archived_view_path _ _ _ _ _ _ Param Reload Current (Distinct _) Path) as Actual.
  destruct (progress_view_path _ _ _ _ n cut pid parent ep _ _ Linked Exec Healthy Progress Stable Actual n
    (le_n n) Time ltac:(intros j event Range; lia) ltac:(discriminate) (conj Found (conj Idle Visible)))
    as (t & Bounds & Limit & Zero & Result).
  exists t. split; [|exact (conj Limit Result)]. assert (n <> t) by (intro Eq; exact (Distinct m (Zero Eq))). lia.
Qed.

Theorem bounded_locked_call points program call run n stop pid parent ep b base c bytes synced last :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  ProductionComposition.fault_free run -> n <= stop -> ~ running_at pid (at_state run stop) ->
  protected_view run pid n stop -> at_control pid parent ep b base c (at_state run n) ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) base = Some synced -> memory_parametric c ->
  (forall m, c m <> fst last) ->
  Smallstep.star framed_view_step (globalenv program) (c synced, Some (shared_view b bytes)) E0 last ->
  exists t, n < t < stop /\ local_interval run pid n t /\ exact_view pid parent ep last (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Stable At Visible Refresh Param Different Path.
  destruct (progress_locked_call _ _ _ _ n (fun t => t <= stop) pid parent ep b base c bytes synced last
    Linked Exec Healthy Time (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_guarded_view _ _ _ _ Stable)
    At Visible Refresh Param Different Path) as (t & T & Limit & Local & Here).
  assert (t <> stop) by (intro Eq; subst t; apply End; eexists _, _; exact (conj (proj1 Here) eq_refl)).
  exists t. split; [lia|auto].
Qed.
