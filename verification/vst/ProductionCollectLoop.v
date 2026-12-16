From SemFlow Require Import ProductionActionSpan.
From SemFlow Require Import ProductionRootActions ProductionRootSpan.
From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessSleep ProductionControl
  ProductionExecution ProductionLedger ProductionParent ProductionReapReport ProductionReapSlots ProductionSpawn.
From SemFlow Require MainChildEntry MainIpcReturn MainReapStart ProductionComposition ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Record Collector := collector {
  caller : cont; run_addr : block; config_addr : block; flag_addr : block; shared_addr : block;
  pid_addr : block; counts_addr : block; status_addr : block; errno_addr : block; errno_offset : ptrofs
}.

Definition collector_env c := MainChildEntry.child_env (pid_addr c) (counts_addr c) (status_addr c).
Definition collector_errno c := Vptr (errno_addr c) (errno_offset c).
Definition collector_private c :=
  pid_addr c <> shared_addr c /\ config_addr c <> shared_addr c /\ errno_addr c <> shared_addr c /\
  status_addr c <> shared_addr c /\ (align_chunk Mint32 | Ptrofs.unsigned (errno_offset c)).
Definition collector_registers c te :=
  PTree.get _run te = Some (Vptr (run_addr c) Ptrofs.zero) /\
  PTree.get _config te = Some (Vptr (config_addr c) Ptrofs.zero) /\
  PTree.get _all_reaped te = Some (Vptr (flag_addr c) Ptrofs.zero).
Definition collector_frame c slots old R := collect_frame (errno_addr c) (errno_offset c) (pid_addr c)
  (status_addr c) (config_addr c) slots old R.
Definition collector_at call run c jm control n :=
  at_control (root_pid call) None (collector_errno c) (shared_addr c) (m_dry jm) control (at_state run n).

(* R can include the caller's private stack and the current producer counters.
   A loop boundary refers to the very next wait or to the all_reaped store. *)
Definition collect_boundary call run c slots R n :=
  ledger (root_pid call) (outstanding slots) (at_state run n) /\
  exists te jm old, collector_registers c te /\ private_to (shared_addr c) R /\
    (collector_frame c slots old R * TT)%logic (m_phi jm) /\
    collector_at call run c jm
      (match outstanding slots with
       | [] => State MainIpcReturn.linked_run_children MainReapStart.collect_finish (caller c) (collector_env c) te
       | _ :: _ => MainReapStart.at_first_waitpid (caller c) (collector_env c) te
                     (Zlength (outstanding slots)) (status_addr c)
       end) n.

Definition report_site call run c slots R i child t :=
  let next := upd_Znth i slots None in
  ledger (root_pid call) (outstanding next) (at_state run t) /\
  exists te jm, collector_registers c te /\ PTree.get _index te = Some (counter i) /\
    PTree.get _pid__1 te = Some (pid_result child) /\
    PTree.get _remaining te = Some (counter (Zlength (outstanding slots))) /\
    private_to (shared_addr c) R /\ (collector_frame c next (Vint Int.zero) R * TT)%logic (m_phi jm) /\
    collector_at call run c jm (report_control (caller c) (pid_addr c) (counts_addr c) (status_addr c)
      te (run_addr c) (config_addr c) i child) t.

Definition collect_events call run n j u t child :=
  (n <= j < u)%nat /\ (u < t)%nat /\
  action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
  action_at run u = Some (KernelEvent (ProcessAction (root_pid call) CStep)).

Theorem fair_collect_report points program call run c ids slots R n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> Zlength ids <= 32 -> tracks_forks ids slots -> outstanding slots <> [] ->
  collect_boundary call run c slots R n ->
  exists j u t i child, collect_events call run n j u t child /\ root_gap run (root_pid call) (status_addr c) n t /\
    0 <= i < Zlength slots /\ Znth i slots = Some child /\ report_site call run c slots R i child t.
Proof.
  intros Linked Exec Allowed Healthy (Table & Cfg & Err & Status & Align) Count (Length & Unique & Fits & At)
    More (Ledger & te & jm & old & (Run & Config & Flag) & Private & Own & Wait).
  assert (Ready : collector_at call run c jm (MainReapStart.at_first_waitpid (caller c) (collector_env c) te
    (Zlength (outstanding slots)) (status_addr c)) n) by (destruct (outstanding slots); [contradiction|exact Wait]).
  destruct (fair_parent_collects_and_reports points program call run n (errno_addr c) (errno_offset c) (shared_addr c)
    (caller c) (pid_addr c) (counts_addr c) (status_addr c) (run_addr c) (config_addr c) te
    (Zlength (outstanding slots)) slots jm old R Linked Exec Allowed Healthy Table Cfg Err Status Align Private Run Config
    ltac:(lia) Unique Fits Own Ledger Ready) as
    (j & child & m & Time & Before & Event & Member & u & t & i & temps & after & Times & After & Clear & Range & Entry & Removed &
      Final & Run' & Config' & Index & Pid & Remaining & Kept & Cells & Report).
  assert (Flag' : PTree.get _all_reaped temps = Some (Vptr (flag_addr c) Ptrofs.zero)) by
    (rewrite Kept; [exact Flag|cbn; intuition discriminate]).
  exists j, u, t, i, child. split; [unfold collect_events; repeat split; auto; lia|].
  split; [exact (root_gap_join _ _ _ _ _ _ Before (root_gap_local _ _ _ _ _ After))|].
  refine (conj Range (conj Entry (conj Final _))). exists temps, after.
  exact (conj (conj Run' (conj Config' Flag')) (conj Index (conj Pid (conj Remaining (conj Private (conj Cells Report)))))).
Qed.

Section Loop.
Context (call : Invocation) (run : ConcreteRun) (c : Collector) (ids : list positive)
  (launch : Z -> positive -> nat -> Prop) (start finish : nat)
  (payload : list (option positive) -> mpred)
  (effect : list (option positive) -> Z -> positive -> nat -> nat -> nat -> nat -> Prop).

(* One call contract for publication, optional closure, and the back edge.
   The effect can retain the publication point and its worker history. *)
Definition loop_guard := list (option positive) -> nat -> Prop.
Definition guard_gap (inv : loop_guard) := forall slots n t,
  inv slots n -> (n <= t)%nat -> root_gap run (root_pid call) (status_addr c) n t -> inv slots t.

Definition report_resume (inv : loop_guard) := forall slots n j u t i child forked,
  inv slots t ->
  (finish <= n)%nat -> tracks_forks ids slots -> 0 <= i < Zlength slots -> Znth i slots = Some child ->
  (start <= forked < finish)%nat -> launch i child forked -> collect_events call run n j u t child ->
  report_site call run c slots (payload slots) i child t ->
  exists v, (t <= v)%nat /\ effect slots i child forked j t v /\ inv (upd_Znth i slots None) v /\
    collect_boundary call run c (upd_Znth i slots None) (payload (upd_Znth i slots None)) v.

Inductive collection : list (option positive) -> nat -> list positive -> list (option positive) -> nat -> Prop :=
| Collected slots n : outstanding slots = [] -> collect_boundary call run c slots (payload slots) n ->
    collection slots n [] slots n
| CollectedOne slots n j u t v i child forked rest final last :
    0 <= i < Zlength slots -> Znth i slots = Some child -> (start <= forked < finish)%nat ->
    launch i child forked -> collect_events call run n j u t child -> root_gap run (root_pid call) (status_addr c) n t ->
    report_site call run c slots (payload slots) i child t ->
    (t <= v)%nat -> effect slots i child forked j t v -> collection (upd_Znth i slots None) v rest final last ->
    collection slots n (child :: rest) final last.

Theorem fair_collect_loop points program inv :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> Zlength ids <= 32 -> launch_history launch start ids finish -> guard_gap inv -> report_resume inv ->
  forall slots n, (finish <= n)%nat -> tracks_forks ids slots -> inv slots n -> collect_boundary call run c slots (payload slots) n ->
    exists order final last, collection slots n order final last /\ Permutation (outstanding slots) order /\
      (n <= last)%nat /\ tracks_forks ids final /\ outstanding final = [] /\
      collect_boundary call run c final (payload final) last.
Proof.
  intros Linked Exec Allowed Healthy Private Count History Gap Resume slots n.
  remember (length (outstanding slots)) as fuel eqn:Size. revert slots n Size.
  induction fuel as [|fuel IH]; intros slots n Size Later Tracked Prior Head.
  - assert (Empty : outstanding slots = []) by (apply length_zero_iff_nil; lia).
    exists [], slots, n. split; [now constructor|]. split; [rewrite Empty; apply Permutation_refl|].
    exact (conj (Nat.le_refl n) (conj Tracked (conj Empty Head))).
  - assert (More : outstanding slots <> []) by (intro Empty; rewrite Empty in Size; discriminate Size).
    destruct (fair_collect_report _ _ _ _ _ _ _ _ _ Linked Exec Allowed Healthy Private Count Tracked More Head)
      as (j & u & t & i & child & Events & Quiet & Range & Entry & Report).
    destruct (slot_launch _ _ _ _ _ _ _ History Tracked Range Entry) as (forked & Time & Launch).
    assert (At : inv slots t) by (eapply Gap; [exact Prior|destruct Events as (A & B & _); lia|exact Quiet]).
    destruct (Resume _ _ _ _ _ _ _ _ At Later Tracked Range Entry Time Launch Events Report)
      as (v & Advance & Effect & Updated & Next).
    destruct (cleared_slots _ _ _ _ Tracked Range Entry) as (Kept & Decrease & Absent).
    assert (Order : (n <= v)%nat) by (destruct Events as (A & B & _); lia).
    rewrite !Zlength_correct in Decrease.
    destruct (IH (upd_Znth i slots None) v ltac:(lia)
      ltac:(lia) Kept Updated Next) as (rest & final & last & Tail & Perm & End & Done).
    exists (child :: rest), final, last. split; [econstructor 2; eassumption|]. split; [|split; [lia|exact Done]].
    eapply Permutation_trans; [|apply perm_skip; exact Perm].
    rewrite (proj2 (clear_pid_cell slots i child Range Entry (proj1 (proj2 Tracked)))).
    assert (Member : In child (outstanding slots)) by (apply outstanding_iff; rewrite <- Entry; now apply Znth_In).
    pose proof (proj1 (proj2 Tracked)) as Unique. apply in_split in Member as (l & r & Split).
    rewrite Split in Unique |- *. rewrite remove_app. cbn [remove]. destruct (Pos.eq_dec child child) as [_|Bad]; [|contradiction].
    pose proof (NoDup_remove_2 _ _ _ Unique) as Fresh. rewrite !notin_remove by (intro H; apply Fresh; apply in_or_app; auto).
    apply Permutation_sym, Permutation_middle.
Qed.
End Loop.
