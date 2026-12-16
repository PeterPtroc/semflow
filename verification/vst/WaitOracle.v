From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev WaitStatus MainWait.
From SemFlow Require HeapOracle KernelCalls ProcessLinuxFile ProcessPrivateStore ScalarStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic.
Local Open Scope Z_scope.

Definition wait_call sg args ret cc wanted dst k m :=
  syscall "waitpid"%string sg args ret cc [Vint wanted; dst; Vint Int.zero] k m.

Definition wait_oracle_at jm (h : list WaitAttempt) :=
  hd_error (ghost_of (m_phi jm)) = Some (HeapOracle.oracle_entry (KernelCalls.wait_only h)).

Definition wait_cells dst old ep err (R : mpred) :=
  (data_at Tsh tint old dst * (errno_at ep err * R))%logic.

Definition wait_resources dst old ep err h (R : mpred) :=
  wait_cells dst old ep err (wait_history h * R)%logic.

Definition private_wait_cell region ptr :=
  forall view, region = Some view ->
    exists b ofs, ptr = Vptr b ofs /\ b <> shared_block view.

Definition wait_pids_fit w pid :=
  forall child proc, PTree.get child (processes w) = Some proc ->
    parent_pid proc = Some pid -> Z.pos child <= Int.max_signed.

Definition no_waitable_child w pid wanted :=
  forall child proc, PTree.get child (processes w) = Some proc ->
    parent_pid proc = Some pid -> ~ child_waits_for wanted child.

(* The outcome records which owned zombie supplied the status word, or
   the reason the status cell is left unchanged. *)
Inductive wait_outcome w pid wanted old_errno : KernelEvent -> WaitResult -> int -> Prop :=
| ObservedExit child proc code :
    child <> pid -> PTree.get child (processes w) = Some proc -> parent_pid proc = Some pid ->
    child_waits_for wanted child -> life proc = Zombie (wait_word (ExitedWith code)) ->
    Z.pos child <= Int.max_signed ->
    wait_outcome w pid wanted old_errno
      (Reaped child (wait_word (ExitedWith code))) (Some (child, ExitedWith code)) old_errno
| ObservedInterrupt :
    wait_outcome w pid wanted old_errno (WaitFailed 4) None eintr
| ObservedNoChild :
    no_waitable_child w pid wanted ->
    wait_outcome w pid wanted old_errno (WaitFailed 10) None (Int.repr 10).

Definition wait_host_after w (reply : WaitResult) :=
  match reply with Some (child, _) => after_reap w child | None => w end.

Lemma wait_outcome_valid w pid wanted old event reply err :
  wait_outcome w pid wanted old event reply err -> wait_reply wanted reply err.
Proof. destruct 1; cbn [wait_reply valid_termination eintr]; auto. Qed.

Local Lemma wait_private_store_current region archive jm edited dst value :
  import_shared region archive = Some jm -> private_wait_cell region dst ->
  Mem.storev Mint32 jm dst value = Some edited -> import_shared region edited = Some edited.
Proof.
  intros Imported Private Store. destruct region as [view|]; [|reflexivity].
  destruct (Private view eq_refl) as (b & ofs & -> & Outside).
  eapply ProcessPrivateStore.private_store_keeps_import; eassumption.
Qed.

Local Lemma wait_int_store jm dst (old : val) n (R : mpred) :
  (data_at Tsh tint old dst * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev Mint32 (m_dry jm) dst (Vint n) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh tint (Vint n) dst * R)%logic (m_phi after).
Proof.
  apply (ScalarStore.scalar_store jm tint Mint32 old (Vint n) dst R old (Vint n)
    eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (decode_encode_val_general (Vint n) Mint32 Mint32)).
Qed.

Local Lemma wait_writes_status jm edited dst old ep err raw R :
  wait_cells dst old ep err R (m_phi jm) ->
  Mem.storev Mint32 (m_dry jm) dst (Vint raw) = Some edited ->
  exists after, m_dry after = edited /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    wait_cells dst (Vint raw) ep err R (m_phi after).
Proof.
  intros Owned Store. unfold wait_cells in *.
  destruct (wait_int_store _ _ _ raw _ Owned) as (after & Dry & Ghost & Updated).
  exists after. split; [congruence|auto].
Qed.

Local Lemma wait_writes_errno jm edited p dst old err n R :
  wait_cells dst old (errno_cell p) err R (m_phi jm) -> set_errno p (m_dry jm) n = Some edited ->
  exists after, m_dry after = edited /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    wait_cells dst old (errno_cell p) (Int.repr n) R (m_phi after).
Proof.
  intros Owned Store. unfold wait_cells in *.
  assert (Swap : (errno_at (errno_cell p) err * (data_at Tsh tint old dst * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  destruct (wait_int_store _ _ _ (Int.repr n) _ Swap) as (after & Dry & Ghost & Updated).
  exists after. split; [unfold set_errno, int_arg in Store; congruence |]. split; [exact Ghost |].
  eapply WritevMemory.use_derives; [|exact Updated]. cancel.
Qed.

Local Lemma wait_update_history jm wanted dst old ep reply err h R :
  wait_oracle_at jm h ->
  wait_resources dst (result_status reply old) ep err h R (m_phi jm) ->
  let h' := wait_attempt wanted reply err :: h in
  exists after, m_dry after = m_dry jm /\ wait_oracle_at after h' /\
    wait_resources dst (result_status reply old) ep err h' R (m_phi after).
Proof.
  cbn zeta. intros Oracle Own.
  set (Keep := wait_cells dst (result_status reply old) ep err R).
  assert (Frame : (wait_history h * Keep)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold Keep, wait_resources, wait_cells. cancel. }
  destruct (HeapOracle.replace_oracle_preserves_frame (KernelCalls.wait_only h)
    (KernelCalls.wait_only (wait_attempt wanted reply err :: h)) jm Keep Oracle Frame)
    as (after & Dry & _ & _ & Ghost & Updated).
  exists after. split; [exact Dry|]. split.
  - unfold wait_oracle_at. now rewrite Ghost.
  - eapply WritevMemory.use_derives; [|exact Updated]. unfold Keep, wait_resources, wait_cells. cancel.
Qed.

(* Realize the waitpid funspec on the same step selected by the scheduler.
   The pre-call juicy memory describes the imported view. The status and
   errno writes are private, so they do not publish MAP_SHARED bytes. *)
Theorem scheduled_waitpid_realizes_contract transition ge w pid p archived jm wanted dst old err h R sg args ret cc k event after :
  PTree.get pid (processes w) = Some p ->
  life p = Running (wait_call sg args ret cc wanted dst k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  normal_zombies w -> wait_pids_fit w pid ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> wait_resources dst old (errno_cell p) err h R (m_phi jm) ->
  schedule transition ge w pid event after ->
  exists reply e final,
    wait_outcome w pid wanted err event reply e /\ wait_reply wanted reply e /\
    after = update_life (wait_host_after w reply) pid p
      (Running (Clight.Returnstate (Vint (pid_of reply)) k (m_dry final))) /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    wait_oracle_at final (wait_attempt wanted reply e :: h) /\
    wait_resources dst (result_status reply old) (errno_cell p) e (wait_attempt wanted reply e :: h) R (m_phi final).
Proof.
  intros Present At Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Step.
  inversion Step as [before reduced self proc original synchronized op next region Lookup Active Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = wait_call sg args ret cc wanted dst k archived) as -> by congruence.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = m_dry jm) as -> by congruence.
  change (reduce transition ge pid p w (wait_call sg args ret cc wanted dst k (m_dry jm)) event next reduced) in Reduce.
  assert (Complete : forall reply e written,
    wait_outcome w pid wanted err event reply e ->
    next = Running (Clight.Returnstate (Vint (pid_of reply)) k (m_dry written)) ->
    reduced = wait_host_after w reply ->
    import_shared (mapping w) (m_dry written) = Some (m_dry written) ->
    ghost_of (m_phi written) = ghost_of (m_phi jm) ->
    wait_resources dst (result_status reply old) (errno_cell p) e h R (m_phi written) ->
    exists final,
      wait_reply wanted reply e /\
      update_life (host (processes reduced) region (semaphore_set reduced) (adjustments reduced)) pid p next =
        update_life (wait_host_after w reply) pid p
          (Running (Clight.Returnstate (Vint (pid_of reply)) k (m_dry final))) /\
      import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
      wait_oracle_at final (wait_attempt wanted reply e :: h) /\
      wait_resources dst (result_status reply old) (errno_cell p) e
        (wait_attempt wanted reply e :: h) R (m_phi final)).
  { intros reply e written Outcome Next Reduced Current Ghost Cells.
    assert (Header : wait_oracle_at written h) by (unfold wait_oracle_at in *; now rewrite Ghost).
    destruct (wait_update_history written wanted dst old (errno_cell p) reply e h R Header Cells)
      as (final & Dry & History & Resources).
    exists final. split; [eapply wait_outcome_valid; exact Outcome |].
    assert (SameMap : mapping (wait_host_after w reply) = mapping w) by (destruct reply as [[? ?]|]; reflexivity).
    assert (SameRegion : region = mapping (wait_host_after w reply)).
    { subst next reduced. cbn [reconcile state_mem] in Export. rewrite SameMap in Export.
      pose proof (shared_snapshot_round_trip _ _ _ Current) as Exported. congruence. }
    subst next reduced region. rewrite Dry. destruct (wait_host_after w reply). simpl. auto. }
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  - destruct (Normal _ _ _ ltac:(eassumption) ltac:(eassumption)) as (code & ->).
    lazymatch goal with Store : Mem.storev Mint32 (m_dry jm) dst _ = Some ?edited |- _ =>
      destruct (wait_writes_status jm edited dst old (errno_cell p) err _ _ Own Store) as (written & Dry & Ghost & Cells);
      assert (Current : import_shared (mapping w) (m_dry written) = Some (m_dry written)) by
        (rewrite Dry; eapply wait_private_store_current; [exact Import | exact StatusPrivate | exact Store])
    end.
    set (reply := Some (child, ExitedWith code)).
    assert (Outcome : wait_outcome w pid wanted err (Reaped child (wait_word (ExitedWith code))) reply err).
    { apply ObservedExit with (proc := c); try assumption. eapply Fit; eassumption. }
    destruct (Complete reply err written Outcome ltac:(rewrite Dry; reflexivity) eq_refl Current Ghost Cells)
      as (final & Good & Effect & Synced & History & Resources).
    exists reply, err, final. exact (conj Outcome (conj Good (conj Effect (conj Synced (conj History Resources))))).
  - rename reduced into w.
    lazymatch goal with Store : set_errno p (m_dry jm) ?n = Some ?edited |- _ =>
      destruct (wait_writes_errno jm edited p dst old err n _ Own Store) as (written & Dry & Ghost & Cells);
      assert (Current : import_shared (mapping w) (m_dry written) = Some (m_dry written)) by
        (rewrite Dry; eapply wait_private_store_current; [exact Import | exact ErrnoPrivate | exact Store])
    end.
    assert (Outcome : wait_outcome w pid wanted err (WaitFailed err0) None (Int.repr err0)).
    { match goal with Allowed : err0 = 4 \/ _ |- _ => destruct Allowed as [-> | [-> Empty]] end;
        constructor; assumption. }
    destruct (Complete None (Int.repr err0) written Outcome ltac:(rewrite Dry; reflexivity) eq_refl Current Ghost Cells)
      as (final & Good & Effect & Synced & History & Resources).
    exists None, (Int.repr err0), final. exact (conj Outcome (conj Good (conj Effect (conj Synced (conj History Resources))))).
Qed.

Theorem linux_file_waitpid_realizes_contract w now sleeps out pid p archived jm wanted dst old err h R sg args ret cc k event after :
  PTree.get pid (processes w) = Some p ->
  life p = Running (wait_call sg args ret cc wanted dst k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  normal_zombies w -> wait_pids_fit w pid ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> wait_resources dst old (errno_cell p) err h R (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists reply e final,
    wait_outcome w pid wanted err event reply e /\ wait_reply wanted reply e /\
    after = file_host (timed_host
      (update_life (wait_host_after w reply) pid p
        (Running (Clight.Returnstate (Vint (pid_of reply)) k (m_dry final)))) now sleeps) out /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    wait_oracle_at final (wait_attempt wanted reply e :: h) /\
    wait_resources dst (result_status reply old) (errno_cell p) e (wait_attempt wanted reply e :: h) R (m_phi final).
Proof.
  intros Present At Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Step.
  inversion Step as [before timed out' op Timed |]; subst.
  inversion Timed; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (program & _ & Actual) end.
  destruct (scheduled_waitpid_realizes_contract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Present At Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Actual)
    as (reply & e & final & Outcome & Good & -> & Synced & History & Resources).
  exists reply, e, final. split; [exact Outcome |]. split; [exact Good |].
  split; [reflexivity |]. exact (conj Synced (conj History Resources)).
Qed.

(* When an owned child is already a zombie, the VST status cell provides
   the write permission required to schedule a successful wait. *)
Theorem linux_file_waitpid_zombie_enabled program w now sleeps out pid p archived jm wanted dst old err R sg args ret cc k child proc raw :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (wait_call sg args ret cc wanted dst k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  private_wait_cell (mapping w) dst -> wait_cells dst old (errno_cell p) err R (m_phi jm) ->
  child <> pid -> PTree.get child (processes w) = Some proc -> parent_pid proc = Some pid ->
  child_waits_for wanted child -> life proc = Zombie raw ->
  exists edited,
    Mem.storev Mint32 (m_dry jm) dst (Vint raw) = Some edited /\
    ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
      (FileTimedEvent (ProcessAction pid (Reaped child raw)))
      (file_host (timed_host (update_life (after_reap w child) pid p
        (Running (Clight.Returnstate (pid_result child) k edited))) now sleeps) out).
Proof.
  intros Linked Idle Present At Import Private Own Other Child Parent Target Zombie.
  destruct (wait_int_store jm dst old raw _ Own) as (written & Store & _ & _).
  pose proof (wait_private_store_current _ _ _ _ _ _ Import Private Store) as Current.
  exists (m_dry written). split; [exact Store |]. apply ScheduledTimed, ScheduleOrdinary; [exact Idle |].
  exists program. split; [exact Linked |].
  replace (after_reap w child) with
    (host (processes (after_reap w child)) (mapping w) (semaphore_set w) (adjustments w)) by now destruct w.
  eapply Scheduled with (original := wait_call sg args ret cc wanted dst k archived) (w' := after_reap w child)
    (synchronized := m_dry jm).
  - exact Present.
  - exact At.
  - exact Import.
  - apply ReduceWait with (c := proc); assumption.
  - apply (shared_snapshot_round_trip _ _ _ Current).
Qed.
