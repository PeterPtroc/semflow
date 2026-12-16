From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_extspec juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev SemopMemory SysV.
From SemFlow Require HeapOracle Ipc KernelCalls ProcessLinuxFile ProcessProjectionLifecycle WaitOracle WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.

Definition semop_call sg args ret cc sid change count k m :=
  syscall "semop"%string sg args ret cc [Vint sid; change; Vlong (Int64.repr count)] k m.

Definition semop_oracle_at jm (h : list Ipc.Attempt) :=
  hd_error (ghost_of (m_phi jm)) = Some (HeapOracle.oracle_entry (KernelCalls.semop_only h)).

Definition semop_resources sh batch change ep e past (F : mpred) :=
  (Ipc.batch_at sh batch change * (Ipc.errno_at ep e * (Ipc.history past * F)))%logic.

Definition semop_code result := match result with Committed => 0 | _ => -1 end.
Definition semop_error result e raw := match result with Committed => e | _ => Int.repr raw end.

Local Lemma semop_errno_store w p archived jm change sh batch e past F result errno edited :
  import_shared (mapping w) archived = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  errno_after_semop p (m_dry jm) result errno edited ->
  app_pred (semop_resources sh batch change (errno_cell p) e past F) (m_phi jm) ->
  exists written, m_dry written = edited /\
    import_shared (mapping w) edited = Some edited /\
    ghost_of (m_phi written) = ghost_of (m_phi jm) /\
    app_pred (semop_resources sh batch change (errno_cell p) (semop_error result e errno) past F) (m_phi written).
Proof.
  intros Import Private Effect Owned.
  assert (Write : forall n, set_errno p (m_dry jm) n = Some edited ->
    exists written, m_dry written = edited /\ import_shared (mapping w) edited = Some edited /\
      ghost_of (m_phi written) = ghost_of (m_phi jm) /\
      app_pred (semop_resources sh batch change (errno_cell p) (Int.repr n) past F) (m_phi written)).
  { intros n Store.
    set (keep := (Ipc.batch_at sh batch change * (Ipc.history past * F))%logic).
    assert (Cells : app_pred (Ipc.errno_at (errno_cell p) e * keep)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold semop_resources, keep. cancel. }
    destruct (WritevMemory.errno_store_frame_and_ghost jm p e n keep edited Cells Store)
      as (written & Dry & Ghost & Updated).
    change (Mem.storev Mint32 (m_dry jm) (errno_cell p) (Vint (Int.repr n)) = Some edited) in Store.
    exists written. split; [exact Dry |]. split.
    - eapply WaitOracle.wait_private_store_current; eassumption.
    - split; [exact Ghost |]. eapply WritevMemory.use_derives; [|exact Updated].
      unfold keep, semop_resources, Ipc.errno_at, int_arg. cancel. }
  destruct result.
  - cbn [errno_after_semop] in Effect. subst edited. exists jm.
    split; [reflexivity |]. split; [|exact (conj eq_refl Owned)].
    destruct (mapping w) as [view |] eqn:Map; [eapply ProcessProjectionLifecycle.synced_import_idempotent; eassumption | reflexivity].
  - exact (Write errno (proj2 Effect)).
  - exact (Write errno (proj2 (proj2 Effect))).
Qed.

Local Lemma semop_update_history jm sh batch change ep e past F sid result :
  semop_oracle_at jm past -> app_pred (semop_resources sh batch change ep e past F) (m_phi jm) ->
  let h := Ipc.attempt sid batch (semop_code result) e :: past in
  exists final, m_dry final = m_dry jm /\ semop_oracle_at final h /\
    app_pred (semop_resources sh batch change ep e h F) (m_phi final).
Proof.
  cbn zeta. intros Oracle Own.
  set (keep := (Ipc.batch_at sh batch change * (Ipc.errno_at ep e * F))%logic).
  assert (Frame : app_pred (Ipc.history past * keep)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold keep, semop_resources. cancel. }
  destruct (HeapOracle.replace_oracle_preserves_frame (KernelCalls.semop_only past)
    (KernelCalls.semop_only (Ipc.attempt sid batch (semop_code result) e :: past)) jm keep Oracle Frame) as (final & Dry & _ & _ & Ghost & Updated).
  exists final. split; [exact Dry |]. split.
  - unfold semop_oracle_at. now rewrite Ghost.
  - eapply WritevMemory.use_derives; [|exact Updated]. unfold keep, semop_resources. cancel.
Qed.

(* The scheduler reads the exact batch described by the funspec.
   semop_finish determines the kernel counters and undo adjustments.
   Failure writes the private errno cell and preserves the shared mapping. *)
Theorem scheduled_semop_realizes_contract transition ge w pid p archived jm sh sid b ofs batch e h F sg args ret cc k event after :
  let ptr := Vptr b ofs in
  PTree.get pid (processes w) = Some p ->
  life p = Running (semop_call sg args ret cc sid ptr (Zlength batch) k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  readable_share sh -> Ipc.request_good batch -> Forall delta_fits batch ->
  WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  semop_oracle_at jm h -> app_pred (semop_resources sh batch ptr (errno_cell p) e h F) (m_phi jm) ->
  schedule transition ge w pid event after ->
  exists result before values adj raw final,
    let r := semop_code result in
    let error := semop_error result e raw in
    let hist := Ipc.attempt sid batch r error :: h in
    event = SemopEnded batch result /\ Ipc.semop_result r /\
    semaphore_set w = Some (sid, before) /\ semop_finish batch before (adjustment w pid) result values adj /\
    errno_after_semop p (m_dry jm) result raw (m_dry final) /\
    after = update_life (after_semop w pid sid values adj) pid p
      (Running (Clight.Returnstate (Vint (Int.repr r)) k (m_dry final))) /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    semop_oracle_at final hist /\ app_pred (semop_resources sh batch ptr (errno_cell p) error hist F) (m_phi final).
Proof.
  cbn zeta. intros Present At Import Read Range Valid Private Oracle Resources Step.
  assert (Length : 1 <= Zlength batch <= 3) by exact Range.
  assert (Readback : read_batch (m_dry jm) b (Ptrofs.unsigned ofs)
    (Z.to_nat (Int64.unsigned (Int64.repr (Zlength batch)))) = Some batch).
  { rewrite Int64.unsigned_repr by rep_lia. rewrite Zlength_correct, Nat2Z.id.
    eapply read_owned_semop_batch; [exact Read | exact Valid | exact Resources]. }
  inversion Step as [w0 reduced self proc original synchronized op next region Lookup Active Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = semop_call sg args ret cc sid (Vptr b ofs) (Zlength batch) k archived) as -> by congruence.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = m_dry jm) as -> by congruence.
  change (reduce transition ge pid p w (semop_call sg args ret cc sid (Vptr b ofs) (Zlength batch) k (m_dry jm))
    event next reduced) in Reduce.
  unfold semop_call in Reduce.
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  lazymatch goal with Actual : read_batch _ _ _ _ = Some ?actual |- _ =>
    assert (actual = batch) as -> by congruence
  end.
  lazymatch goal with
  | Effect : errno_after_semop p (m_dry jm) ?result ?raw ?edited,
    Finish : semop_finish batch ?before (adjustment w pid) ?result ?values ?undo |- _ =>
    destruct (semop_errno_store w p archived jm (Vptr b ofs) sh batch e h F result raw edited
      Import Private Effect Resources) as (written & Written & Current & Ghost & Updated);
    assert (Header : semop_oracle_at written h) by (unfold semop_oracle_at in *; now rewrite Ghost);
    destruct (semop_update_history written sh batch (Vptr b ofs) (errno_cell p)
      (semop_error result e raw) h F sid result Header Updated) as (final & Dry & History & Own);
    exists result, before, values, undo, raw, final
  end.
  assert (region = mapping w) as ->.
  { cbn [reconcile state_mem after_semop mapping] in Export.
    pose proof (shared_snapshot_round_trip _ _ _ Current). congruence. }
  cbn zeta. split; [reflexivity |]. split.
  - destruct result; unfold Ipc.semop_result, semop_code; [left | right | right]; reflexivity.
  - split; [assumption |]. split; [assumption |].
    rewrite Dry, Written. split; [assumption |]. split.
    + destruct result; reflexivity.
    + exact (conj Current (conj History Own)).
Qed.

Theorem linux_file_semop_realizes_contract w now sleeps out pid p archived jm sh sid b ofs batch e h F sg args ret cc k event after :
  let ptr := Vptr b ofs in
  PTree.get pid (processes w) = Some p ->
  life p = Running (semop_call sg args ret cc sid ptr (Zlength batch) k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  readable_share sh -> Ipc.request_good batch -> Forall delta_fits batch ->
  WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  semop_oracle_at jm h -> app_pred (semop_resources sh batch ptr (errno_cell p) e h F) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists result before values adj raw final,
    let r := semop_code result in
    let error := semop_error result e raw in
    let hist := Ipc.attempt sid batch r error :: h in
    event = SemopEnded batch result /\ Ipc.semop_result r /\
    semaphore_set w = Some (sid, before) /\ semop_finish batch before (adjustment w pid) result values adj /\
    errno_after_semop p (m_dry jm) result raw (m_dry final) /\
    after = file_host (timed_host (update_life (after_semop w pid sid values adj) pid p
      (Running (Clight.Returnstate (Vint (Int.repr r)) k (m_dry final)))) now sleeps) out /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    semop_oracle_at final hist /\ app_pred (semop_resources sh batch ptr (errno_cell p) error hist F) (m_phi final).
Proof.
  cbn zeta. intros Present At Import Read Range Valid Private Oracle Resources Step.
  inversion Step as [before timed out' op Timed |]; subst. inversion Timed; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (program & _ & Actual) end.
  destruct (scheduled_semop_realizes_contract _ _ w pid p archived jm sh sid b ofs batch e h F
    sg args ret cc k event _
    Present At Import Read Range Valid Private Oracle Resources Actual)
    as (result & before & values & adj & raw & final & -> & Good & Sid & Finish & Effect & -> & Synced & History & Own).
  exists result, before, values, adj, raw, final. split; [reflexivity |].
  exact (conj Good (conj Sid (conj Finish (conj Effect (conj eq_refl (conj Synced (conj History Own))))))).
Qed.
