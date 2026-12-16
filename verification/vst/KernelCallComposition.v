From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle ProcessCore ProcessSleep ProcessWritev SysV.
From SemFlow Require Ipc IpcApply MainWait ProcessLinuxFile ProgramLink SemopMemory SemopOracle WaitOracle WaitStatus WritevMemory.

Local Open Scope logic.

(* Wait and semop use the same errno cell. Only that cell and the call's
   explicit outputs may change. The idle history stays in the joint state. *)
Theorem linux_file_waitpid_preserves_semop_history w now sleeps out pid p archived jm wanted dst old err waits semops F
    sg args ret cc k event after :
  PTree.get pid (processes w) = Some p ->
  life p = Running (WaitOracle.wait_call sg args ret cc wanted dst k archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  WaitStatus.normal_zombies w -> WaitOracle.wait_pids_fit w pid ->
  WaitOracle.private_wait_cell (mapping w) dst -> WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) * WaitOracle.wait_cells dst old (errno_cell p) err F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists reply e final,
    let history' := kernel_history (wait_attempt wanted reply e :: waits) semops in
    WaitOracle.wait_outcome w pid wanted err event reply e /\ MainWait.wait_reply wanted reply e /\
    after = file_host (timed_host (update_life (WaitOracle.wait_host_after w reply) pid p
      (Running (Returnstate (Vint (MainWait.pid_of reply)) k (m_dry final)))) now sleeps) out /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (has_ext history' * WaitOracle.wait_cells dst (MainWait.result_status reply old) (errno_cell p) e F)%logic (m_phi final).
Proof.
  intros Found At Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Step.
  destruct (switch_history jm _ (wait_only waits) _ Oracle Own) as (active & Dry & Active & Frame).
  assert (Imported : import_shared (mapping w) archived = Some (m_dry active)) by now rewrite Dry.
  assert (WaitOwn : app_pred (WaitOracle.wait_resources dst old (errno_cell p) err waits F) (m_phi active)).
  { eapply WritevMemory.use_derives; [|exact Frame].
    unfold WaitOracle.wait_resources, WaitOracle.wait_cells, MainWait.wait_history. cancel. }
  destruct (WaitOracle.linux_file_waitpid_realizes_contract w now sleeps out pid p archived active
    wanted dst old err waits F sg args ret cc k event after Found At Imported Normal Fit StatusPrivate ErrnoPrivate
    Active WaitOwn Step) as (reply & e & written & Outcome & Good & Returned & Current & History & Resources).
  set (waits' := wait_attempt wanted reply e :: waits).
  change (WaitOracle.wait_oracle_at written waits') in History.
  change (app_pred (WaitOracle.wait_resources dst (MainWait.result_status reply old) (errno_cell p) e waits' F)
    (m_phi written)) in Resources.
  set (Keep := WaitOracle.wait_cells dst (MainWait.result_status reply old) (errno_cell p) e F).
  assert (KeepOwn : app_pred (has_ext (wait_only waits') * Keep)%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Resources].
    unfold Keep, WaitOracle.wait_resources, WaitOracle.wait_cells, MainWait.wait_history. cancel. }
  destruct (switch_history written _ (kernel_history waits' semops) Keep History KeepOwn)
    as (final & Dry' & Final & Post).
  exists reply, e, final. cbn zeta. fold waits'. rewrite Dry'.
  exact (conj Outcome (conj Good (conj Returned (conj Current (conj Final Post))))).
Qed.

#[local] Existing Instance Ipc.CompSpecs.

Definition semop_cells sh batch ptr ep e (F : mpred) :=
  (Ipc.batch_at sh batch ptr * (Ipc.errno_at ep e * F))%logic.

Theorem linked_apply_attempt_preserves_wait_history program w now sleeps out pid p k te archived jm sh sid b ofs batch e waits semops F
    event after :
  let ptr := Vptr b ofs in let count := Zlength batch in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (IpcApply.at_apply_semop k te sid ptr count archived) ->
  IpcApply.apply_operands te sid ptr count ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  readable_share sh -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) * semop_cells sh batch ptr (errno_cell p) e F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists result before values adj raw final next,
    let r := SemopOracle.semop_code result in let e' := SemopOracle.semop_error result e raw in
    let history' := kernel_history waits (attempt sid batch r e' :: semops) in
    event = SemopEnded batch result /\
    semaphore_set w = Some (sid, before) /\ semop_finish batch before (adjustment w pid) result values adj /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out) /\
    IpcApply.apply_outcome k sid ptr count (m_dry final) result e' next /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (has_ext history' * semop_cells sh batch ptr (errno_cell p) e' F)%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Caller Found At Params Import Read Size Valid Private Oracle Own Step.
  destruct (switch_history jm _ (semop_only semops) _ Oracle Own) as (active & Dry & Active & Frame).
  assert (Imported : import_shared (mapping w) archived = Some (m_dry active)) by now rewrite Dry.
  assert (SemopOwn : app_pred (SemopOracle.semop_resources sh batch (Vptr b ofs) (errno_cell p) e semops F) (m_phi active)).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold SemopOracle.semop_resources, semop_cells, Ipc.history. cancel. }
  destruct (IpcApply.linked_apply_attempt program w now sleeps out pid p k te archived active sh sid b ofs batch e semops F
    event after Linked Idle Caller Found At Params Imported Read Size Valid Private Active SemopOwn Step)
    as (result & before & values & adj & raw & written & next & Event & Sid & Finish & Path & Route & Current & History & Resources).
  set (err := SemopOracle.semop_error result e raw) in *.
  set (semops' := attempt sid batch (SemopOracle.semop_code result) err :: semops).
  change (SemopOracle.semop_oracle_at written semops') in History.
  change (app_pred (SemopOracle.semop_resources sh batch (Vptr b ofs) (errno_cell p) err semops' F)
    (m_phi written)) in Resources.
  set (Keep := semop_cells sh batch (Vptr b ofs) (errno_cell p) err F).
  assert (KeepOwn : app_pred (has_ext (semop_only semops') * Keep)%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Resources].
    unfold Keep, SemopOracle.semop_resources, semop_cells, Ipc.history. cancel. }
  destruct (switch_history written _ (kernel_history waits semops') Keep History KeepOwn)
    as (final & Dry' & Final & Post).
  exists result, before, values, adj, raw, final, next. cbn zeta. fold err semops'. rewrite Dry'.
  exact (conj Event (conj Sid (conj Finish (conj Path (conj Route (conj Current (conj Final Post))))))).
Qed.
