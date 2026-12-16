From Coq Require Import Arith Lia Relation_Operators.
From compcert Require Import Clight Events Maps.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionRootKernel.
From SemFlow Require ConfigNumberEntry MainMmap ProcessLinuxFile ProductionDiagnostics ProductionSoloPath ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The address is supplied by the actual root process. The prefix can
   inspect private variables but leaves the synchronized memory unchanged. *)
Theorem fair_attached_errno points program call run ep n w st k m :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) -> root_alone call ep st w ->
  import_shared (mapping w) m = Some m ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) st (Callstate ConfigNumberEntry.number_errno_external nil k m) ->
  exists j after, root_moves call run n j /\ n <= j /\ attached_root call after (at_state run j) /\
    root_alone call ep (Returnstate ep k m) after /\ attached_resources (at_state run n) (at_state run j) /\
    mapping after = mapping w /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w.
Proof.
  intros Link Exec Fair At Alone Sync Path.
  assert (Same : state_mem st = state_mem (Callstate ConfigNumberEntry.number_errno_external nil k m)).
  { clear - Path. induction Path as [|s t u [_ Eq] _ IH]; [reflexivity|exact (eq_trans Eq IH)]. }
  destruct (ProductionSoloPath.fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Path ltac:(rewrite Same; exact Sync)))
    as (i & mid & Moves & Later & Here & Only & Resources & Map & Sem & Adj).
  set (request := Callstate ConfigNumberEntry.number_errno_external nil k m).
  set (p := process None ep (Running request)).
  set (reply := Returnstate ep k m).
  set (after := update_life (host (processes mid) (mapping mid) (semaphore_set mid) (adjustments mid))
    (root_pid call) p (Running reply)).
  assert (Steps : scheduled_c_steps (globalenv program) (root_pid call) mid after).
  { eapply rt1n_trans; [|apply rt1n_refl]. unfold after.
    eapply Scheduled with (p := p) (original := request) (synchronized := m) (w' := mid) (region := mapping mid).
    - unfold root_alone in Only. rewrite Only. apply PTree.gss.
    - reflexivity.
    - rewrite Map. exact Sync.
    - apply ReduceErrno.
    - change (export_shared (mapping mid) m = Some (mapping mid)). rewrite Map. exact (shared_snapshot_round_trip _ _ _ Sync). }
  destruct (fair_attached_root_follows_c_steps _ _ _ _ _ _ _ _ _ Link Exec Fair
    (stock_c_steps_are_linux_c_steps _ _ _ _ Steps) Here Only) as (j & t & Le & End & Final & Kept & Tail).
  exists j,after. split; [intros l Bounds; destruct (lt_dec l i); [apply Moves|apply Tail]; lia|].
  split; [lia|]. refine (conj End (conj _ (conj (ProductionRootKernel.attached_trans _ _ _ Resources Kept) (conj Map (conj Sem Adj))))).
  eapply root_alone_at; [exact Final|]. apply PTree.gss.
Qed.
