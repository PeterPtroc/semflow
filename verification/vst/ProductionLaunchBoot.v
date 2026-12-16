From Coq Require Import Lia List ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightStackPrivate ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionBoot ProductionForkReport ProductionWorkerInterval ProductionWorkerBase ProductionPrivateReply
  ProductionSavedReport ProductionSpawn ProductionCFrame MainForkEntry MainClight.
From SemFlow Require ConfigReadPrefix Input MainIpcReturn MainChildEntry ProductionMainRead ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma initial_report program call run start ep b le regs cap sid children producers status :
  let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b cap sid in
  failure_seen run -> fork_report program call run start ep b k children producers status ->
  running_at (root_pid call) (at_state run start) /\
  saved_report program call run b (root_pid call) (at_state run start).
Proof.
  intros k Failed (te & m & bytes & Found & Idle & Map & Frame).
  destruct (Frame Failed) as (cell & stream & fmt & original & Image & Protect).
  split; [eexists _,_;exact (conj Found eq_refl)|].
  exists cell,stream,fmt,original. split; [exact Image|]. intros a Which.
  destruct (Protect _ Which) as (Valid & Err & Separate & Keep).
  refine (proj2 (ProductionForkReport.install_static _ _ a _ _ _ _ _ _ Found Idle Map _ Valid _ Keep)).
  - change ((below_main MainIpcReturn.linked_run_children ->
        apart_env a (MainChildEntry.child_env children producers status)) /\
      (below_main MainMmap.linked_main -> apart_env a le) /\ True).
    split.
    + intros _ id slot ty At. unfold MainChildEntry.child_env in At.
      repeat rewrite PTree.gsspec in At. repeat match type of At with
        context [if ?d then _ else _] => destruct d end;
        try (rewrite PTree.gempty in At; discriminate);
        injection At as Eq _; subst slot; simpl in Separate; tauto.
    + split; [intros NotMain; contradiction (NotMain eq_refl)|exact I].
  - destruct ep; cbn [away]; try exact I. intro E. subst. eapply Err. reflexivity.
Qed.

(* This statement takes exactly the fork and launch witnesses exported by
   both spawn outcomes. The caller need not supply private worker memory. *)
Theorem launch_worker_boot points program call run eb eo b le regs sid children producers status rb cfg reaped actors tasks
    first ids t conf records i child :
  let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
  let cont := Kseq reap_tail k in
  let ve := MainChildEntry.child_env children producers status in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> failure_seen run ->
  cfg <> b -> eb <> b -> Zlength ids <= Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  fork_report program call run first ep b k children producers status ->
  launch_history (worker_birth call run ep b cont ve rb cfg reaped actors tasks) first ids t ->
  launch_projection run (root_pid call) first t t ids -> nth_error ids i = Some child ->
  exists forked, (first <= forked < t)%nat /\ worker_birth call run ep b cont ve rb cfg reaped actors tasks (Z.of_nat i) child forked /\
    forall stop, (forked < stop)%nat -> worker_cut program (linux points) run child (S forked) stop
      (boot_result program call run ep b cont ve rb cfg reaped actors tasks (Z.of_nat i) child).
Proof.
  intros k cont ve ep Link Exec Failed Cfg Err Counts Parsed Reports History Projection Index.
  destruct (initial_report _ _ _ _ _ _ _ _ _ _ _ _ _ Failed Reports) as (Live & Saved).
  destruct (history_worker_boot points program call run eb eo b cont children producers status rb cfg reaped actors tasks
    first ids t conf records i child Link Exec Cfg Err Counts Parsed History Index) as (forked & Time & Born & Boot).
  exists forked. split; [exact Time|]. split; [exact Born|]. apply Boot.
  exact (launch_report _ _ _ _ _ _ _ _ _ _ _ Link Exec Projection Time Live Saved (proj1 Born)).
Qed.
