From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionControl ProductionDelayInit ProductionDelayStack
  ProductionExecution ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerIdentity WorkerClight.
From SemFlow Require ClightLocal ConfigNumberEntry MainReapReturn ProductionComposition ProductionDiagnostics
  ProgramLink WorkerDelay.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
From SemFlow Require Import ProductionInterruptible ProductionWorkerInterval ProductionDelayCut ProductionSleepCut ProductionDelayControl.

Theorem interruptible_identity points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  identity_reply (globalenv program) pid parent ep c d -> at_control pid parent ep b base c (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => at_control pid parent ep b base d (at_state run t)).
Proof.
  intros Link Exec Time Reply At. eapply worker_selection; [exact Exec|exact Time|exact At|apply at_control_peer| |].
  - intros i Range Here. split; [exact (control_running _ _ _ _ _ _ _ Here)|]. left.
    exact (proj2 (identity_ticket _ _ _ _ _ _ _ _ _ Link Reply Here) program (linux points) _ Link (replay_here _ _)).
  - intros j event Range Here Act Sel Step Other.
    destruct (identity_unless_killed _ _ _ _ _ _ _ _ _ _ _ _ Link Reply Here Step Sel Other) as (-> & Same & Next).
    split; [intros batch Eq; discriminate Eq|exact (conj (proj1 (identity_ticket _ _ _ _ _ _ _ _ _ Link Reply Here)) Next)].
Qed.

Definition failure_temps te ep err := PTree.set _t'3 (int_arg err) (PTree.set _t'2 ep (sleep_result te (-1))).
Definition sleep_errno eb eo err m := Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (int_arg err).
Lemma sleep_failure_path ge k slot te eb eo err : let ep := Vptr eb eo in
  (err = 14 \/ err = 22) -> guarded_path ge (sleep_errno eb eo err) (Returnstate ep (error_cont k slot te))
    (delay_exit (body_cont k) slot (failure_temps te ep err) true).
Proof.
  intros ep Class. next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := int_arg err);
    eapply eval_Elvalue with (bf := Full) (loc := eb) (ofs := eo);
    [apply eval_Ederef, eval_Etempvar, PTree.gss|eapply deref_loc_value with (chunk := Mint32); [reflexivity|assumption]]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := int_arg err) (v2 := int_arg 4);
      [apply eval_Etempvar, PTree.gss|constructor|destruct Class as [-> | ->]; reflexivity]|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem interruptible_sleep_errno points program call run n stop pid parent eb eo b base k slot te err :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  eb <> b -> sleep_errno eb eo err base -> (err = 4 \/ err = 14 \/ err = 22) ->
  at_control pid parent ep b base (Returnstate (int_arg (-1)) (sleep_cont k slot te)) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => at_control pid parent ep b base
    (if Z.eq_dec err 4 then sleep_head k slot (retry_temps te ep) else delay_exit (body_cont k) slot (failure_temps te ep err) true)
    (at_state run t)).
Proof.
  intros ep Link Exec Time Private Load Class At.
  eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time
    (sleep_error_path _ k slot te Link) At)|].
  intros u Range Here.
  eapply worker_bind; [exact (interruptible_identity _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Range)
    (errno_reply _ pid parent ep _) Here)|].
  intros v Bounds Return. apply worker_private.
  assert (Guard : refresh_guard b base (sleep_errno eb eo err)).
  { intros bytes m Import. unfold sleep_errno. rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Private)). exact Load. }
  destruct (Z.eq_dec err 4) as [->|Other].
  - exact (interruptible_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds) Guard (sleep_retry_path _ k slot te eb eo) Return).
  - exact (interruptible_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds) Guard
      (sleep_failure_path _ k slot te eb eo err ltac:(lia)) Return).
Qed.
