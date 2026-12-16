From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Globalenvs Integers Maps Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainForkReturn MainMmap ProcessCore ProductionControl
  ProductionDiagnosticFrame ProductionExecution ProductionExitCut ProductionInterruptible ProductionWorkerInterval
  ProductionWorkerReason ProductionWorkerReport ProductionWorkerPrint ProductionWorkerDispatch
  ProductionDelayCut ProductionDelayReply ProductionWorkerExit.
From SemFlow Require MainChildEntry ProductionDiagnostics ProgramLink.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition report_context program call run eb eo b cfg i base :=
  exists cell stream fmt,
    Genv.find_symbol (globalenv program) _stderr = Some cell /\
    Genv.find_symbol (globalenv program) (main_rename ___stringlit_13) = Some fmt /\
    current_channel (at_state run O) = Some (root_pid call,ptr stream) /\
    stream <> b /\ cell <> b /\ fmt <> b /\
    report_inputs eb eo b cell stream (ptr fmt) (actor_at cfg i) base.

Theorem failed_worker_exit points program call run n stop pid eb eo b base k children producers status te err cfg i :
  let ve := MainChildEntry.child_env children producers status in
  let ep := Vptr eb eo in let parent := Some (root_pid call) in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  0 <= i < 32 -> PTree.get _config te = Some (ptr cfg) -> PTree.get _i te = Some (counter i) ->
  eb <> b -> Mem.valid_block base b -> error_value eb eo err base ->
  report_context program call run eb eo b cfg i base ->
  at_control pid parent ep b base (Returnstate (Vint Int.mone) (worker_cont k ve te)) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (exited_at run pid Int.one).
Proof.
  intros ve ep parent Link Exec Time Range Config Index Private Valid Read
    (cell & stream & fmt & Cell & Fmt & Channel & Stream & CellAway & FmtAway & Args) At.
  eapply worker_bind; [exact (interruptible_worker_reason _ _ _ _ _ _ _ _ _ _ _ _ k ve te err
    Link Exec Time eq_refl eq_refl Private Read At)|].
  intros u U Reason.
  eapply worker_bind; [exact (worker_strerror _ _ _ _ _ _ _ _ _ _ _ _ Exec (proj2 U) Valid Reason)|].
  intros v V (detail & out & Text & Back).
  pose proof (report_after_text _ _ _ _ _ _ _ _ _ _ Stream Private CellAway FmtAway Args Text) as Guard.
  destruct (proj1 Text) as (slot & ofs & bytes & -> & _).
  assert (Load : refresh_guard b out (fun m => Mem.load Mptr m cell 0 = Some (ptr stream)))
    by (intros bs m Import; exact (proj1 (proj1 (Guard _ _ Import)))).
  eapply worker_bind; [apply worker_private; exact (interruptible_path _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Link Exec (proj2 V) Load (worker_print_path _ k ve te ep err _ cell stream eq_refl Cell) Back)|].
  intros w W Site.
  eapply worker_bind; [exact (interruptible_identity _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 W)
    (worker_vararg program pid parent ep k ve te ep err slot ofs stream fmt cfg i Link Range Config Index eq_refl eq_refl Fmt) Site)|].
  intros x X Print.
  eapply worker_bind; [exact (worker_fprintf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec (proj2 X) Private Channel Guard Print)|].
  intros y Y (ret & after & _ & Return).
  eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Y)
    (worker_print_exit program k ve te ep err (Vptr slot ofs) stream ret Link eq_refl) Return)|].
  intros z Z Exit. exact (interruptible_exit _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Z) Exit).
Qed.

Theorem successful_worker_exit points program call run n stop pid parent ep b base k ve te :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  PTree.get __exit ve = None ->
  at_control pid parent ep b base (Returnstate (Vint Int.zero) (worker_cont k ve te)) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (exited_at run pid Int.zero).
Proof.
  intros Link Exec Time Free At.
  eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _
    Link Exec Time (worker_exit_path _ k ve te Link Free) At)|].
  intros j J Exit. exact (interruptible_exit _ _ _ _ _ _ _ _ _ _ _ Int.zero _ Link Exec (proj2 J) Exit).
Qed.
