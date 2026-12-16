From SemFlow Require Import ProductionReportImage.
From Coq Require Import Lia List PArith Strings.String ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessDiagnostics ProductionDiagnostics ProductionControl ProductionExecution
  ProductionDiagnosticCut ProductionErrorText ProductionWorkerInterval ProductionRootKernel
  ProductionDiagnosticFrame ProductionStreamPrefix.
From SemFlow Require ConfigLibc ConfigReadReportIO ConfigWords ProcessProjectionLifecycle ProductionMappedReport.
Import ListNotations.
Local Notation linux := linux_integration.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition private_string b m addr := exists block ofs text, addr = Vptr block ofs /\ block <> b /\
  ConfigLibc.dry_cstring m addr text.
Definition old_private b base a (_ : Z) := a <> b /\ Mem.valid_block base a.
Definition text_result b base addr m := private_string b m addr /\ Mem.unchanged_on (old_private b base) base m.

Theorem worker_strerror points program call run n stop pid ep b base err k :
  execution program (linux points) call run -> (n <= stop)%nat -> Mem.valid_block base b ->
  at_control pid (Some (root_pid call)) ep b base (Callstate strerror_fn [Vint err] k) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => exists v after, text_result b base v after /\
    at_control pid (Some (root_pid call)) ep b after (Returnstate v k) (at_state run t)).
Proof.
  intros Exec Time Valid At.
  eapply interruptible_diagnostic; [exact Exec|exact Time| | |exact At].
  - intro m. split; [reflexivity|]. unfold timed_control,kernel_control,strerror_fn. simpl. intuition discriminate.
  - intros i archived bytes m s view p Direct.
    assert (Live : Mem.valid_block m b).
    { unfold Mem.valid_block. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Direct). exact Valid. }
    split.
    + destruct (reachable_report_ready _ _ _ _ (execution_reaches_states _ _ _ _ Exec i))
        as (log & Log & Owner & _).
      destruct (strerror_text_materializes m log err) as (ptr & out & Made & _).
      do 3 eexists. eapply LookupErrorText; [exact Log|right; simpl;now rewrite Owner|exact Made].
    + intros reply out updated D. inversion D; subst.
      match goal with Txt : readonly_text _ _ _ _ |- _ =>
        destruct (text_reply_frame _ _ _ _ _ Txt) as (String & Frame & slot & -> & Fresh);
        pose proof (text_keeps_import (shared_view b bytes) _ _ _ _ Live
          (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct) Txt) as Sync
      end.
      do 2 eexists. split; [reflexivity|]. split; [exact Sync|]. split.
      * do 3 eexists. split; [reflexivity|]. split; [intro Eq;subst;contradiction|exact String].
      * eapply Mem.unchanged_on_trans.
        -- eapply Mem.storebytes_unchanged_on; [exact Direct|]. intros z Range [Ne _]. now apply Ne.
        -- eapply Mem.unchanged_on_implies; [exact Frame|]. intros a z [_ Old].
           unfold Mem.valid_block. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Direct). auto.
Qed.

Definition report_inputs eb eo b cell stream fmt actor m :=
  Mem.load Mptr m cell 0 = Some (Vptr stream Ptrofs.zero) /\
  Mem.valid_pointer m stream 0 = true /\ Mem.valid_access m Mint32 eb (Ptrofs.unsigned eo) Writable /\
  ConfigLibc.dry_cstring m fmt worker_format /\ private_string b m actor.
Definition worker_print stream fmt actor reason k := Callstate fprintf_fn [Vptr stream Ptrofs.zero; fmt; actor; reason] k.


Lemma private_string_frame b m after addr :
  private_string b m addr -> Mem.unchanged_on (old_private b m) m after -> private_string b after addr.
Proof.
  intros (a & ofs & text & -> & Apart & NoNul & Fits & Read) Frame.
  exists a,ofs,text. split; [reflexivity|]. split; [exact Apart|]. split; [exact NoNul|]. split; [exact Fits|].
  eapply Mem.loadbytes_unchanged_on; [exact Frame| |exact Read].
  intros z Range. split; [exact Apart|]. eapply Mem.perm_valid_block. eapply Mem.loadbytes_range_perm; eassumption.
Qed.

Lemma report_after_text eb eo b cell stream fmt actor base addr out :
  stream <> b -> eb <> b -> cell <> b -> fmt <> b ->
  report_inputs eb eo b cell stream (Vptr fmt Ptrofs.zero) actor base ->
  text_result b base addr out ->
  refresh_guard b out (fun m => report_inputs eb eo b cell stream (Vptr fmt Ptrofs.zero) actor m /\
    private_string b m addr).
Proof.
  intros Stream Err Cell Fmt (Read & Valid & [Write Align] & (NoNul & Fits & Label) & Name) [Detail Before] bytes m Import.
  assert (Frame : Mem.unchanged_on (old_private b base) base m).
  { eapply Mem.unchanged_on_trans; [exact Before|]. eapply Mem.storebytes_unchanged_on; [exact Import|].
    intros z Range [Ne _]. now apply Ne. }
  split.
  - split.
    + eapply Mem.load_unchanged_on; [exact Frame| |exact Read].
      intros z Range. split; [exact Cell|eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Read) _ Range)].
    + split.
      * apply Mem.valid_pointer_nonempty_perm in Valid. apply Mem.valid_pointer_nonempty_perm.
        eapply Mem.perm_storebytes_1; [exact Import|]. eapply Mem.perm_unchanged_on; [exact Before|split; [exact Stream|eapply Mem.perm_valid_block; exact Valid]|exact Valid].
      * split.
        -- split; [|exact Align]. intros z Bound. specialize (Write _ Bound).
           eapply Mem.perm_unchanged_on; [exact Frame|split; [exact Err|eapply Mem.perm_valid_block; exact Write]|exact Write].
        -- split; [|exact (private_string_frame _ _ _ _ Name Frame)].
           split; [exact NoNul|]. split; [exact Fits|]. eapply Mem.loadbytes_unchanged_on; [exact Frame| |exact Label].
           intros z Range. split; [exact Fmt|]. eapply Mem.perm_valid_block. eapply Mem.loadbytes_range_perm; eassumption.
  - eapply private_string_frame; [exact Detail|]. eapply Mem.storebytes_unchanged_on; [exact Import|].
    intros z Range [Ne _]. now apply Ne.
Qed.

Theorem worker_fprintf points program call run n stop pid eb eo b base cell stream fmt actor reason k :
  let ep := Vptr eb eo in
  execution program (linux points) call run -> (n <= stop)%nat -> eb <> b ->
  current_channel (at_state run O) = Some (root_pid call,Vptr stream Ptrofs.zero) ->
  refresh_guard b base (fun m => report_inputs eb eo b cell stream fmt actor m /\ private_string b m reason) ->
  at_control pid (Some (root_pid call)) ep b base (worker_print stream fmt actor reason k) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => exists v after, True /\
    at_control pid (Some (root_pid call)) ep b after (Returnstate v k) (at_state run t)).
Proof.
  intros ep Exec Time Err Log Guard At.
  eapply interruptible_diagnostic; [exact Exec|exact Time| | |exact At].
  - intro m. split; [reflexivity|]. unfold timed_control,kernel_control,fprintf_fn. simpl. intuition discriminate.
  - intros i archived bytes m s view p Direct.
    destruct (Guard _ _ Direct) as [(_ & Valid & Write & Label & a & o & name & _ & _ & Name)
      (d & pos & text & _ & _ & Detail)].
    split.
    + assert (Channel : current_channel s = Some (root_pid call,Vptr stream Ptrofs.zero))
        by (unfold s; rewrite (run_channel _ _ _ _ _ Exec); exact Log).
      unfold current_channel in Channel. destruct (diagnostics (libc s)) as [log|] eqn:Found; [|discriminate].
      injection Channel as Owner Ptr.
      (* A failed write is always an available reply, even for an
         arbitrarily long error string. The postcondition covers all replies. *)
      destruct (Mem.valid_access_store _ _ _ _ (int_arg 1) Write) as [out Store].
      do 3 eexists. eapply PrintDiagnostic with (error:=Some 1) (m':=out) (ret:=Int.mone).
      * exact Found.
      * right. change (Some (root_pid call) = Some (stderr_owner log)). now rewrite Owner.
      * exact Ptr.
      * now rewrite Ptrofs.unsigned_zero.
      * exact (WorkerErrorMessage _ _ _ _ _ _ Label Name Detail).
      * apply ConfigReadReportIO.ReportWriteFailed with (count:=O); [lia|change (-1 < 0);lia|change (0 < 1 <= 2147483647);lia].
      * exact Store.
    + intros reply out updated D. inversion D; subst.
      do 2 eexists. split; [reflexivity|]. split; [|exact I].
      eapply ProductionMappedReport.private_report_sync with (p:=p) (eb:=eb) (eo:=eo);
        [reflexivity|exact Err|exact (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct)|eassumption].
Qed.
