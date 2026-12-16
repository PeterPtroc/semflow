From Coq Require Import List PArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require ConfigCompareMemory ConfigEndDiagnostics ConfigHeap ConfigLibc ConfigLineInput ConfigNumberMemory ConfigOwned ConfigScan
  ConfigTokenMemory Observation ProcessDiagnostics ProcessInput ProcessInputClose.
Import ListNotations.

Definition input_host_of s : option ProcessInput.InputHost :=
  match input_stream (libc s), diagnostics (libc s) with
  | Some f, Some log => Some (ProcessInput.input_host (ProcessDiagnostics.diagnostic_host (host_of s) log)
      (stream_owner f) (stream_pointer f) (stream_state f) (allocations (libc s)))
  | _, _ => None
  end.

Definition reader_of s : option ProcessInputClose.ReaderSession :=
  match input_host_of s, diagnostics (libc s) with
  | Some h, _ => Some (ProcessInputClose.ReadingInput h)
  | None, Some log =>
      Some (ProcessInputClose.ClosedInput (ProcessDiagnostics.diagnostic_host (host_of s) log) (allocations (libc s)))
  | None, None => None
  end.

Definition reader_reply event : option (positive * ExternalReply) :=
  let diagnostic_reply event := match event with
    | ProcessDiagnostics.DiagnosticCore _ _ => None
    | ProcessDiagnostics.DiagnosticLine pid _ | ProcessDiagnostics.DiagnosticEnd pid _ _ => Some (pid, ExternalOK)
    end in
  match event with
  | ProcessInputClose.ReaderInput (ProcessInput.InputDiagnostic evt)
  | ProcessInputClose.ReaderAfterClose evt => diagnostic_reply evt
  | ProcessInputClose.ReaderInput (ProcessInput.InputLine pid _ ConfigLineInput.CleanRead) => Some (pid, ExternalOK)
  | ProcessInputClose.ReaderInput (ProcessInput.InputLine pid _ _) => Some (pid, ExternalFailed)
  | ProcessInputClose.ReaderInput (ProcessInput.InputIndicator pid _ _) => Some (pid, ExternalOK)
  | ProcessInputClose.ReaderInput (ProcessInput.InputMemory pid (ProcessInput.DuplicateReaderAllocation _ None)) =>
      Some (pid, ExternalFailed)
  | ProcessInputClose.ReaderInput (ProcessInput.InputMemory pid _) => Some (pid, ExternalOK)
  | ProcessInputClose.ReaderFclose pid (ProcessInputClose.CloseSucceeded _) => Some (pid, ExternalOK)
  | ProcessInputClose.ReaderFclose pid (ProcessInputClose.CloseFailed _) => Some (pid, ExternalFailed)
  end.

Definition newly_allocated before after :=
  filter (fun a => negb (existsb (fun old => Pos.eqb (ConfigOwned.id_block a) (ConfigOwned.id_block old)) before)) after.

Definition project_reader before selected : ProductionState :=
  let '(dh, handle, ids) := match selected with
    | ProcessInputClose.ReadingInput h => (ProcessInput.input_diagnostics h,
        option_map (fun f => open_input (stream_owner f) (stream_pointer f)
          (stream_descriptor f) (stream_attributes f) (ProcessInput.input_state h)) (input_stream (libc before)),
        ProcessInput.input_heap h)
    | ProcessInputClose.ClosedInput d ids => (d, None, ids)
    end in
  production_state
    (timed_host (ProcessDiagnostics.diagnostic_processes dh) (monotonic_now (runtime before)) (pending_sleeps (runtime before)))
    (launch before) (active_output before) (disk_input before) (disk_output before)
    (acquired_resources before ++ map (fun a =>
      Observation.resource Observation.HeapAllocation (Pos.to_nat (ConfigOwned.id_block a)))
      (newly_allocated (allocations (libc before)) ids))
    (output_handle before) (libc_state handle (Some (ProcessDiagnostics.diagnostic_stderr dh)) ids) (timeline before) (sigchld_configured before) (pending_sigkills before) (root_mapping_detached before).

Inductive reader_external (program : Clight.program) : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| ReaderExternal before session event next pid reply :
    reader_of before = Some session ->
    ProcessInputClose.reader_session_step (globalenv program) session event next ->
    reader_reply event = Some (pid, reply) -> uses_shared_view before (Some pid) = true ->
    reader_external program pid reply before (project_reader before next).

Definition integrate_reader ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => reader_external program pid reply s s' \/ external_call ext program pid reply s s').

(* The Clight call is a premise of the existing libc relation. This adapter
   leaves its arguments, continuation and memory unchanged during lifting. *)
Definition returns_from_external before after pid :=
  exists p ef args ret cc operands k m returned,
    PTree.get pid (processes before) = Some p /\ life p = Running (Callstate (Ctypes.External ef args ret cc) operands k m) /\
    after = update_life before pid p (Running returned).

Definition reader_host session := match session with
  | ProcessInputClose.ReadingInput h => ProcessDiagnostics.diagnostic_processes (ProcessInput.input_diagnostics h)
  | ProcessInputClose.ClosedInput dh _ => ProcessDiagnostics.diagnostic_processes dh
  end.

Local Lemma reader_host_projects s session : reader_of s = Some session -> reader_host session = host_of s.
Proof.
  unfold reader_of, input_host_of.
  destruct (input_stream (libc s)), (diagnostics (libc s)); intro H; inversion H; reflexivity.
Qed.

Local Ltac witness_external_update :=
  unfold returns_from_external;
  do 9 eexists;
  split; [eassumption | split; [eassumption | reflexivity]].

Local Lemma diagnostic_request ge w event w' pid reply :
  ProcessDiagnostics.diagnostic_step ge w event w' ->
  reader_reply (ProcessInputClose.ReaderAfterClose event) = Some (pid, reply) ->
  returns_from_external (ProcessDiagnostics.diagnostic_processes w) (ProcessDiagnostics.diagnostic_processes w') pid.
Proof.
  intros Step Class. destruct Step; cbn in Class; try discriminate Class;
    injection Class as <- <-; cbn in *.
  - witness_external_update.
  - destruct kind; cbn [ConfigEndDiagnostics.end_report_request] in *;
      witness_external_update.
Qed.

Local Lemma input_memory_request p kind pending returned :
  ProcessInput.input_memory_call p kind pending returned ->
  exists ef args ret cc operands k m, pending = Callstate (Ctypes.External ef args ret cc) operands k m.
Proof.
  destruct kind; cbn [ProcessInput.input_memory_call]; intro H; inversion H; subst;
    do 7 eexists; reflexivity.
Qed.

Local Lemma reader_request ge session event next pid reply :
  ProcessInputClose.reader_session_step ge session event next ->
  reader_reply event = Some (pid, reply) -> returns_from_external (reader_host session) (reader_host next) pid.
Proof.
  intros Step Class. destruct Step as [w w' evt Step | | ]; cbn [reader_host] in *.
  - destruct Step; cbn [reader_host ProcessInput.input_diagnostics ProcessDiagnostics.diagnostic_processes].
    + eapply diagnostic_request; eassumption.
    + destruct status; injection Class as <- <-; witness_external_update.
    + injection Class as <- <-. destruct indicator;
        witness_external_update.
    + match goal with
      | Call : ProcessInput.input_memory_call _ _ _ _ |- _ =>
        destruct (input_memory_request _ _ _ _ Call) as (ef & args & ret & cc & operands & k & m & ->)
      end.
      destruct kind; try destruct reply0; injection Class as <- <-;
        witness_external_update.
  - destruct reply0; injection Class as <- <-;
      match goal with Call : ProcessInputClose.libc_fclose _ _ _ _ _ |- _ => inversion Call; subst end;
      witness_external_update.
  - eapply diagnostic_request; eassumption.
Qed.

Theorem reader_projection_complete program ext before session event next pid reply :
  reader_of before = Some session ->
  ProcessInputClose.reader_session_step (globalenv program) session event next ->
  reader_reply event = Some (pid, reply) -> uses_shared_view before (Some pid) = true ->
  PTree.get pid (pending_sleeps (runtime before)) = None ->
  production_step program (integrate_reader ext) before (ExternalEvent pid reply) (project_reader before next).
Proof.
  intros Active Step Class Visible Idle. pose proof (reader_request _ _ _ _ _ _ Step Class) as Request.
  rewrite (reader_host_projects _ _ Active) in Request.
  destruct Request as (p & ef & args & ret & cc & operands & k & m & returned & Found & Pending & Updated).
  eapply ProductionExternal; [exact Found | exact Pending | exact Idle | |].
  - unfold project_reader. now destruct next.
  - left. exact (ReaderExternal _ _ _ _ _ _ _ Active Step Class Visible).
Qed.

Theorem reader_projection_preserves_images before next :
  disk_input (project_reader before next) = disk_input before /\
  disk_output (project_reader before next) = disk_output before.
Proof. now destruct next. Qed.

Theorem reader_external_updates_caller program pid reply s s' :
  reader_external program pid reply s s' ->
  exists p returned, current_process s pid = Some p /\ host_of s' = update_life (host_of s) pid p (Running returned).
Proof.
  destruct 1 as [before session event next owner code Active Step Class Visible].
  pose proof (reader_request _ _ _ _ _ _ Step Class) as Request.
  rewrite (reader_host_projects _ _ Active) in Request.
  destruct Request as (p & ef & args & ret & cc & operands & k & m & returned & Found & Pending & Updated).
  exists p, returned. split; [exact Found |].
  rewrite <- Updated. now destruct next.
Qed.

Theorem reader_external_frames_kernel program pid reply s s' :
  reader_external program pid reply s s' ->
  mapping (host_of s') = mapping (host_of s) /\
  semaphore_set (host_of s') = semaphore_set (host_of s) /\
  adjustments (host_of s') = adjustments (host_of s) /\
  (forall other, other <> pid -> current_process s' other = current_process s other).
Proof.
  intro Call. destruct (reader_external_updates_caller _ _ _ _ _ Call) as [p [returned [_ Updated]]].
  unfold current_process. rewrite Updated. split; [reflexivity |]. split; [reflexivity |].
  split; [reflexivity |]. intros other Distinct. apply PTree.gso. exact Distinct.
Qed.
