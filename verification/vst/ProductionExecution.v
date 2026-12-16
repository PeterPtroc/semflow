From Coq Require Import Lists.List ZArith.ZArith Lia Strings.Ascii Strings.String.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require ConfigLineInput ConfigOwned Input MainClight MmapGuard Observation ProcessDiagnostics ProcessLinuxFile ProgramLink SysV.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Record FileAttributes := file_attributes {
  device_number : int64;
  inode_number : int64;
  mode_bits : int
}.

Definition same_file a b := (Int64.eq (device_number a) (device_number b) &&
  Int64.eq (inode_number a) (inode_number b))%bool.

Record Invocation := invocation {
  root_pid : positive;
  program_name : list ascii;
  input_path : list ascii;
  output_path : list ascii;
  input_image : list ascii;
  output_image : option (list ascii);
  input_attributes : FileAttributes;
  output_attributes : FileAttributes
}.

Definition aliased_paths call := same_file (input_attributes call) (output_attributes call).
Definition coherent_paths call :=
  (input_path call = output_path call -> aliased_paths call = true) /\
  (aliased_paths call = true -> output_image call = Some (input_image call)).

Record OutputDescriptor := output_descriptor {
  descriptor_owner : positive;
  descriptor_number : int
}.

Record OpenInput := open_input {
  stream_owner : positive;
  stream_pointer : val;
  stream_descriptor : int;
  stream_attributes : FileAttributes;
  stream_state : ConfigLineInput.InputStream
}.

Record LibcState := libc_state {
  input_stream : option OpenInput;
  diagnostics : option ProcessDiagnostics.DiagnosticStream;
  allocations : list ConfigOwned.IdAllocation
}.

Definition initial_libc pid stream error_text := libc_state None
  (Some (ProcessDiagnostics.diagnostic_stream pid stream [] [] [] error_text)) [].

(* The Clight declarations contain the imported stderr symbol with no
   initial bytes. The loader reserves its pointer cell before libc binds it.
   The executable code and its symbol order are those of ProgramLink.linked. *)
Definition loader_definition (item : ident * globdef Clight.fundef type) :=
  match item with
  | (id, Gvar v) => if Pos.eqb id MainClight._stderr then
      (id, Gvar (mkglobvar (gvar_info v) [Init_space (size_chunk Mptr)] false false))
    else item
  | _ => item
  end.

Definition loader_program (program : Clight.program) : AST.program Clight.fundef type :=
  AST.mkprogram (map loader_definition (Ctypes.prog_defs program)) (Ctypes.prog_public program) (Ctypes.prog_main program).

Record ProductionState := production_state {
  runtime : TimedHost;
  launch : Invocation;
  active_output : option OutputFile;
  disk_input : list ascii;
  disk_output : option (list ascii);
  acquired_resources : list Observation.Resource;
  output_handle : option OutputDescriptor;
  libc : LibcState;
  timeline : list Observation.Point;
  sigchld_configured : bool;
  pending_sigkills : PTree.t unit;
  root_mapping_detached : bool
}.

Definition host_of s := timed_process_host (runtime s).
Definition current_process s pid := PTree.get pid (processes (host_of s)).
Definition host_mapping (w : Host) view :=
  host (processes w) view (semaphore_set w) (adjustments w).

Definition uses_shared_view s actor :=
  match actor with
  | Some pid => negb (root_mapping_detached s && Pos.eqb pid (root_pid (launch s)))
  | None => true
  end%bool.

Definition visible_mapping s actor :=
  if uses_shared_view s actor then mapping (host_of s) else None.

Definition runtime_for s actor :=
  if uses_shared_view s actor then runtime s
  else timed_host (host_mapping (host_of s) None) (monotonic_now (runtime s)) (pending_sleeps (runtime s)).

Definition has_running_child call (w : Host) :=
  existsb (fun '(pid, p) => (negb (Pos.eqb pid (root_pid call)) &&
    match life p with Running _ => true | Zombie _ => false end)%bool) (PTree.elements (processes w)).

Definition retain_child_mapping call w (view : option SharedView) := if has_running_child call w then view else None.

(* Remove the detached root's view from its local transition without
   hiding the same backing store from children that inherited it at fork. *)
Definition merge_runtime s actor next :=
  let w := timed_process_host next in
  let view :=
    if root_mapping_detached s then
      retain_child_mapping (launch s) w
        (if uses_shared_view s actor then mapping w else mapping (host_of s))
    else mapping w in
  timed_host (host_mapping w view) (monotonic_now next) (pending_sleeps next).

Definition timed_actor event :=
  match event with ProcessAction pid _ | EnteredSleep pid | LeftSleep pid _ => Some pid | Tick => None end.

Definition main_return (call : Invocation) s status :=
  exists p m, current_process s (root_pid call) = Some p /\ parent_pid p = None /\
    life p = Running (Returnstate (Vint status) Kstop m).

Definition byte_of_ascii a := Byte.repr (Z.of_nat (nat_of_ascii a)).
Definition ascii_of_byte b := ascii_of_nat (Z.to_nat (Byte.unsigned b)).
Definition c_string_at m p text :=
  ~ In (ascii_of_nat 0) text /\
  exists block offset, p = Vptr block offset /\
    Mem.loadbytes m block (Ptrofs.unsigned offset) (Z.of_nat (S (List.length text))) =
      Some (map (fun c => Byte (byte_of_ascii c)) text ++ [Byte Byte.zero]).
(* Use the same target-width pointer arithmetic as the generated array
   access. CompCert memory itself indexes bytes by unbounded integers. *)
Definition argv_slot offset (n : nat) :=
  Ptrofs.unsigned (Ptrofs.add offset (Ptrofs.repr (8 * Z.of_nat n))).

Definition argv_at m args p :=
  exists b ofs, p = Vptr b ofs /\
    (forall n text, nth_error args n = Some text ->
       exists v, Mem.load Mptr m b (argv_slot ofs n) = Some v /\ c_string_at m v text) /\
    Mem.load Mptr m b (argv_slot ofs (List.length args)) = Some Vnullptr.

(* The loader owns the argument vector and its strings independently of
   the libc objects whose bytes can change during an external call. *)
Definition argv_blocks_avoid m (args : list (list ascii)) argv (forbidden : block -> Prop) :=
  exists table offset, argv = Vptr table offset /\ ~ forbidden table /\
    forall n text, nth_error args n = Some text ->
      exists b ofs, Mem.load Mptr m table (argv_slot offset n) = Some (Vptr b ofs) /\
        ~ forbidden b.

Definition loader_argument_ownership globals m args argv ep stderr_cell stream_block :=
  exists errno_block offset, ep = Vptr errno_block offset /\ errno_block <> stream_block /\
    argv_blocks_avoid m args argv
      (fun b => Mem.valid_block globals b \/ b = errno_block \/ b = stderr_cell \/ b = stream_block).

(* CompCert's byte offsets are unbounded integers. A string passed by
   the process loader, including its terminator, fits in target size_t. *)
Definition argument_strings_fit call :=
  forall text, In text [program_name call; input_path call; output_path call] ->
    Z.of_nat (S (List.length text)) < Ptrofs.modulus.

Definition production_initial_with (arguments : Invocation -> Prop) program call s : Prop :=
  (coherent_paths call /\ arguments call) /\
  exists globals m main_block main_fn argv ep stderr_cell,
    ProgramLink.linked = Some program /\
    Genv.init_mem (loader_program program) = Some globals /\
    Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some stderr_cell /\
    Mem.unchanged_on (fun b _ => b <> stderr_cell /\ Mem.valid_block globals b) globals m /\
    Genv.find_symbol (Clight.globalenv program) (Ctypes.prog_main program) = Some main_block /\
    Genv.find_funct_ptr (Clight.globalenv program) main_block = Some (Internal main_fn) /\
    argv_at m [program_name call; input_path call; output_path call] argv /\
    Z.pos (root_pid call) <= Int.max_signed /\
    (exists b ofs, ep = Vptr b ofs /\ ~ Mem.valid_block globals b /\
       Mem.loadv Mint32 m ep = Some (Vint Int.zero) /\
       Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) /\
    processes (host_of s) = PTree.set (root_pid call)
      (process None ep (Running (Callstate (Internal main_fn) [int_arg 3; argv] Kstop m))) (PTree.empty _) /\
    mapping (host_of s) = None /\ semaphore_set (host_of s) = None /\
    adjustments (host_of s) = PTree.empty _ /\ pending_sleeps (runtime s) = PTree.empty _ /\
    launch s = call /\ active_output s = None /\ disk_input s = input_image call /\ disk_output s = output_image call /\
    acquired_resources s = [] /\ output_handle s = None /\ timeline s = [] /\ sigchld_configured s = false /\ pending_sigkills s = PTree.empty _ /\ root_mapping_detached s = false /\
    exists stream_block error_text,
      Mem.load Mptr m stderr_cell 0 = Some (Vptr stream_block Ptrofs.zero) /\
      Mem.valid_pointer m stream_block 0 = true /\
      libc s = initial_libc (root_pid call) (Vptr stream_block Ptrofs.zero) error_text /\
      loader_argument_ownership globals m [program_name call; input_path call; output_path call]
        argv ep stderr_cell stream_block.

Definition production_initial := production_initial_with argument_strings_fit.

Inductive ExternalReply := ExternalOK | ExternalInterrupted | ExternalFailed | CleanupFailed.

Inductive ProductionEvent :=
| KernelEvent (event : TimedEvent)
| OutputEvent (pid : positive) (result : writev_outcome)
| ExternalEvent (pid : positive) (reply : ExternalReply)
| SigkillDelivered (pid : positive).

Definition event_process event :=
  match event with
  | KernelEvent (ProcessAction pid _) | KernelEvent (EnteredSleep pid) | KernelEvent (LeftSleep pid _)
  | OutputEvent pid _ | ExternalEvent pid _ | SigkillDelivered pid => Some pid
  | KernelEvent Tick => None
  end.

Definition fault_event event : Prop :=
  match event with
  | OutputEvent _ (Transferred O) | OutputEvent _ (WritevFailed _)
  | ExternalEvent _ ExternalFailed | ExternalEvent _ CleanupFailed | SigkillDelivered _
  | KernelEvent (LeftSleep _ (SleepFailed _))
  | KernelEvent (ProcessAction _ (ForkFailed _))
  | KernelEvent (ProcessAction _ MappingFailed)
  | KernelEvent (ProcessAction _ SemaphoreCallFailed)
  | KernelEvent (ProcessAction _ (SemopEnded _ SysV.Rejected)) => True
  | KernelEvent (ProcessAction _ (Exited status)) => encoded_exit_status status <> Int.zero
  | KernelEvent (ProcessAction _ (Reaped _ status)) => status <> Int.zero
  | KernelEvent (ProcessAction _ (WaitFailed err)) => err <> 4
  | _ => False
  end.

Definition interruption_event event : Prop :=
  match event with
  | OutputEvent _ WritevInterrupted | ExternalEvent _ ExternalInterrupted
  | KernelEvent (LeftSleep _ (SignalDelivered _ _))
  | KernelEvent (ProcessAction _ (SemopEnded _ SysV.Interrupted)) => True
  | KernelEvent (ProcessAction _ (WaitFailed err)) => err = 4
  | _ => False
  end.

(* The observation function is total, so it cannot hide a kernel step.
   Its correspondence to the source trace remains a refinement obligation. *)
Record RuntimeIntegration := runtime_integration {
  kernel_points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point;
  external_call : Clight.program -> positive -> ExternalReply -> ProductionState -> ProductionState -> Prop
}.

Definition kernel_acquisitions event : list Observation.Resource :=
  match event with
  | ProcessAction _ (Forked pid) => [Observation.resource Observation.ChildProcess (Pos.to_nat pid)]
  | ProcessAction _ (Mapped base _) => [Observation.resource Observation.SharedMapping (Pos.to_nat base)]
  | ProcessAction _ (SemaphoreCreated sid) =>
      [Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid))]
  | _ => []
  end.

Definition pending_after_kernel s event :=
  match event with
  | ProcessAction pid (Exited _) | ProcessAction _ (Reaped pid _) =>
      PTree.remove pid (pending_sigkills s)
  | _ => pending_sigkills s
  end.

Definition project_kernel ext before event host' :=
  let merged := merge_runtime before (timed_actor event) host' in
  production_state merged (launch before) (active_output before) (disk_input before) (disk_output before)
    (acquired_resources before ++ kernel_acquisitions event) (output_handle before) (libc before)
    (match event with
     | Tick => timeline before
     | _ => timeline before ++ kernel_points ext (runtime before) event merged
     end) (sigchld_configured before) (pending_after_kernel before event) (root_mapping_detached before).

Definition write_output_bytes s bytes :=
  (if aliased_paths (launch s) then bytes else disk_input s, Some bytes).

Definition project_output before host' output' :=
  let '(in_bytes, out_bytes) := write_output_bytes before (map ascii_of_byte (file_contents output')) in
  production_state (merge_runtime before (Some (file_owner output')) host') (launch before) (Some output') in_bytes out_bytes
    (acquired_resources before) (output_handle before) (libc before) (timeline before) (sigchld_configured before) (pending_sigkills before) (root_mapping_detached before).

Definition sigkill_wait_status := Int.repr 9.

Definition deliver_sigkill before pid p :=
  let w := update_life (exit_semantics (host_of before) pid) pid p (Zombie sigkill_wait_status) in
  production_state
    (merge_runtime before (Some pid)
      (timed_host w (monotonic_now (runtime before)) (PTree.remove pid (pending_sleeps (runtime before)))))
    (launch before) (active_output before) (disk_input before) (disk_output before)
    (acquired_resources before) (output_handle before) (libc before) (timeline before)
    (sigchld_configured before) (PTree.remove pid (pending_sigkills before)) (root_mapping_detached before).

Inductive production_step (program : Clight.program) (ext : RuntimeIntegration) :
  ProductionState -> ProductionEvent -> ProductionState -> Prop :=
| ProductionKernel before event host' :
    timed_step MmapGuard.linux_step (runtime_for before (timed_actor event)) event host' ->
    production_step program ext before (KernelEvent event) (project_kernel ext before event host')
| ProductionOutput before output host' output' result :
    active_output before = Some output ->
    ProcessLinuxFile.linux_file_step (file_host (runtime_for before (Some (file_owner output))) output) (FileWritev result)
      (file_host host' output') ->
    production_step program ext before (OutputEvent (file_owner output) result) (project_output before host' output')
| ProductionExternal before after pid reply p ef args ret cc operands k m :
    current_process before pid = Some p ->
    life p = Running (Callstate (External ef args ret cc) operands k m) ->
    PTree.get pid (pending_sleeps (runtime before)) = None ->
    monotonic_now (runtime before) = monotonic_now (runtime after) ->
    external_call ext program pid reply before after ->
    production_step program ext before (ExternalEvent pid reply) after
| ProductionSigkill before pid p state :
    PTree.get pid (pending_sigkills before) = Some tt ->
    pid <> root_pid (launch before) -> current_process before pid = Some p ->
    parent_pid p = Some (root_pid (launch before)) -> life p = Running state ->
    production_step program ext before (SigkillDelivered pid) (deliver_sigkill before pid p).

Theorem kernel_projection_complete program ext before event host' :
  timed_step MmapGuard.linux_step (runtime_for before (timed_actor event)) event host' ->
  exists after, production_step program ext before (KernelEvent event) after /\ runtime after = merge_runtime before (timed_actor event) host'.
Proof.
  intro Step. exists (project_kernel ext before event host').
  split; [exact (ProductionKernel program ext before event host' Step) | reflexivity].
Qed.

Theorem output_projection_complete program ext before output host' output' result :
  active_output before = Some output ->
  ProcessLinuxFile.linux_file_step (file_host (runtime_for before (Some (file_owner output))) output) (FileWritev result)
    (file_host host' output') ->
  exists after, production_step program ext before (OutputEvent (file_owner output) result) after /\
    runtime after = merge_runtime before (Some (file_owner output')) host' /\ active_output after = Some output' /\
    disk_output after = Some (map ascii_of_byte (file_contents output')).
Proof.
  intros Active Step. exists (project_output before host' output').
  split; [exact (ProductionOutput program ext before output host' output' result Active Step) |].
  unfold project_output, write_output_bytes. repeat split.
Qed.

Theorem step_clock_monotone program ext s event s' :
  production_step program ext s event s' -> monotonic_now (runtime s) <= monotonic_now (runtime s').
Proof.
  destruct 1 as [before event after Step | before output after output' result Active Step | |].
  - pose proof (timed_step_monotone _ _ _ _ Step) as Clock.
    unfold runtime_for in Clock. destruct (uses_shared_view before (timed_actor event)); exact Clock.
  - inversion Step; subst. unfold project_output, write_output_bytes.
    match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ =>
      apply (f_equal monotonic_now) in Eq;
      unfold runtime_for in Eq;
      destruct (uses_shared_view before (Some (file_owner output))); cbn [monotonic_now] in Eq;
      destruct (aliased_paths (launch before)); cbn [runtime merge_runtime monotonic_now]; lia
    end.
  - lia.
  - apply Z.le_refl.
Qed.

Record ConcreteRun := concrete_run {
  at_state : nat -> ProductionState;
  action_at : nat -> option ProductionEvent
}.

Definition returned call s := exists status, main_return call s status.
Definition execution_with (initial : Clight.program -> Invocation -> ProductionState -> Prop) program ext call run :=
  initial program call (at_state run O) /\
  forall n, match action_at run n with
    | Some event => ~ returned call (at_state run n) /\
        production_step program ext (at_state run n) event (at_state run (S n))
    | None => at_state run (S n) = at_state run n /\
        (returned call (at_state run n) \/
          forall event after, ~ production_step program ext (at_state run n) event after)
    end.

Definition execution := execution_with production_initial.

Theorem execution_argument_strings_fit program ext call run :
  execution program ext call run -> argument_strings_fit call.
Proof. intros [[[_ Fits] _] _]. exact Fits. Qed.

Definition pid_enabled program ext pid s :=
  exists event after, event_process event = Some pid /\ production_step program ext s event after.
Definition fairly_scheduled program ext call run :=
  forall pid n,
    (forall j, (n <= j)%nat -> ~ returned call (at_state run j) -> pid_enabled program ext pid (at_state run j)) ->
    (exists j, (n <= j)%nat /\ returned call (at_state run j)) \/
    (exists j event, (n <= j)%nat /\ action_at run j = Some event /\ event_process event = Some pid).
Definition clock_progress call run :=
  forall n deadline,
    (exists j, (n <= j)%nat /\ returned call (at_state run j)) \/
    (exists j, (n <= j)%nat /\ deadline <= monotonic_now (runtime (at_state run j))).
Definition finite_interruptions run :=
  exists n, forall j event, (n <= j)%nat -> action_at run j = Some event -> ~ interruption_event event.
Definition allowed_schedule program ext call run :=
  fairly_scheduled program ext call run /\ clock_progress call run /\ finite_interruptions run.
Definition failure_seen run := exists n event, action_at run n = Some event /\ fault_event event.

(* IPC_RMID and waitpid use the same event families during startup and
   cleanup, so identify the actual IPC_RMID request as well as its reply. *)
Definition remove_set_request s pid :=
  exists p sg args ret cc sid k m, current_process s pid = Some p /\
    life p = Running (syscall "semctl"%string sg args ret cc [sid; int_arg 0; int_arg 0] k m).

Definition cleanup_fault s event : Prop :=
  match event with
  | ExternalEvent _ CleanupFailed => True
  | KernelEvent (ProcessAction pid SemaphoreCallFailed) => remove_set_request s pid
  | KernelEvent (ProcessAction _ (WaitFailed err)) => err <> 4
  | _ => False
  end.

Definition cleanup_available run :=
  forall n event, action_at run n = Some event -> ~ cleanup_fault (at_state run n) event.

Definition child_resources call s :=
  map (fun '(pid, _) => Observation.resource Observation.ChildProcess (Pos.to_nat pid))
      (filter (fun '(pid, _) => negb (Pos.eqb pid (root_pid call))) (PTree.elements (processes (host_of s)))).
Definition live_resources call s :=
  child_resources call s ++
  (match semaphore_set (host_of s) with
   | Some (sid, _) => [Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid))] | None => [] end) ++
  (match mapping (host_of s) with
   | Some view => [Observation.resource Observation.SharedMapping (Pos.to_nat (shared_block view))] | None => [] end) ++
  (match output_handle s with
   | Some fd => [Observation.resource Observation.FileHandle (Z.to_nat (Int.unsigned (descriptor_number fd)))]
   | None => [] end) ++
  (match input_stream (libc s) with
   | Some f => match stream_pointer f with
               | Vptr b _ => [Observation.resource Observation.FileHandle (Pos.to_nat b)]
               | _ => [] end
   | None => [] end) ++
  map (fun a => Observation.resource Observation.HeapAllocation (Pos.to_nat (ConfigOwned.id_block a)))
    (allocations (libc s)).
Definition outcome_of call s status := Observation.outcome (Int.signed status)
  (input_image call) (disk_input s) (output_image call) (disk_output s) (acquired_resources s) (live_resources call s).

Definition row_bytes (fields : list String.string) : list ascii :=
  String.list_ascii_of_string (String.concat (String.String (ascii_of_nat 44) String.EmptyString) fields) ++ [ascii_of_nat 10].
Definition csv_bytes (rows : list (list String.string)) :=
  String.list_ascii_of_string Observation.csv_header ++ [ascii_of_nat 10] ++ List.concat (map row_bytes rows).
Definition output_refines call conf records s :=
  disk_input s = input_image call /\
  exists rows, disk_output s = Some (csv_bytes rows) /\
    Observation.correct_csv conf records (timeline s) Observation.csv_header rows.

(* Blocking still requires valid syscall operands and shared-memory import. *)
Definition kernel_waiting s pid p st :=
  exists m, import_shared (visible_mapping s (Some pid)) (state_mem st) = Some m /\
    ((exists sg args ret cc wanted dst k child pr st' m',
       with_mem st m = syscall "waitpid"%string sg args ret cc [Vint wanted; dst; int_arg 0] k m /\
       child <> pid /\ current_process s child = Some pr /\ parent_pid pr = Some pid /\
       child_waits_for wanted child /\ life pr = Running st' /\
       Mem.storev Mint32 m dst (Vint Int.zero) = Some m') \/
     (exists sg args ret cc sid base ofs count k ops values,
       with_mem st m = syscall "semop"%string sg args ret cc [Vint sid; Vptr base ofs; Vlong count] k m /\
       semaphore_set (host_of s) = Some (sid, values) /\ 1 <= Int64.unsigned count <= 3 /\
       read_batch m base (Ptrofs.unsigned ofs) (Z.to_nat (Int64.unsigned count)) = Some ops /\
       SysV.may_wait ops values) \/
     (exists req, PTree.get pid (pending_sleeps (runtime s)) = Some req /\
       enter_sleep (began req) (with_mem st m) req /\ began req <= monotonic_now (runtime s) /\
       exists wake next region,
         wake_sleep p req (Z.max (deadline req) (monotonic_now (runtime s))) m wake next /\
         export_shared (visible_mapping s (Some pid)) (state_mem next) = Some region)).

Definition state_safe program ext call s :=
  disk_input s = input_image call /\
  (exists root st, current_process s (root_pid call) = Some root /\
    parent_pid root = None /\ life root = Running st) /\
  forall pid p st, current_process s pid = Some p -> life p = Running st ->
    (pid = root_pid call /\ returned call s) \/ pid_enabled program ext pid s \/ kernel_waiting s pid p st.

Inductive reachable program ext call : ProductionState -> Prop :=
| ReachInitial s : production_initial program call s -> reachable program ext call s
| ReachStep before event after : reachable program ext call before -> ~ returned call before ->
    production_step program ext before event after -> reachable program ext call after.

Theorem execution_reaches_states program ext call run :
  execution program ext call run -> forall n, reachable program ext call (at_state run n).
Proof.
  intros [Initial Steps] n. induction n as [|n IH].
  - now constructor.
  - specialize (Steps n). destruct (action_at run n) as [event |].
    + destruct Steps as [Active Step]. exact (ReachStep _ _ _ _ _ _ IH Active Step).
    + destruct Steps as [-> _]. exact IH.
Qed.

Theorem returned_state_persists program ext call run s n m :
  execution program ext call run -> at_state run n = s -> returned call s -> (n <= m)%nat ->
  at_state run m = s.
Proof.
  intros [_ Steps] At Ret LE. induction LE as [|m LE IH]; [exact At |].
  specialize (Steps m). destruct (action_at run m) as [event |].
  - destruct Steps as [Active _]. now rewrite IH in Active.
  - now destruct Steps as [-> _].
Qed.
