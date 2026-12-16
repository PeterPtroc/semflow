From Coq Require Import Relation_Operators Operators_Properties Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall
  ConfigReadReportIO ProcessCore ProcessDiagnostics.
From SemFlow Require ConfigCompareMemory ConfigHeap ConfigLibc ConfigNumberMemory ConfigOwned ConfigScan ConfigSpanMemory ConfigTask ConfigTokenMemory.
From SemFlow Require ClightLocal ProcessSequential.

Inductive StreamIndicator := EndOfFile | InputError.
Definition indicator_name indicator := match indicator with
  | EndOfFile => "feof"%string | InputError => "ferror"%string
  end.
Definition indicator_external indicator : Clight.fundef :=
  Ctypes.External (EF_external (indicator_name indicator)
    (mksignature [AST.Xptr] AST.Xint cc_default)) [tptr t_file] tint cc_default.
Definition indicator_result indicator state := Val.of_bool (match indicator with
  | EndOfFile => at_eof state | InputError => has_error state
  end).

Theorem indicator_externals_generated :
  PTree.get _feof (prog_defmap ConfigClight.prog) = Some (Gfun (indicator_external EndOfFile)) /\
  PTree.get _ferror (prog_defmap ConfigClight.prog) = Some (Gfun (indicator_external InputError)).
Proof. vm_compute. split; reflexivity. Qed.

Record InputHost := input_host {
  input_diagnostics : DiagnosticHost;
  input_owner : positive;
  input_handle : val;
  input_state : InputStream;
  input_heap : list ConfigOwned.IdAllocation
}.

Inductive InputMemoryCall :=
| ScanBytes | TokenizeWord | CompareReaderStrings | ParseDecimal
| ReleaseReaderAllocation (before after : list ConfigOwned.IdAllocation)
| DuplicateReaderAllocation (before : list ConfigOwned.IdAllocation) (reply : option ConfigOwned.IdAllocation)
| SpanReaderString.
Definition input_memory_call p kind := match kind with
  | ScanBytes => ConfigScan.memchr_call
  | TokenizeWord => ConfigTokenMemory.strtok_call
  | CompareReaderStrings => ConfigCompareMemory.strcmp_call
  | ParseDecimal => ConfigNumberMemory.strtol_call (errno_cell p)
  | SpanReaderString => ConfigSpanMemory.strspn_call
  | ReleaseReaderAllocation before after => fun pending returned => ConfigHeap.free_call before pending after returned
  | DuplicateReaderAllocation _ reply => fun pending returned => ConfigLibc.strdup_call p pending reply returned
  end.

Definition input_memory_heaps kind (current updated : list ConfigOwned.IdAllocation) := match kind with
  | ScanBytes | TokenizeWord | CompareReaderStrings | ParseDecimal | SpanReaderString => current = updated
  | ReleaseReaderAllocation before after => current = before /\ updated = after
  | DuplicateReaderAllocation before reply => current = before /\ updated = ConfigTask.duplicate_allocations before reply
  end.

Inductive InputEvent :=
| InputDiagnostic (action : DiagnosticEvent)
| InputLine (pid : positive) (reply : option (list ascii)) (status : ReadStatus)
| InputIndicator (pid : positive) (indicator : StreamIndicator) (result : val)
| InputMemory (pid : positive) (kind : InputMemoryCall).

(* During input validation the parent owns one FILE, before mmap or fork.
   Each library return is a step at the selected process's pending call.
   This state owns the libc allocation table. getline replaces only the
   optional line buffer and free removes an entry of this table. *)
Inductive input_step (ge : Clight.genv) : InputHost -> InputEvent -> InputHost -> Prop :=
| InputDiagnosticStep host host' pid f state ids action :
    diagnostic_step ge host action host' ->
    input_step ge (input_host host pid f state ids) (InputDiagnostic action) (input_host host' pid f state ids)
| InputLineStep w diagnostic pid f state p line cap before k m old reply status buffer state' current returned other :
    mapping w = None -> PTree.get pid (processes w) = Some p ->
    life p = Running (getline_request line cap f k m) -> buffer_extent before ->
    libc_getline p line cap f before state old (getline_request line cap f k m)
      reply status buffer state' current returned ->
    input_step ge (input_host (diagnostic_host w diagnostic) pid f state (line_heap before other)) (InputLine pid reply status)
      (input_host (diagnostic_host (update_life w pid p (Running returned)) diagnostic) pid f state' (line_heap buffer other))
| InputIndicatorStep w diagnostic pid f state p indicator k m ids :
    mapping w = None -> PTree.get pid (processes w) = Some p ->
    life p = Running (Clight.Callstate (indicator_external indicator) [f] k m) ->
    input_step ge (input_host (diagnostic_host w diagnostic) pid f state ids)
      (InputIndicator pid indicator (indicator_result indicator state))
      (input_host (diagnostic_host (update_life w pid p
        (Running (Clight.Returnstate (indicator_result indicator state) k m))) diagnostic) pid f state ids)
| InputMemoryStep w diagnostic pid f state p kind pending returned ids ids' :
    mapping w = None -> PTree.get pid (processes w) = Some p ->
    life p = Running pending -> input_memory_call p kind pending returned -> input_memory_heaps kind ids ids' ->
    input_step ge (input_host (diagnostic_host w diagnostic) pid f state ids) (InputMemory pid kind)
      (input_host (diagnostic_host (update_life w pid p (Running returned)) diagnostic) pid f state ids').

Definition input_c_steps ge pid := clos_refl_trans_1n _
  (fun before after => input_step ge before (InputDiagnostic (DiagnosticCore pid CStep)) after).

Lemma lift_diagnostic_c_steps ge pid before after owner handle state ids :
  diagnostic_c_steps ge pid before after ->
  input_c_steps ge pid (input_host before owner handle state ids) (input_host after owner handle state ids).
Proof.
  intro Steps. unfold diagnostic_c_steps in Steps.
  induction Steps as [s |s mid t Step Tail IH].
  - apply Relation_Operators.rt1n_refl.
  - eapply Relation_Operators.rt1n_trans with (y := input_host mid owner handle state ids).
    + apply InputDiagnosticStep. exact Step.
    + exact IH.
Qed.

Definition ordinary_steps ge := clos_refl_trans_1n _ (ClightLocal.ordinary_step ge).

Theorem ordinary_diagnostic_steps_schedule ge pid s t : ordinary_steps ge s t ->
  forall w p log, mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
    diagnostic_c_steps ge pid (diagnostic_host w log)
      (diagnostic_host (update_life w pid p (Running t)) log).
Proof.
  intros Steps w p log Map At Live.
  pose proof (ProcessSequential.unmapped_ordinary_path_schedules ge pid w p s t Map At Live Steps) as Scheduled.
  clear Steps Map At Live. induction Scheduled as [w0 |w0 mid w1 Step Rest IH].
  - apply Relation_Operators.rt1n_refl.
  - eapply Relation_Operators.rt1n_trans with (y := diagnostic_host mid log).
    + exact (ScheduledDiagnosticCore ge w0 mid log pid CStep Step).
    + exact IH.
Qed.

Theorem ordinary_input_steps_schedule ge pid s t : ordinary_steps ge s t ->
  forall w p log f state ids, mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
    input_c_steps ge pid (input_host (diagnostic_host w log) pid f state ids)
      (input_host (diagnostic_host (update_life w pid p (Running t)) log) pid f state ids).
Proof.
  intros Steps w p log f state ids Map At Live. apply lift_diagnostic_c_steps.
  eapply ordinary_diagnostic_steps_schedule; eassumption.
Qed.

(* Record the selected calls and retain the actual ordinary steps on both
   sides of each call. C-only segments contribute no external event. *)
Inductive input_path ge pid : InputHost -> list InputEvent -> InputHost -> Prop :=
| InputSilent start finish : input_c_steps ge pid start finish -> input_path ge pid start [] finish
| InputEmit start pending resumed finish action later :
    input_c_steps ge pid start pending -> input_step ge pending action resumed ->
    input_path ge pid resumed later finish -> input_path ge pid start (action :: later) finish.

Lemma input_c_steps_append ge pid first mid last :
  input_c_steps ge pid first mid -> input_c_steps ge pid mid last -> input_c_steps ge pid first last.
Proof.
  intros A B. unfold input_c_steps in *.
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Lemma input_path_append ge pid first mid last prefix suffix :
  input_path ge pid first prefix mid -> input_path ge pid mid suffix last ->
  input_path ge pid first (prefix ++ suffix) last.
Proof.
  intros Prefix Suffix. induction Prefix.
  - inversion Suffix; subst.
    + apply InputSilent. eapply input_c_steps_append; eassumption.
    + eapply InputEmit; [eapply input_c_steps_append; eassumption | eassumption | eassumption].
  - cbn [app]. eapply InputEmit; [eassumption | eassumption | auto].
Qed.

Definition replace_input_life w log pid p handle state ids next :=
  input_host (diagnostic_host (update_life w pid p (Running next)) log) pid handle state ids.

(* Lift a segment that starts from a known control state in the same
   pre-mmap host. Other processes and the two FILE states are framed. *)
Lemma input_c_steps_replace ge pid w p log f state ids s t :
  mapping w = None -> ordinary_steps ge s t ->
  input_c_steps ge pid (replace_input_life w log pid p f state ids s) (replace_input_life w log pid p f state ids t).
Proof.
  intros Map Steps. unfold replace_input_life.
  rewrite <- (replace_current_life w pid p (Running s) (Running t)).
  eapply ordinary_input_steps_schedule; [exact Steps | exact Map | apply PTree.gss | reflexivity].
Qed.

Local Lemma input_memory_call_rebase p p' kind pending returned :
  errno_cell p = errno_cell p' -> input_memory_call p kind pending returned -> input_memory_call p' kind pending returned.
Proof.
  intros Cell Called. destruct kind; try exact Called. cbn [input_memory_call] in *.
  - now rewrite <- Cell.
  - inversion Called as [sg args cc k m m' src result Run]; subst. constructor.
    inversion Run; subst; [econstructor 1 | econstructor 2]; try eassumption.
    unfold set_errno in *. now rewrite <- Cell.
Qed.

Lemma input_memory_call_schedule ge pid w p log f state kind pending returned ids ids' :
  mapping w = None -> input_memory_call p kind pending returned -> input_memory_heaps kind ids ids' ->
  input_step ge (replace_input_life w log pid p f state ids pending) (InputMemory pid kind)
    (replace_input_life w log pid p f state ids' returned).
Proof.
  intros Map Called Heap. unfold replace_input_life.
  rewrite <- (replace_current_life w pid p (Running pending) (Running returned)).
  eapply InputMemoryStep; [exact Map | apply PTree.gss | reflexivity | | exact Heap].
  eapply input_memory_call_rebase with (p := p); [reflexivity | exact Called].
Qed.

(* Invert a memory reply without having to reconstruct the process record
   at the call site. The updated lifetime leaves errno_cell unchanged. *)
Lemma input_memory_reply_at ge pid w p log f state kind pending ids dst :
  input_step ge (replace_input_life w log pid p f state ids pending) (InputMemory pid kind) dst ->
  exists ids' returned, dst = replace_input_life w log pid p f state ids' returned /\
    input_memory_heaps kind ids ids' /\ input_memory_call p kind pending returned.
Proof.
  intro Step. inversion Step; subst.
  match goal with At : PTree.get pid (processes (update_life w pid p (Running pending))) = Some _ |- _ =>
    unfold update_life, replace_processes in At; cbn [processes] in At;
    rewrite PTree.gss in At; injection At as <-
  end.
  match goal with Live : life _ = Running _ |- _ => cbn [life] in Live; injection Live as <- end.
  do 2 eexists. split.
  - unfold replace_input_life. now rewrite replace_current_life.
  - split; [eassumption | eapply input_memory_call_rebase; [|eassumption]; reflexivity].
Qed.
