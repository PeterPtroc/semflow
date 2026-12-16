From Coq Require Import Lia List PArith Relation_Operators Operators_Properties ZArith Strings.Ascii.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc Input MainClight
  ProductionComposition ProductionDiagnostics ProductionFileOpen
  ProductionMainRead ProductionReadOpen ProductionReadRequests ProductionReadStat ProductionStartup ProgramLink.

Import ListNotations.
Local Open Scope Z_scope.

Definition oversized_input_path := repeat (ascii_of_nat 97) (Z.to_nat Ptrofs.modulus).

Local Lemma repeated_path_has_no_nul n : ~ In (ascii_of_nat 0) (repeat (ascii_of_nat 97) n).
Proof. intro Member. apply repeat_spec in Member. discriminate. Qed.

Local Lemma oversized_input_path_has_no_nul : ~ In (ascii_of_nat 0) oversized_input_path.
Proof. exact (repeated_path_has_no_nul (Z.to_nat Ptrofs.modulus)). Qed.

(* The loader reads bytes using unbounded CompCert block offsets. The
   diagnostic relation additionally bounds the terminated byte count. *)
Local Lemma repeated_path_cannot_supply_perror_label n m ptr :
  Ptrofs.modulus <= Z.of_nat n ->
  c_string_at m ptr (repeat (ascii_of_nat 97) n) ->
  forall bytes, ~ ConfigLibc.dry_cstring m ptr bytes.
Proof.
  intros Oversized [_ (b & ofs & -> & Loaded)] bytes (NoNul & Fits & Read).
  set (payload := map byte_of_ascii (repeat (ascii_of_nat 97) n)).
  assert (PayloadNoNul : ~ In Byte.zero payload).
  { intro Member. unfold payload in Member.
    apply in_map_iff in Member as (c & Zero & Member).
    apply repeat_spec in Member. subst c. vm_compute in Zero. discriminate. }
  assert (Size : ConfigLibc.cstring_size payload = Z.of_nat n + 1).
  { unfold ConfigLibc.cstring_size, payload. now rewrite Zlength_correct, length_map, repeat_length. }
  assert (Whole : Mem.loadbytes m b (Ptrofs.unsigned ofs) (ConfigLibc.cstring_size payload) =
      Some (ConfigLibc.terminated_bytes payload)).
  { unfold ConfigLibc.cstring_size, ConfigLibc.terminated_bytes, payload.
    rewrite map_app, map_map, Zlength_correct, length_map.
    rewrite Nat2Z.inj_succ in Loaded. exact Loaded. }
  replace (ConfigLibc.cstring_size payload) with (ConfigLibc.cstring_size bytes +
    (ConfigLibc.cstring_size payload - ConfigLibc.cstring_size bytes)) in Whole by lia.
  assert (Nonneg : ConfigLibc.cstring_size bytes >= 0).
  { unfold ConfigLibc.cstring_size. pose proof (Zlength_nonneg bytes). lia. }
  destruct (Mem.loadbytes_split _ _ _ _ _ _ Whole Nonneg ltac:(lia)) as (prefix & tail & At & _ & Append).
  rewrite Read in At. injection At as <-.
  pose proof (ConfigLibc.terminated_prefix _ _ _ NoNul PayloadNoNul Append) as Same.
  rewrite Same, Size in Fits. lia.
Qed.

Theorem oversized_input_path_cannot_supply_perror_label m ptr :
  c_string_at m ptr oversized_input_path ->
  forall bytes, ~ ConfigLibc.dry_cstring m ptr bytes.
Proof.
  apply (repeated_path_cannot_supply_perror_label (Z.to_nat Ptrofs.modulus)).
  rewrite Z2Nat.id; [lia|pose proof Ptrofs.modulus_pos; lia].
Qed.

Local Lemma oversized_input_path_length : Z.of_nat (length oversized_input_path) = Ptrofs.modulus.
Proof.
  unfold oversized_input_path. rewrite repeat_length, Z2Nat.id; [reflexivity |].
  pose proof Ptrofs.modulus_pos. lia.
Qed.

Local Opaque oversized_input_path.

Local Lemma root_return_source call ep st s :
  single_root call ep st s -> returned call s -> exists status m, st = Returnstate (Vint status) Kstop m.
Proof.
  intros Root (status & p & m & Found & _ & Life).
  unfold current_process in Found. rewrite (root_processes _ _ _ _ Root), PTree.gss in Found.
  injection Found as <-. cbn [life] in Life. injection Life as ->. now exists status, m.
Qed.

Local Lemma oversized_perror_disables_processes points program call ep path k m s :
  ProgramLink.linked = Some program ->
  single_root call ep (Callstate ProductionReadStat.perror_external [path] k m) s ->
  output_handle s = None -> c_string_at m path oversized_input_path ->
  forall pid, ~ pid_enabled program (ProductionDiagnostics.linux_integration points) pid s.
Proof.
  intros Linked Root NoOutput Text pid (event & after & Actor & Step).
  pose proof (ProductionReadStat.perror_kernel_unsupported (globalenv program) path k m) as Unsupported.
  destruct (single_root_external_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Root Unsupported Step)
    as [(-> & _) | (reply & -> & External)]; [discriminate Actor|].
  set (p := process None ep (Running (ProductionReadRequests.perror_request path k m))).
  assert (Found : current_process s (root_pid call) = Some p).
  { unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  destruct (ProductionReadRequests.linux_external_returns_perror _ _ _ _ _ _ _ _ _ _ Found eq_refl
    (root_no_mapping _ _ _ _ Root) (root_not_detached _ _ _ _ Root) External)
    as (m' & error & log & attempt & emitted & _ & _ & _ & _ & bytes & Label).
  exact (oversized_input_path_cannot_supply_perror_label _ _ Text bytes Label).
Qed.

Local Definition clean_transition program ext call before event after :=
  ~ returned call before /\ production_step program ext before event after /\
  ~ interruption_event event /\ ~ cleanup_fault before event.

Local Definition clean_path program ext call := clos_refl_trans_1n ProductionState
  (fun before after => exists event, clean_transition program ext call before event after).

Local Lemma lift_ordinary_prefix program ext call ep first last :
  ProgramLink.linked = Some program -> ClightStackInit.ordinary_steps (globalenv program) first last ->
  forall s, single_root call ep first s ->
  exists after, clean_path program ext call s after /\ single_root call ep last after /\
    libc after = libc s /\ output_handle after = output_handle s.
Proof.
  intro Linked. induction 1 as [st | st next last Local Rest IH]; intros s Root.
  - exists s. split.
    + exact (rt1n_refl _ _ s).
    + exact (conj Root (conj eq_refl eq_refl)).
  - destruct (single_root_local_enabled program ext call ep st next s Linked Root Local) as (event & mid & Actor & Move).
    destruct (single_root_local_schedule _ _ _ _ _ _ _ _ _ Linked Root Local Move)
      as [(_ & _ & Libc & _ & Handle & _) [(-> & _) | (-> & Middle)]]; [discriminate Actor|].
    destruct (IH _ Middle) as (after & Prefix & Final & Libc' & Handle').
    exists after. split; [|split; [exact Final|split; congruence]].
    eapply Relation_Operators.rt1n_trans; [|exact Prefix].
    eexists. split; [|exact (conj Move (conj (fun H => H) (fun H => H)))].
    intro Returned. destruct (root_return_source _ _ _ _ Root Returned) as (status & m & ->). inversion Local.
Qed.

(* The finite prefix may include the actual failed fopen reply. The suffix
   has no enabled process, so it can take only clock steps. *)
Local Record continuing_from program ext call start run : Prop := {
  continuation_start : at_state run O = start;
  continuation_steps : forall n, exists event, action_at run n = Some event /\
    clean_transition program ext call (at_state run n) event (at_state run (S n));
  continuation_disabled : exists n, forall j pid, (n <= j)%nat -> ~ pid_enabled program ext pid (at_state run j);
  continuation_clock : forall n deadline, exists j, (n <= j)%nat /\ deadline <= monotonic_now (runtime (at_state run j))
}.

Local Definition prepend_step before event run := concrete_run
  (fun n => match n with O => before | S j => at_state run j end)
  (fun n => match n with O => Some event | S j => action_at run j end).

Local Lemma prepend_continuation program ext call before event after run :
  clean_transition program ext call before event after -> continuing_from program ext call after run ->
  let extended := prepend_step before event run in
  continuing_from program ext call before extended /\ (failure_seen run -> failure_seen extended).
Proof.
  intros Step [Start Moves (stop & Disabled) Clock]. cbn zeta.
  split.
  - constructor.
    + reflexivity.
    + intros [|n]; cbn [prepend_step at_state action_at]; [|apply Moves].
      exists event. now rewrite Start.
    + exists (S stop). intros [|j] pid Later; [lia|]. apply Disabled. lia.
    + intros n deadline. destruct (Clock n deadline) as (j & Later & Time).
      exists (S j). split; [lia|exact Time].
  - intros (n & fault & Action & Failed). exists (S n), fault. now split.
Qed.

Local Lemma prepend_clean_path program ext call first last :
  clean_path program ext call first last -> forall run,
  continuing_from program ext call last run ->
  exists extended, continuing_from program ext call first extended /\ (failure_seen run -> failure_seen extended).
Proof.
  induction 1 as [s | s mid last (event & Step) Tail IH]; intros run Continues.
  - exists run. now split.
  - destruct (IH run Continues) as (middle & AtMiddle & Failure).
    destruct (prepend_continuation _ _ _ _ _ _ _ Step AtMiddle) as (Extended & Failed).
    exists (prepend_step s event middle). now split; auto.
Qed.

Local Definition with_clock s now := production_state (timed_host (host_of s) now (pending_sleeps (runtime s)))
  (launch s) (active_output s) (disk_input s) (disk_output s) (acquired_resources s) (output_handle s)
  (libc s) (timeline s) (sigchld_configured s) (pending_sigkills s) (root_mapping_detached s).

Local Lemma tick_changes_clock program ext s now next :
  root_mapping_detached s = false -> now < next ->
  production_step program ext (with_clock s now) (ProductionExecution.KernelEvent Tick) (with_clock s next).
Proof.
  intros Attached Advances.
  replace (with_clock s next) with (project_kernel ext (with_clock s now) Tick
    (timed_host (host_of s) next (pending_sleeps (runtime s)))).
  - apply ProductionKernel. now apply TickTime.
  - unfold project_kernel, merge_runtime, with_clock. cbn. rewrite Attached, app_nil_r.
    now destruct (host_of s).
Qed.

Local Lemma oversized_perror_tick_continuation points program call ep path k m s :
  ProgramLink.linked = Some program -> single_root call ep (Callstate ProductionReadStat.perror_external [path] k m) s ->
  output_handle s = None -> c_string_at m path oversized_input_path ->
  exists run, continuing_from program (ProductionDiagnostics.linux_integration points) call s run.
Proof.
  intros Linked Root NoOutput Text.
  set (now := monotonic_now (runtime s)).
  set (state := fun n => with_clock s (now + Z.of_nat n)).
  assert (RootAt : forall n, single_root call ep (Callstate ProductionReadStat.perror_external [path] k m) (state n)).
  { intro n. destruct Root. constructor; assumption. }
  exists (concrete_run state (fun _ => Some (ProductionExecution.KernelEvent Tick))). constructor.
  - change (with_clock s (now + 0) = s). rewrite Z.add_0_r. unfold now. destruct s as [[]]; reflexivity.
  - intro n. exists (ProductionExecution.KernelEvent Tick). split; [reflexivity|].
    split.
    + intro Done. destruct (root_return_source _ _ _ _ (RootAt n) Done) as (status & mem & Impossible).
      discriminate Impossible.
    + split; [|tauto]. apply tick_changes_clock; [exact (root_not_detached _ _ _ _ Root)|]. lia.
  - exists O. intros j pid _.
    exact (oversized_perror_disables_processes _ _ _ _ _ _ _ _ Linked (RootAt j) NoOutput Text pid).
  - intros n deadline. set (extra := Z.to_nat (Z.max 0 (deadline - now))).
    exists (n + extra)%nat. split; [lia|]. change (deadline <= now + Z.of_nat (n + extra)).
    unfold extra. rewrite Nat2Z.inj_add, Z2Nat.id by lia. lia.
Qed.

Local Definition oversized_invocation :=
  let attrs := file_attributes Int64.zero Int64.zero Int.zero in
  invocation 1%positive [ascii_of_nat 115] oversized_input_path [ascii_of_nat 111] [] (Some []) attrs attrs.

(* Replay the counterexample against the former loader, which did not
   constrain argument lengths. The production execution uses the bound. *)
Local Definition unchecked_arguments_initial := production_initial_with (fun _ => True).

Local Lemma oversized_invocation_starts program :
  ProgramLink.linked = Some program -> exists s, unchecked_arguments_initial program oversized_invocation s.
Proof.
  intro Linked. destruct (ProductionStartup.production_startup_layout_exists (fun _ => True) program oversized_invocation 0 Linked)
    as (s & Initial & _).
  - split; intro; reflexivity.
  - change (1 <= Int.max_signed). vm_compute. discriminate.
  - cbn [oversized_invocation program_name In]. intros [Bad | []]. discriminate Bad.
  - exact oversized_input_path_has_no_nul.
  - cbn [oversized_invocation output_path In]. intros [Bad | []]. discriminate Bad.
  - exact I.
  - now exists s.
Qed.

Local Lemma oversized_open_failure_continuation points program s :
  unchecked_arguments_initial program oversized_invocation s ->
  exists run, continuing_from program (ProductionDiagnostics.linux_integration points) oversized_invocation s run /\
    failure_seen run.
Proof.
  set (call := oversized_invocation).
  set (ext := ProductionDiagnostics.linux_integration points).
  intros (_ & globals & m & main & fn & argv & ep & cell & Linked & Loaded & Stderr & Global & Symbol & Function &
    Argv & _ & Err & Processes & NoView & _ & _ & NoTimer & Launch & NoOutput & _ & _ & Acquired & NoHandle & _ & _ & _ &
    Attached & Diagnostics).
  destruct (ProductionStartup.generated_main_function_entry program main fn argv m Linked Symbol Function)
    as (frame & temps & entered & Entry & _).
  destruct (ProductionMainRead.main_entry_reaches_read_input _ _ _ _ _ _ _ _ _ _ _ Linked Symbol Function Entry Argv)
    as (path & cfg & info & main_te & ready & Read & Text & _ & _ & _ & _ & _ & Kept & _ & _ & PathWord & _).
  assert (Globals : Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals ready).
  { eapply Mem.unchanged_on_trans; [exact Global|]. eapply Mem.unchanged_on_implies; [exact Kept|].
    intros b ofs [_ Valid] _. eapply Mem.valid_block_unchanged_on; eassumption. }
  destruct Diagnostics as (stream & error_text & _ & _ & Libc & Owner).
  destruct Err as (eb & eo & -> & _ & _ & ErrAccess).
  destruct Owner as (owner & err_ofs & ErrPointer & _ & table & ofs & ArgTable & _ & Words).
  assert (owner = eb) as -> by congruence.
  destruct (Words 1%nat (input_path call) eq_refl) as (b & po & Load & Apart).
  destruct PathWord as (table' & ofs' & ArgTable' & PathLoad).
  assert (table' = table) as -> by congruence.
  assert (ofs' = ofs) as -> by congruence.
  assert (SameLoad : Mem.load Mptr ready table (argv_slot ofs 1) = Some (Vptr b po)).
  { eapply Mem.load_unchanged_on; [exact Kept| |exact Load]. intros i Range.
    eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) i Range). }
  assert (path = Vptr b po) as -> by congruence.
  set (k := ProductionMainRead.main_read_cont frame main_te) in *.
  destruct (ProductionReadOpen.read_input_calls_fopen program (Vptr b po) (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero)
    k ready globals cell Linked Loaded Stderr Globals
    ltac:(now exists b, po)) as (reader_te & mode & Open & Mode & PathArg & _).
  set (open_k := ProductionReadOpen.open_cont reader_te k) in *.
  set (request := ProductionFileOpen.fopen_input (Vptr b po) mode open_k ready) in *.
  assert (AtStart : single_root call (Vptr eb eo) (Callstate (Internal fn) [int_arg 3; argv] Kstop m) s).
  { constructor; try assumption. rewrite Acquired. apply input_phase_empty_ledger. }
  assert (StartToOpen : ClightStackInit.ordinary_steps (globalenv program)
    (Callstate (Internal fn) [int_arg 3; argv] Kstop m) request).
  { eapply Relation_Operators.rt1n_trans with (y := State fn (fn_body fn) Kstop frame temps entered).
    - apply ClightLocal.step_internal_function. exact Entry.
    - apply clos_rt_rt1n. eapply rt_trans with (y := ProductionMainRead.main_read_request frame main_te
        (Vptr b po) (Vptr cfg Ptrofs.zero) (Vptr info Ptrofs.zero) ready).
      + apply clos_rt1n_rt. exact Read.
      + apply clos_rt1n_rt. exact Open. }
  destruct (lift_ordinary_prefix _ ext _ _ _ _ Linked StartToOpen _ AtStart)
    as (before & Prefix & AtOpen & LibcBefore & HandleBefore).
  assert (Access : Mem.valid_access ready Mint32 eb (Ptrofs.unsigned eo) Writable).
  { assert (Valid : Mem.valid_block m eb).
    { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [exact ErrAccess|constructor]. }
    destruct ErrAccess as [Perm Align]. split; [|exact Align]. intros i Range.
    eapply Mem.perm_unchanged_on; [exact Kept|exact Valid|exact (Perm i Range)]. }
  destruct (Mem.valid_access_store _ _ _ _ (int_arg 36) Access) as (m' & Stored).
  set (p := process None (Vptr eb eo) (Running request)).
  set (failed := ProductionFileOpen.file_return before (root_pid call) p Vnullptr open_k m' (libc before) []).
  assert (Failed : ProductionFileOpen.input_management program (root_pid call) ExternalFailed before failed).
  { unfold failed. eapply ProductionFileOpen.FopenFailure with (err := 36).
    - unfold current_process. rewrite (root_processes _ _ _ _ AtOpen). apply PTree.gss.
    - reflexivity.
    - now rewrite LibcBefore, Libc.
    - now rewrite (root_invocation _ _ _ _ AtOpen).
    - exact Mode.
    - split; [lia|vm_compute; discriminate].
    - exact Stored. }
  assert (FailureStep : clean_transition program ext call before (ExternalEvent (root_pid call) ExternalFailed) failed).
  { split.
    - intro Returned. destruct (root_return_source _ _ _ _ AtOpen Returned) as (status & mem & Bad). discriminate Bad.
    - split; [|tauto]. apply ProductionReadOpen.linux_input_management_projects; [|exact (root_no_mapping _ _ _ _ AtOpen)|exact Failed].
      rewrite (root_no_timer _ _ _ _ AtOpen). apply PTree.gempty. }
  assert (AtFailed : single_root call (Vptr eb eo) (Returnstate Vnullptr open_k m') failed).
  { now apply ProductionReadOpen.input_file_return_no_acquisition. }
  pose proof (ProductionReadStat.failed_fopen_requests_perror program reader_te k m' b po Linked PathArg) as Diagnose.
  destruct (lift_ordinary_prefix _ ext _ _ _ _ Linked Diagnose _ AtFailed)
    as (after & Diagnosis & AtError & _ & HandleAfter).
  assert (NoHandleAfter : output_handle after = None).
  { rewrite HandleAfter. change (output_handle before = None). congruence. }
  assert (TextAfter : c_string_at m' (Vptr b po) oversized_input_path).
  { destruct Text as (NoNul & b' & po' & Ptr & Bytes). injection Ptr as <- <-.
    split; [exact NoNul|]. exists b, po. split; [reflexivity|].
    rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Stored) by (left; intro Bad; apply Apart; tauto).
    exact Bytes. }
  destruct (oversized_perror_tick_continuation points program call _ _ _ _ after Linked AtError NoHandleAfter TextAfter)
    as (ticks & Ticks).
  destruct (prepend_clean_path _ _ _ _ _ Diagnosis ticks Ticks) as (error_run & ErrorRun & _).
  destruct (prepend_continuation _ _ _ _ _ _ _ FailureStep ErrorRun) as (failed_run & _).
  destruct (prepend_clean_path _ _ _ _ _ Prefix _ failed_run) as (run & Continues & HasFailure).
  exists run. split; [exact Continues|]. apply HasFailure.
  exists O, (ExternalEvent (root_pid call) ExternalFailed). split; [reflexivity|exact I].
Qed.

Theorem oversized_path_allows_nonreturning_failure points program :
  ProgramLink.linked = Some program ->
  exists call run,
    ProductionComposition.invalid_invocation call /\
    execution_with unchecked_arguments_initial program (ProductionDiagnostics.linux_integration points) call run /\
    allowed_schedule program (ProductionDiagnostics.linux_integration points) call run /\
    failure_seen run /\ cleanup_available run /\ (forall n, ~ returned call (at_state run n)).
Proof.
  intro Linked. destruct (oversized_invocation_starts _ Linked) as (start & Initial).
  destruct (oversized_open_failure_continuation points _ _ Initial)
    as (run & Continues & Failed).
  destruct Continues as [Start Moves [stop Disabled] Clock].
  exists oversized_invocation, run. split.
  { intros conf records [_ Parses]. change (Input.input_tokens [] conf records) in Parses. inversion Parses. }
  split.
  { split; [now rewrite Start|]. intro n. destruct (Moves n) as (event & -> & NotReturned & Step & _). now split. }
  split.
  { split.
    - intros pid n Always. exfalso. set (j := Nat.max stop n).
      destruct (Moves j) as (event & Action & NotReturned & _).
      exact (Disabled j pid (Nat.le_max_l stop n) (Always j (Nat.le_max_r stop n) NotReturned)).
    - split.
      + intros n deadline. right. apply Clock.
      + exists O. intros n event _ Action. destruct (Moves n) as (actual & At & _ & _ & NoInterrupt & _).
        rewrite Action in At. now injection At as <-. }
  split; [exact Failed|]. split.
  - intros n event Action. destruct (Moves n) as (actual & At & _ & _ & _ & Clean).
    rewrite Action in At. now injection At as <-.
  - intro n. destruct (Moves n) as (event & _ & NotReturned & _). exact NotReturned.
Qed.

Theorem linux_integration_invalid_input_safety_counterexample points :
  ~ ProductionComposition.invalid_input_safety_with_startup unchecked_arguments_initial
      (ProductionDiagnostics.linux_integration points).
Proof.
  intro Safe. destruct ProgramLink.linked_exists as (program & Linked).
  destruct (oversized_path_allows_nonreturning_failure points program Linked)
    as (call & run & Invalid & Exec & Allowed & _ & _ & NeverReturns).
  destruct (Safe _ _ _ Linked Invalid Exec Allowed) as (_ & _ & n & status & Returned & _).
  exact (NeverReturns n (ex_intro _ status Returned)).
Qed.

Theorem linux_integration_recoverable_failure_safety_counterexample points :
  ~ ProductionComposition.recoverable_failure_safety_with_startup unchecked_arguments_initial
      (ProductionDiagnostics.linux_integration points).
Proof.
  intro Safe. destruct ProgramLink.linked_exists as (program & Linked).
  destruct (oversized_path_allows_nonreturning_failure points program Linked)
    as (call & run & _ & Exec & Allowed & Failed & Cleanup & NeverReturns).
  destruct (Safe _ _ _ Linked Exec Allowed Failed) as (_ & _ & Terminates).
  destruct (Terminates Cleanup) as (n & Returned). exact (NeverReturns n Returned).
Qed.

Theorem oversized_invocation_rejected_by_loader program s :
  ~ production_initial program oversized_invocation s.
Proof.
  intros [[_ Fits] _].
  specialize (Fits oversized_input_path ltac:(now right; left)).
  rewrite Nat2Z.inj_succ, oversized_input_path_length in Fits. lia.
Qed.

