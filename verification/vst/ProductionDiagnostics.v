From Coq Require Import Bool List ZArith Lia Strings.String Numbers.DecimalString.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require ConfigLibc ConfigReadReportIO ConfigWords MainClight ProcessDiagnostics
  ProductionFileOpen ProductionInput ProductionKill ProductionLibc ProductionOutputFile ProductionSignalSetup ProductionUnmap.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition fprintf_cc := {| cc_vararg := Some 2; cc_unproto := false; cc_structret := false |}.
Definition fprintf_fn : Clight.fundef := External
  (EF_external "fprintf"%string (mksignature [AST.Xptr; AST.Xptr] AST.Xint fprintf_cc))
  [tptr (Tstruct MainClight.__IO_FILE noattr); tptr tuchar] tint fprintf_cc.
Definition strerror_fn : Clight.fundef := External
  (EF_external "strerror"%string (mksignature [AST.Xint] AST.Xptr cc_default)) [tint] (tptr tuchar) cc_default.

Theorem generated_diagnostic_declarations :
  PTree.get MainClight._fprintf (prog_defmap MainClight.prog) = Some (Gfun fprintf_fn) /\
  PTree.get MainClight._strerror (prog_defmap MainClight.prog) = Some (Gfun strerror_fn).
Proof. vm_compute. split; reflexivity. Qed.

Inductive literal_message := OutputNotRegular | InputOutputAlias | UnknownChild.
Definition literal_text message := match message with
  | OutputNotRegular => "output must be a regular file"%string
  | InputOutputAlias => "input and output refer to the same file"%string
  | UnknownChild => "waitpid returned an unknown child"%string
  end.
Definition newline := [Byte.repr 10].
Definition literal_bytes message := ConfigWords.bytes (literal_text message) ++ newline.

(* Fixed production formats. The parser's two formats remain in the
   input-session relation. fprintf consumes the actual variadic operands. *)
Inductive diagnostic_format m : val -> list val -> list byte -> ExternalReply -> Prop :=
| LiteralMessage fmt message :
    ConfigLibc.dry_cstring m fmt (literal_bytes message) ->
    diagnostic_format m fmt [] (literal_bytes message)
      (match message with UnknownChild => ExternalFailed | _ => ExternalOK end)
| WorkerErrorMessage fmt actor reason name detail :
    ConfigLibc.dry_cstring m fmt (ConfigWords.bytes "%s: %s"%string ++ newline) ->
    ConfigLibc.dry_cstring m actor name -> ConfigLibc.dry_cstring m reason detail ->
    diagnostic_format m fmt [actor; reason] (name ++ ConfigWords.bytes ": "%string ++ detail ++ newline) ExternalOK
| WorkerStatusMessage fmt actor name status :
    ConfigLibc.dry_cstring m fmt (ConfigWords.bytes "%s exited with status %d"%string ++ newline) ->
    ConfigLibc.dry_cstring m actor name ->
    diagnostic_format m fmt [actor; Vint status]
      (name ++ ConfigWords.bytes (" exited with status " ++ NilZero.string_of_int (Z.to_int (Int.signed status)))%string ++ newline)
      ExternalOK
| UsageMessage fmt arg name :
    ConfigLibc.dry_cstring m fmt (ConfigWords.bytes "usage: %s input.txt output.csv"%string ++ newline) ->
    ConfigLibc.dry_cstring m arg name ->
    diagnostic_format m fmt [arg]
      (ConfigWords.bytes "usage: "%string ++ name ++ ConfigWords.bytes " input.txt output.csv"%string ++ newline) ExternalOK.

Fixpoint through_first_nul (bytes : list byte) := match bytes with
  | [] => []
  | b :: rest => if Byte.eq b Byte.zero then [] else b :: through_first_nul rest
  end.

(* The C consumer sees a NUL-terminated string. An arbitrary locale
   table is interpreted through its visible, representable prefix. *)
Definition strerror_text log err :=
  firstn (Z.to_nat Int.max_signed) (through_first_nul (ProcessDiagnostics.stderr_error_text log err)).

Local Lemma through_first_nul_has_no_nul bytes : ~ In Byte.zero (through_first_nul bytes).
Proof.
  induction bytes as [|b rest IH]; [cbn; tauto |].
  cbn [through_first_nul]. destruct (Byte.eq b Byte.zero) eqn:Test; [cbn; tauto |].
  intros [Same | Inside]; [subst b; rewrite Byte.eq_true in Test; discriminate | contradiction].
Qed.

Inductive readonly_text m (text : list byte) : val -> mem -> Prop :=
| AllocateReadonlyText allocated b initialized final :
    Mem.alloc m 0 (ConfigLibc.cstring_size text) = (allocated, b) ->
    Mem.storebytes allocated b 0 (ConfigLibc.terminated_bytes text) = Some initialized ->
    Mem.drop_perm initialized b 0 (ConfigLibc.cstring_size text) Readable = Some final ->
    readonly_text m text (Vptr b Ptrofs.zero) final.

Theorem strerror_text_materializes m log err :
  exists ptr m', readonly_text m (strerror_text log err) ptr m' /\
    ConfigLibc.dry_cstring m' ptr (strerror_text log err).
Proof.
  set (text := strerror_text log err).
  set (n := ConfigLibc.cstring_size text).
  assert (Len : Z.of_nat (List.length (ConfigLibc.terminated_bytes text)) = n).
  { unfold n. rewrite <- Zlength_correct. apply ConfigLibc.terminated_size. }
  destruct (Mem.alloc m 0 n) as [allocated b] eqn:Allocated.
  destruct (Mem.range_perm_storebytes allocated b 0 (ConfigLibc.terminated_bytes text)) as [initialized Store].
  { rewrite Len. intros ofs InRange. apply Mem.perm_implies with (p1 := Freeable).
    - eapply Mem.perm_alloc_2; [exact Allocated | lia].
    - constructor. }
  destruct (Mem.range_perm_drop_2 initialized b 0 n Readable) as [final Drop].
  { intros ofs InRange. eapply Mem.perm_storebytes_1; [exact Store |]. eapply Mem.perm_alloc_2; eassumption. }
  exists (Vptr b Ptrofs.zero), final. split; [econstructor; eassumption |].
  change (~ In Byte.zero text /\ n < Ptrofs.modulus /\
    Mem.loadbytes final b (Ptrofs.unsigned Ptrofs.zero) n = Some (ConfigLibc.terminated_bytes text)).
  split.
  - intro Contains. apply (through_first_nul_has_no_nul (ProcessDiagnostics.stderr_error_text log err)).
    unfold text, strerror_text in Contains. eapply firstn_In; eassumption.
  - split.
    + unfold n, ConfigLibc.cstring_size, text, strerror_text. rewrite Zlength_correct, length_firstn.
      assert (Limit : forall j, (Nat.min (Z.to_nat Int.max_signed) j <= Z.to_nat Int.max_signed)%nat)
        by (intro; apply Nat.le_min_l).
      pose proof (proj1 (Nat2Z.inj_le _ _)
        (Limit (List.length (through_first_nul (ProcessDiagnostics.stderr_error_text log err))))) as Bound.
      cbn beta in Bound. rewrite Z2Nat.id in Bound by (change (0 <= 2147483647); lia).
      assert (Fits : Int.max_signed + 1 < Ptrofs.modulus) by (vm_compute; reflexivity). lia.
    + rewrite Ptrofs.unsigned_zero. erewrite Mem.loadbytes_drop by (exact Drop || (right; right; right; constructor)).
      rewrite <- Len. eapply Mem.loadbytes_storebytes_same; exact Store.
Qed.

Definition append_stderr (log : ProcessDiagnostics.DiagnosticStream) emitted :=
  ProcessDiagnostics.diagnostic_stream (ProcessDiagnostics.stderr_owner log) (ProcessDiagnostics.stderr_pointer log)
    (ProcessDiagnostics.stderr_bytes log ++ emitted) (ProcessDiagnostics.stderr_lines log)
    (ProcessDiagnostics.stderr_end_attempts log) (ProcessDiagnostics.stderr_error_text log).

Definition stderr_inherited log pid p :=
  ProcessDiagnostics.stderr_owner log = pid \/ parent_pid p = Some (ProcessDiagnostics.stderr_owner log).

Inductive diagnostic_reply s pid p : state -> ExternalReply -> state -> LibcState -> Prop :=
| PrintDiagnostic log fmt operands k m m' bytes reply ret error emitted b ofs :
    diagnostics (libc s) = Some log -> stderr_inherited log pid p ->
    ProcessDiagnostics.stderr_pointer log = Vptr b ofs -> Mem.valid_pointer m b (Ptrofs.unsigned ofs) = true ->
    diagnostic_format m fmt operands bytes reply ->
    ConfigReadReportIO.report_effect bytes ret error emitted -> ConfigReadReportIO.report_errno p m error m' ->
    diagnostic_reply s pid p (Callstate fprintf_fn (Vptr b ofs :: fmt :: operands) k m) reply
      (Returnstate (Vint ret) k m')
      (libc_state (input_stream (libc s)) (Some (append_stderr log emitted)) (allocations (libc s)))
| LookupErrorText log err k m m' ptr :
    diagnostics (libc s) = Some log -> stderr_inherited log pid p ->
    readonly_text m (strerror_text log err) ptr m' ->
    diagnostic_reply s pid p (Callstate strerror_fn [Vint err] k m) ExternalOK
      (Returnstate ptr k m') (libc s).

Inductive scheduled_diagnostic : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| ScheduleDiagnostic s pid p before imported reply after view updated :
    current_process s pid = Some p -> life p = Running before ->
    import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
    diagnostic_reply s pid p (with_mem before imported) reply after updated ->
    export_shared (visible_mapping s (Some pid)) (state_mem after) = Some view ->
    scheduled_diagnostic pid reply s (ProductionLibc.update_libc s pid p after view updated).

Definition integrate_diagnostics ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => scheduled_diagnostic pid reply s s' \/ external_call ext program pid reply s s').

(* Close the union of the application-specific external steps. The only
   remaining parameter picks kernel observation points. *)
Definition linux_integration points := integrate_diagnostics
  (ProductionUnmap.integrate_cleanup (runtime_integration points (fun _ _ _ _ _ => False))).

Theorem scheduled_diagnostic_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> scheduled_diagnostic pid reply s s' ->
  production_step program (integrate_diagnostics ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Step. inversion Step as
    [s0 who p before imported code after view updated Found Life Imported Call Exported]; subst s0 who code s'.
  assert (Pending : exists ef args ret cc operands k m, before = Callstate (External ef args ret cc) operands k m).
  { destruct before; inversion Call; subst; repeat eexists. }
  destruct Pending as (ef & args & ret & cc & operands & k & m & ->).
  eapply ProductionExternal; [exact Found | exact Life | exact Idle | reflexivity | now left].
Qed.

Theorem scheduled_diagnostic_frames_application_resources pid reply s s' :
  scheduled_diagnostic pid reply s s' ->
  launch s' = launch s /\ disk_input s' = disk_input s /\ disk_output s' = disk_output s /\
  acquired_resources s' = acquired_resources s /\ output_handle s' = output_handle s /\
  input_stream (libc s') = input_stream (libc s) /\ allocations (libc s') = allocations (libc s) /\
  (forall other, other <> pid -> current_process s' other = current_process s other).
Proof.
  inversion 1 as [s0 who p before imported code after view updated Found Life Imported Call Exported]; subst s0 who code s'.
  inversion Call; subst; repeat split; intros other Other; apply PTree.gso; exact Other.
Qed.

Theorem linux_external_frames_invocation_and_distinct_input points program pid reply s s' :
  external_call (linux_integration points) program pid reply s s' ->
  launch s' = launch s /\ (aliased_paths (launch s) = false -> disk_input s' = disk_input s).
Proof.
  cbn [linux_integration integrate_diagnostics ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct (scheduled_diagnostic_frames_application_resources _ _ _ _ Print) as [Launch [Disk _]]. auto.
  - inversion Unmap; subst; auto.
  - inversion Kill; subst; auto.
  - destruct (ProductionSignalSetup.scheduled_signal_setup_frames_resources _ _ _ _ Signal) as [Launch [_ [_ [Disk _]]]]. auto.
  - destruct (ProductionLibc.scheduled_libc_frames_resources _ _ _ Libc) as [Launch [Disk _]]. auto.
  - split.
    + destruct Output; reflexivity.
    + intro Distinct. exact (proj2 (ProductionOutputFile.output_management_preserves_distinct_input _ _ _ _ _ Distinct Output)).
  - destruct (ProductionFileOpen.input_management_preserves_images _ _ _ _ _ Input) as [Launch [Disk _]]. auto.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.project_reader. destruct next; auto.
  - contradiction.
Qed.

Theorem linux_step_frames_invocation_and_distinct_input points program s event s' :
  production_step program (linux_integration points) s event s' ->
  launch s' = launch s /\ (aliased_paths (launch s) = false -> disk_input s' = disk_input s).
Proof.
  destruct 1 as [before action local Step | before output local output' result Open Step |
                  before after pid reply p ef args ret cc operands k m Found Life Idle Clock External |
                  before pid p st Queued Child Found Parent Life].
  - split; reflexivity.
  - unfold project_output, write_output_bytes. split.
    + now destruct (aliased_paths (launch before)).
    + intro Distinct. now rewrite Distinct.
  - eapply linux_external_frames_invocation_and_distinct_input. exact External.
  - split; reflexivity.
Qed.

Theorem linux_reachable_invocation_and_distinct_input points program call s :
  reachable program (linux_integration points) call s ->
  launch s = call /\ coherent_paths call /\
  (aliased_paths call = false -> disk_input s = input_image call).
Proof.
  induction 1 as [s Initial | s event s' Reach IH Active Step].
  - unfold production_initial in Initial.
    destruct Initial as [[Coherent _] [globals [m [main [fn [argv [ep [cell Fields]]]]]]]].
    destruct Fields as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Launch & _ & Input & _).
    auto.
  - destruct IH as [Launch [Paths Disk]].
    destruct (linux_step_frames_invocation_and_distinct_input _ _ _ _ _ Step) as [Framed Preserved].
    split; [now rewrite Framed |]. split; [exact Paths |].
    intro Distinct. rewrite Preserved; [now apply Disk | now rewrite Launch].
Qed.
