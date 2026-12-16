From Coq Require Import Bool List PArith Strings.String.
From compcert Require Import AST Ctypes Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProductionExecution.
From SemFlow Require ConfigEndDiagnostics ConfigGetlineCall ConfigHeap ConfigLibc ConfigOwned ConfigReadReportIO ProcessDiagnostics ProcessInput
  ProcessInputClose ProductionDiagnostics ProductionFileOpen ProductionInput ProductionKill ProductionLibc
  ProductionOutputFile ProductionSignalSetup ProductionUnmap.

Import ListNotations.

Definition read_management_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      String.eqb name "fopen" || String.eqb name "fileno" || String.eqb name "fstat"
  | _ => false
  end.

Local Ltac no_read_manager Manager :=
  match goal with
  | Lookup : PTree.get ?actor (processes ?w) = Some ?p, Life : life ?p = Running ?st |- _ =>
      let Name := fresh "Name" in
      pose proof (Manager _ _ Lookup Life) as Name;
      try match goal with local := _ : state |- _ => unfold local in Name end;
      change (false = true) in Name; discriminate Name
  end.

Local Lemma reader_diagnostic_excludes_management ge w log w' event pid :
  ProcessDiagnostics.diagnostic_step ge (ProcessDiagnostics.diagnostic_host w log) event w' ->
  (match event with
   | ProcessDiagnostics.DiagnosticCore _ _ => None
   | ProcessDiagnostics.DiagnosticLine who _ | ProcessDiagnostics.DiagnosticEnd who _ _ => Some who
   end) = Some pid ->
  (forall p st, PTree.get pid (processes w) = Some p -> life p = Running st -> read_management_call st = true) -> False.
Proof.
  intros Step Class Manager. inversion Step; subst.
  - discriminate Class.
  - injection Class as <-. no_read_manager Manager.
  - injection Class as <-. destruct kind; no_read_manager Manager.
Qed.

Local Lemma reader_memory_call_excludes_management p kind st after :
  ProcessInput.input_memory_call p kind st after -> read_management_call st = false.
Proof. destruct kind; cbn [ProcessInput.input_memory_call]; inversion 1; reflexivity. Qed.

Theorem linux_reader_excludes_input_management_requests program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> read_management_call st = true) ->
  ProductionInput.reader_external program pid reply s s' -> False.
Proof.
  intros Manager External. revert Manager.
  destruct External as [before session event next who code Active Step Class Visible]. intro Manager.
  unfold current_process in Manager.
  unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
  destruct (diagnostics (libc before)) as [log|] eqn:Log;
    destruct (input_stream (libc before)) as [stream|] eqn:Stream; try discriminate Active;
    injection Active as <-; inversion Step; subst; clear Step.
  - match goal with Read : ProcessInput.input_step _ _ _ _ |- _ => inversion Read; subst end.
    + eapply reader_diagnostic_excludes_management; [eassumption | | exact Manager].
      destruct action0; cbn in Class |- *; congruence.
    + destruct status; cbn [ProductionInput.reader_reply] in Class; injection Class as <- <-;
        no_read_manager Manager.
    + cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
      destruct indicator; no_read_manager Manager.
    + match type of Class with
      | ProductionInput.reader_reply (ProcessInputClose.ReaderInput (ProcessInput.InputMemory ?actor ?operation)) = _ =>
          assert (Actor : actor = who) by
            (destruct operation; try destruct reply; cbn [ProductionInput.reader_reply] in Class; congruence);
          subst who
      end.
      match goal with
      | Call : ProcessInput.input_memory_call ?pr ?kind ?pending ?returned,
        Lookup : PTree.get _ (processes _) = Some ?pr, Life : life ?pr = Running ?pending |- _ =>
          let Name := fresh "Name" in pose proof (Manager _ _ Lookup Life) as Name;
          rewrite (reader_memory_call_excludes_management _ _ _ _ Call) in Name; discriminate Name
      end.
  - match goal with Run : ProcessInputClose.libc_fclose _ _ _ _ _ |- _ => inversion Run; subst end.
    destruct reply; cbn [ProductionInput.reader_reply] in Class; injection Class as <- <-;
      no_read_manager Manager.
  - eapply reader_diagnostic_excludes_management; [eassumption | | exact Manager].
    destruct action; cbn in Class |- *; congruence.
Qed.

Local Lemma read_management_with_mem st m : read_management_call (with_mem st m) = read_management_call st.
Proof. now destruct st. Qed.

Theorem linux_external_at_input_management points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> read_management_call st = true) ->
  mapping (host_of s) = None -> output_handle s = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionFileOpen.input_management program pid reply s s'.
Proof.
  intros Manager Unmapped NoOutput.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
       Reply : ProductionDiagnostics.diagnostic_reply _ _ ?p (with_mem ?st ?m) _ _ _ |- _ =>
      assert (Name : read_management_call (with_mem st m) = true)
        by (rewrite read_management_with_mem; now apply (Manager _ _ At Life));
      revert Name; inversion Reply; subst; discriminate
    end.
  - inversion Unmap; subst; congruence.
  - inversion Kill; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
       Reply : ProductionKill.kill_reply _ _ ?p _ (with_mem ?st ?m) _ _ _ |- _ =>
      assert (Name : read_management_call (with_mem st m) = true)
        by (rewrite read_management_with_mem; now apply (Manager _ _ At Life));
      revert Name; inversion Reply; subst; discriminate
    end.
  - inversion Signal; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
       Reply : ProductionSignalSetup.signal_setup_reply ?p _ (with_mem ?st ?m) _ _ _ |- _ =>
      assert (Name : read_management_call (with_mem st m) = true)
        by (rewrite read_management_with_mem; now apply (Manager _ _ At Life));
      revert Name; inversion Reply; subst; discriminate
    end.
  - inversion Libc; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
       Reply : ProductionLibc.libc_reply _ _ ?p (with_mem ?st ?m) _ _ |- _ =>
      assert (Name : read_management_call (with_mem st m) = true)
        by (rewrite read_management_with_mem; now apply (Manager _ _ At Life));
      revert Name; inversion Reply; subst
    end.
    + match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free; subst; discriminate end.
    + match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
        inversion Report; subst; discriminate
      end.
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt; subst; discriminate end.
  - inversion Output; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
       Reply : ProductionOutputFile.output_reply _ _ _ ?p (with_mem ?st ?m) _ _ _ |- _ =>
      assert (Name : read_management_call (with_mem st m) = true)
        by (rewrite read_management_with_mem; now apply (Manager _ _ At Life));
      revert Name; inversion Reply; subst; try solve [discriminate | congruence]
    end.
  - exact Input.
  - exfalso. eapply linux_reader_excludes_input_management_requests; eassumption.
  - contradiction.
Qed.

Definition perror_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ => String.eqb name "perror"
  | _ => false
  end.

Definition reader_stdio_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      String.eqb name "getline" || String.eqb name "feof" || String.eqb name "ferror" || String.eqb name "fclose"
  | _ => false
  end.

(* While FILE is open, parser memory calls share the reader session with
   stdio. The separate post-read free rule requires a closed stream. *)
Definition reader_memory_call st :=
  match st with
  | Callstate (External EF_free _ _ _) _ _ _ => true
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      String.eqb name "memchr" || String.eqb name "strtok_r" || String.eqb name "strcmp" ||
      String.eqb name "strtol" || String.eqb name "strdup" || String.eqb name "strspn"
  | _ => false
  end.

Definition reader_active_call st := reader_stdio_call st || reader_memory_call st.

Definition reader_line_report_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) [_; _; Vlong _; _] _ _ => String.eqb name "fprintf"
  | _ => false
  end.

Local Lemma diagnostic_format_excludes_reader_line m stderr fmt operands bytes reply k :
  ProductionDiagnostics.diagnostic_format m fmt operands bytes reply ->
  reader_line_report_call (Callstate ProductionDiagnostics.fprintf_fn (stderr :: fmt :: operands) k m) = false.
Proof.
  destruct 1; try destruct actor; try destruct arg;
    cbn [ConfigLibc.dry_cstring] in *; try contradiction; reflexivity.
Qed.

Local Definition read_report_or_reader_call st :=
  (perror_call st || reader_active_call st) || reader_line_report_call st.

Local Lemma read_report_or_reader_with_mem st m : read_report_or_reader_call (with_mem st m) = read_report_or_reader_call st.
Proof. now destruct st. Qed.

Local Ltac caller_read_report_or_reader Caller :=
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
    let Name := fresh "Name" in pose proof (Caller _ _ At Life) as Name;
    lazymatch goal with
    | Reply : ProductionDiagnostics.diagnostic_reply _ _ ?p (with_mem ?st ?m) _ _ _ |- _ =>
      rewrite <- (read_report_or_reader_with_mem st m) in Name; revert Name; inversion Reply; subst;
      try solve [discriminate | match goal with
        | Format : ProductionDiagnostics.diagnostic_format ?dry ?fmt ?args ?bytes ?reply
          |- read_report_or_reader_call (Callstate _ (?stderr :: ?fmt :: ?args) ?k ?dry) = true -> _ =>
          unfold read_report_or_reader_call;
          rewrite (diagnostic_format_excludes_reader_line dry stderr fmt args bytes reply k Format); discriminate
        end]
    | Reply : ProductionKill.kill_reply _ _ ?p _ (with_mem ?st ?m) _ _ _ |- _ =>
      rewrite <- (read_report_or_reader_with_mem st m) in Name; revert Name; inversion Reply; subst; discriminate
    | Reply : ProductionSignalSetup.signal_setup_reply ?p _ (with_mem ?st ?m) _ _ _ |- _ =>
      rewrite <- (read_report_or_reader_with_mem st m) in Name; revert Name; inversion Reply; subst; discriminate
    | Reply : ProductionOutputFile.output_reply _ _ _ ?p (with_mem ?st ?m) _ _ _ |- _ =>
      rewrite <- (read_report_or_reader_with_mem st m) in Name; revert Name; inversion Reply; subst;
      try solve [discriminate | congruence]
    | _ => revert Name; discriminate
    end
  end.

(* These calls use the two reader-facing parts of the external union. *)
Local Lemma linux_external_at_read_report_or_reader points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> read_report_or_reader_call st = true) ->
  mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  (reply = ExternalOK /\ ProductionLibc.scheduled_libc pid s s') \/
  ProductionInput.reader_external program pid reply s s'.
Proof.
  intros Caller Unmapped.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [Libc | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. caller_read_report_or_reader Caller.
  - inversion Unmap; subst; congruence.
  - inversion Kill; subst. caller_read_report_or_reader Caller.
  - inversion Signal; subst. caller_read_report_or_reader Caller.
  - now left.
  - inversion Output; subst. caller_read_report_or_reader Caller.
  - inversion Input; subst; caller_read_report_or_reader Caller.
  - now right.
  - contradiction.
Qed.

(* perror participates in both projections of the same end-report contract. *)
Theorem linux_external_at_perror points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> perror_call st = true) ->
  mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  (reply = ExternalOK /\ ProductionLibc.scheduled_libc pid s s') \/
  ProductionInput.reader_external program pid reply s s'.
Proof.
  intros Caller Map External.
  eapply linux_external_at_read_report_or_reader; [|exact Map|exact External].
  unfold read_report_or_reader_call. intros p st At Live. now rewrite (Caller _ _ At Live).
Qed.

Theorem linux_external_at_reader_stdio points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> reader_stdio_call st = true) ->
  mapping (host_of s) = None -> output_handle s = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionInput.reader_external program pid reply s s'.
Proof.
  intros Caller Unmapped NoOutput External.
  assert (Along : forall p st, current_process s pid = Some p -> life p = Running st ->
      read_report_or_reader_call st = true).
  { unfold read_report_or_reader_call, reader_active_call. intros p st At Live. rewrite (Caller _ _ At Live), orb_true_l, orb_true_r, orb_true_l. reflexivity. }
  destruct (linux_external_at_read_report_or_reader _ _ _ _ _ _ Along Unmapped External)
    as [[_ Libc] | Reader]; [|exact Reader].
  inversion Libc; subst.
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
     Reply : ProductionLibc.libc_reply _ _ ?p (with_mem ?st ?m) _ _ |- _ =>
    let Name := fresh "Name" in pose proof (Caller _ _ At Life) as Name;
    assert (Frame : reader_stdio_call (with_mem st m) = reader_stdio_call st) by (now destruct st);
    rewrite <- Frame in Name; revert Name; inversion Reply; subst
  end.
  - match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free; subst; discriminate end.
  - match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
      inversion Report; subst; discriminate
    end.
  - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt; subst; discriminate end.
Qed.

(* With an open stream, neither the post-read free rule nor the perror
   rule implements a parser memory or stdio request. *)
Theorem linux_external_at_open_reader_call points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> reader_active_call st = true) ->
  mapping (host_of s) = None -> output_handle s = None -> input_stream (libc s) <> None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionInput.reader_external program pid reply s s'.
Proof.
  intros Caller Unmapped NoOutput Open External.
  assert (Along : forall p st, current_process s pid = Some p -> life p = Running st ->
      read_report_or_reader_call st = true).
  { unfold read_report_or_reader_call. intros p st At Live. now rewrite (Caller _ _ At Live), orb_true_r. }
  destruct (linux_external_at_read_report_or_reader _ _ _ _ _ _ Along Unmapped External)
    as [[_ Libc] | Reader]; [|exact Reader].
  inversion Libc; subst.
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
     Reply : ProductionLibc.libc_reply _ _ ?p (with_mem ?st ?m) _ _ |- _ =>
    let Name := fresh "Name" in pose proof (Caller _ _ At Life) as Name;
    assert (Frame : reader_active_call (with_mem st m) = reader_active_call st) by (now destruct st);
    rewrite <- Frame in Name; revert Name; inversion Reply; subst
  end.
  - congruence.
  - match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
      inversion Report; subst; discriminate
    end.
  - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt; subst; discriminate end.
Qed.

Theorem linux_external_at_reader_line_report points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> reader_line_report_call st = true) ->
  mapping (host_of s) = None -> output_handle s = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ProductionInput.reader_external program pid reply s s'.
Proof.
  intros Caller Unmapped NoOutput External.
  assert (Along : forall p st, current_process s pid = Some p -> life p = Running st ->
      read_report_or_reader_call st = true).
  { unfold read_report_or_reader_call. intros p st At Live. now rewrite (Caller _ _ At Live), orb_true_r. }
  destruct (linux_external_at_read_report_or_reader _ _ _ _ _ _ Along Unmapped External)
    as [[_ Libc] | Reader]; [|exact Reader].
  inversion Libc; subst.
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st,
     Reply : ProductionLibc.libc_reply _ _ ?p (with_mem ?st ?m) _ _ |- _ =>
    let Name := fresh "Name" in pose proof (Caller _ _ At Life) as Name;
    assert (Frame : reader_line_report_call (with_mem st m) = reader_line_report_call st) by (now destruct st);
    rewrite <- Frame in Name; revert Name; inversion Reply; subst
  end.
  - match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free; subst; discriminate end.
  - match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
      inversion Report; subst; discriminate
    end.
  - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt; subst end.
    + destruct fmt; try discriminate. destruct args as [|x [|y ys]]; discriminate.
    + discriminate.
Qed.

Theorem linux_external_returns_closed_free points program pid reply s s' p ptr k m :
  current_process s pid = Some p -> life p = Running (ConfigHeap.free_request ptr k m) ->
  mapping (host_of s) = None -> output_handle s = None -> input_stream (libc s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  exists rest m', reply = ExternalOK /\ ConfigHeap.libc_free (allocations (libc s)) m ptr rest m' /\
    s' = ProductionLibc.update_libc s pid p (Returnstate Vundef k m') None (libc_state None (diagnostics (libc s)) rest).
Proof.
  intros At Call Unmapped NoOutput Closed External.
  assert (Caller : forall q st, current_process s pid = Some q -> life q = Running st -> read_report_or_reader_call st = true).
  { intros q st Present Life. assert (st = ConfigHeap.free_request ptr k m) as -> by congruence. reflexivity. }
  destruct (linux_external_at_read_report_or_reader _ _ _ _ _ _ Caller Unmapped External)
    as [[-> Libc] | Reader].
  - inversion Libc as [before who q pending imported after view updated Found Life Imported Reply Exported]; subst.
    assert (q = p) as -> by congruence.
    assert (pending = ConfigHeap.free_request ptr k m) as -> by congruence.
    assert (Visible : visible_mapping s (Some pid) = None).
    { unfold visible_mapping. rewrite Unmapped. now destruct (uses_shared_view s (Some pid)). }
    rewrite Visible in Imported, Exported. injection Imported as <-.
    change (ProductionLibc.libc_reply s pid p (ConfigHeap.free_request ptr k m) after updated) in Reply.
    inversion Reply; subst.
    + match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free; subst end.
      injection Exported as <-. do 2 eexists. split; [reflexivity|]. split; [eassumption|reflexivity].
    + match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
        inversion Report; subst; destruct label; discriminate
      end.
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active. rewrite Closed in Active.
    destruct (diagnostics (libc before)) as [log |] eqn:Log; [|discriminate Active].
    injection Active as <-. inversion Step; subst.
    match goal with Diag : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion Diag; subst end.
    + discriminate Class.
    + cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
      match goal with Present : PTree.get ?actor (processes _) = Some ?q, Live : life ?q = Running ?pending |- _ =>
        change (current_process before actor = Some q) in Present;
        assert (q = p) as -> by congruence;
        assert (pending = ConfigHeap.free_request ptr k m) by congruence; discriminate
      end.
    + cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
      match goal with Present : PTree.get ?actor (processes _) = Some ?q, Live : life ?q = Running ?pending |- _ =>
        change (current_process before actor = Some q) in Present;
        assert (q = p) as -> by congruence;
        assert (Bad : pending = ConfigHeap.free_request ptr k m) by congruence;
        match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ ?kind pending _ _ _ |- _ =>
          inversion Report; subst; destruct kind; discriminate Bad || discriminate
        end
      end.
Qed.

Definition perror_request msg k m :=
  ConfigEndDiagnostics.end_report_request (ConfigEndDiagnostics.FileErrorReport EmptyString) Vundef msg k m.

Local Lemma end_report_returns_perror p stderr text kind msg k m attempt emitted after :
  ConfigEndDiagnostics.libc_end_report p stderr text kind (perror_request msg k m) attempt emitted after ->
  exists m' error, after = Returnstate Vundef k m' /\ ConfigReadReportIO.report_errno p m error m' /\
    exists bytes, ConfigLibc.dry_cstring m msg bytes.
Proof.
  intro Call. inversion Call; subst. destruct kind; try discriminate.
  all: do 2 eexists; split; [reflexivity | split; [eassumption|]].
  all: match goal with Args : ConfigEndDiagnostics.end_report_args _ _ ?actual = [?passed] |- _ =>
    assert (actual = passed) as -> by (cbn [ConfigEndDiagnostics.end_report_args] in Args; now injection Args)
  end.
  all: match goal with Label : ConfigLibc.dry_cstring _ _ ?bytes |- _ => exists bytes; exact Label end.
Qed.

Local Lemma reader_diagnostic_returns_perror ge w log action after pid p msg k m :
  PTree.get pid (processes w) = Some p -> life p = Running (perror_request msg k m) ->
  ProcessDiagnostics.diagnostic_step ge (ProcessDiagnostics.diagnostic_host w log) action after ->
  (match action with
   | ProcessDiagnostics.DiagnosticCore _ _ => None
   | ProcessDiagnostics.DiagnosticLine who _ | ProcessDiagnostics.DiagnosticEnd who _ _ => Some who
   end) = Some pid ->
  exists m' error attempt emitted,
    after = ProcessDiagnostics.diagnostic_host (update_life w pid p (Running (Returnstate Vundef k m')))
      (ProcessDiagnostics.after_end_report log attempt emitted) /\ ConfigReadReportIO.report_errno p m error m' /\
    exists bytes, ConfigLibc.dry_cstring m msg bytes.
Proof.
  intros At Call Step Actor. inversion Step; subst.
  - discriminate Actor.
  - injection Actor as <-.
    match goal with At' : PTree.get _ (processes w) = Some ?q,
        Live : life ?q = Running ?request |- _ =>
      constr_eq request pending;
      assert (q = p) as -> by congruence;
      assert (Source : pending = perror_request msg k m) by congruence;
      discriminate Source
    end.
  - injection Actor as <-.
    match goal with At' : PTree.get _ (processes w) = Some ?q,
        Live : life ?q = Running ?request |- _ =>
      constr_eq request pending;
      assert (q = p) as -> by congruence;
      assert (Source : pending = perror_request msg k m) by congruence
    end.
    match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ pending ?attempt ?emitted _ |- _ =>
      rewrite Source in Report;
      destruct (end_report_returns_perror _ _ _ _ _ _ _ _ _ _ Report) as (m' & error & -> & Errno);
      exists m', error, attempt, emitted; exact (conj eq_refl Errno)
    end.
Qed.

Lemma unchanged_heap_acquires_nothing ids : ProductionInput.newly_allocated ids ids = [].
Proof.
  destruct (ProductionInput.newly_allocated ids ids) as [|a rest] eqn:New; [reflexivity|].
  assert (Member : In a (ProductionInput.newly_allocated ids ids)) by (rewrite New; now left).
  apply filter_In in Member as (Old & Missing).
  assert (Present : existsb (fun old => Pos.eqb (ConfigOwned.id_block a) (ConfigOwned.id_block old)) ids = true).
  { apply existsb_exists. exists a. split; [exact Old | apply Pos.eqb_refl]. }
  rewrite Present in Missing. discriminate.
Qed.

Local Lemma reader_diagnostic_class action pid reply :
  (match action with
   | ProcessDiagnostics.DiagnosticCore _ _ => None
   | ProcessDiagnostics.DiagnosticLine who _ | ProcessDiagnostics.DiagnosticEnd who _ _ => Some (who, ExternalOK)
   end) = Some (pid, reply) ->
  reply = ExternalOK /\
  (match action with
   | ProcessDiagnostics.DiagnosticCore _ _ => None
   | ProcessDiagnostics.DiagnosticLine who _ | ProcessDiagnostics.DiagnosticEnd who _ _ => Some who
   end) = Some pid.
Proof. destruct action; cbn; intro Class; [discriminate| |]; injection Class as <- <-; now split. Qed.

Local Lemma reader_external_perror program pid reply s s' p msg k m :
  current_process s pid = Some p -> life p = Running (perror_request msg k m) ->
  root_mapping_detached s = false ->
  ProductionInput.reader_external program pid reply s s' ->
  exists m' error log attempt emitted, reply = ExternalOK /\
    s' = ProductionLibc.update_libc s pid p (Returnstate Vundef k m') (mapping (host_of s))
      (libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
        (allocations (libc s))) /\
    diagnostics (libc s) = Some log /\ ConfigReadReportIO.report_errno p m error m' /\
    exists bytes, ConfigLibc.dry_cstring m msg bytes.
Proof.
  intros At Call Attached External. revert At Call Attached.
  destruct External as [before session event next who code Active Step Class Visible].
  intros At Call Attached.
  unfold current_process in At.
  unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
  destruct (diagnostics (libc before)) as [log|] eqn:Log;
    destruct (input_stream (libc before)) as [stream|] eqn:Stream; try discriminate Active;
    injection Active as <-; inversion Step; subst; clear Step.
  - match goal with Read : ProcessInput.input_step _ _ _ _ |- _ => inversion Read; subst end.
    + destruct (reader_diagnostic_class action0 _ _ Class) as (-> & Actor).
      lazymatch goal with D : ProcessDiagnostics.diagnostic_step _ _ _ ?next |- _ =>
        destruct (reader_diagnostic_returns_perror _ _ _ _ _ _ _ _ _ _ At Call D Actor)
          as (m' & error & attempt & emitted & -> & Errno)
      end.
      exists m', error, log, attempt, emitted. split; [reflexivity|]. split; [|exact (conj eq_refl Errno)].
      unfold ProductionInput.project_reader, ProductionLibc.update_libc, merge_runtime.
      rewrite Attached. cbn. rewrite Stream.
      pose proof (unchanged_heap_acquires_nothing (allocations (libc before))) as NoNew.
      unfold ProductionInput.newly_allocated in NoNew. rewrite NoNew, app_nil_r.
      destruct stream. reflexivity.
    + destruct status; injection Class as <- <-;
        match goal with Live : life ?q = Running (ConfigGetlineCall.getline_request _ _ _ _ _) |- _ =>
          assert (q = p) as -> by congruence;
          match type of Live with life p = Running ?st =>
            assert (Source : st = perror_request msg k m) by congruence; discriminate Source
          end
        end.
    + injection Class as <- <-. destruct indicator;
        match goal with Live : life ?q = Running (Callstate _ _ _ _) |- _ =>
          assert (q = p) as -> by congruence;
          match type of Live with life p = Running ?st =>
            assert (Source : st = perror_request msg k m) by congruence; discriminate Source
          end
        end.
    + lazymatch goal with MemCall : ProcessInput.input_memory_call ?q ?kind ?pending ?returned |- _ =>
        destruct kind as [| | | |from to|from [allocated|]|]; cbn [ProductionInput.reader_reply] in Class;
        injection Class as <- <-;
        assert (q = p) as -> by congruence;
        assert (Source : pending = perror_request msg k m) by congruence;
        rewrite Source in MemCall; inversion MemCall
      end.
  - lazymatch goal with Close : ProcessInputClose.libc_fclose ?q _ ?pending ?result _ |- _ =>
        destruct result; injection Class as <- <-;
        assert (q = p) as -> by congruence;
        assert (Source : pending = perror_request msg k m) by congruence;
        rewrite Source in Close; inversion Close
      end.
  - destruct (reader_diagnostic_class action _ _ Class) as (-> & Actor).
    lazymatch goal with D : ProcessDiagnostics.diagnostic_step _ _ _ ?next |- _ =>
      destruct (reader_diagnostic_returns_perror _ _ _ _ _ _ _ _ _ _ At Call D Actor)
        as (m' & error & attempt & emitted & -> & Errno)
    end.
    exists m', error, log, attempt, emitted. split; [reflexivity|]. split; [|exact (conj eq_refl Errno)].
    unfold ProductionInput.project_reader, ProductionLibc.update_libc, merge_runtime.
    rewrite Attached. cbn.
    rewrite unchanged_heap_acquires_nothing, app_nil_r. reflexivity.
Qed.

Theorem linux_external_returns_perror points program pid reply s s' p msg k m :
  current_process s pid = Some p -> life p = Running (perror_request msg k m) ->
  mapping (host_of s) = None -> root_mapping_detached s = false ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  exists m' error log attempt emitted, reply = ExternalOK /\
    s' = ProductionLibc.update_libc s pid p (Returnstate Vundef k m') None
      (libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
        (allocations (libc s))) /\
    diagnostics (libc s) = Some log /\ ConfigReadReportIO.report_errno p m error m' /\
    exists bytes, ConfigLibc.dry_cstring m msg bytes.
Proof.
  intros At Call Unmapped Attached External.
  assert (Caller : forall p' st, current_process s pid = Some p' -> life p' = Running st -> perror_call st = true).
  { intros p' st Found Live. assert (st = perror_request msg k m) as -> by congruence. reflexivity. }
  destruct (linux_external_at_perror _ _ _ _ _ _ Caller Unmapped External) as [[-> Libc] | Reader].
  - inversion Libc as [before who q pending imported after view updated Found Life Imported Reply Exported]; subst.
    assert (q = p) as -> by congruence.
    assert (pending = perror_request msg k m) as -> by congruence.
    assert (Visible : visible_mapping s (Some pid) = None).
    { unfold visible_mapping. rewrite Unmapped; now destruct (uses_shared_view s (Some pid)). }
    rewrite Visible in Imported, Exported. injection Imported as <-.
    change (ProductionLibc.libc_reply s pid p (perror_request msg k m) after updated) in Reply.
    inversion Reply; subst.
    + match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free end.
    + match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
        destruct (end_report_returns_perror _ _ _ _ _ _ _ _ _ _ Report) as (m' & error & -> & Errno)
      end.
      injection Exported as <-. exists m', error, log, attempt, emitted.
      split; [reflexivity|]. split; [reflexivity|]. split; [assumption|exact Errno].
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
  - destruct (reader_external_perror _ _ _ _ _ _ _ _ _ At Call Attached Reader)
      as (m' & error & log & attempt & emitted & Code & Updated & Log & Errno).
    exists m', error, log, attempt, emitted. rewrite <- Unmapped. exact (conj Code (conj Updated (conj Log Errno))).
Qed.

Definition errno_request sg args ret cc k m := syscall "__errno_location" sg args ret cc [] k m.

Local Ltac exclude_errno_caller Caller :=
  match goal with At : PTree.get ?actor (processes ?w) = Some ?p, Life : life ?p = Running ?st |- _ =>
    let Pending := fresh "Pending" in pose proof (Caller _ _ At Life) as Pending;
    discriminate Pending
  end.

Local Lemma reader_diagnostic_excludes_errno ge w log w' event pid sg args ret cc k m :
  ProcessDiagnostics.diagnostic_step ge (ProcessDiagnostics.diagnostic_host w log) event w' ->
  ProductionInput.reader_reply (ProcessInputClose.ReaderAfterClose event) = Some (pid, ExternalOK) ->
  (forall p st, PTree.get pid (processes w) = Some p -> life p = Running st ->
    st = errno_request sg args ret cc k m) -> False.
Proof.
  intros Step Class Caller. inversion Step; subst; cbn [ProductionInput.reader_reply] in Class.
  - discriminate Class.
  - injection Class as <-. exclude_errno_caller Caller.
  - injection Class as <-. destruct kind; exclude_errno_caller Caller.
Qed.

Local Lemma reader_external_excludes_errno program pid reply s s' sg args ret cc k m :
  (forall p st, current_process s pid = Some p -> life p = Running st -> st = errno_request sg args ret cc k m) ->
  ProductionInput.reader_external program pid reply s s' -> False.
Proof.
  intros Caller External. revert Caller.
  destruct External as [before session event next who code Active Step Class Visible]. intro Caller.
  unfold current_process in Caller.
  unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
  destruct (diagnostics (libc before)) as [log|]; destruct (input_stream (libc before)) as [stream|];
    try discriminate Active; injection Active as <-; inversion Step; subst; clear Step.
  - match goal with Read : ProcessInput.input_step _ _ _ _ |- _ => inversion Read; subst end.
    + eapply reader_diagnostic_excludes_errno; [eassumption | | exact Caller].
      destruct action0; cbn in Class |- *; congruence.
    + destruct status; injection Class as <- <-; exclude_errno_caller Caller.
    + injection Class as <- <-. destruct indicator; exclude_errno_caller Caller.
    + lazymatch goal with Call : ProcessInput.input_memory_call ?p ?kind ?pending ?returned |- _ =>
        destruct kind as [| | | |from to|from [allocated|]|];
        cbn [ProductionInput.reader_reply] in Class; injection Class as <- <-;
        cbn [ProcessInput.input_memory_call] in Call; inversion Call; subst;
        exclude_errno_caller Caller
      end.
  - match goal with Close : ProcessInputClose.libc_fclose _ _ _ _ _ |- _ => inversion Close; subst end.
    destruct reply; cbn [ProductionInput.reader_reply] in Class; injection Class as <- <-; exclude_errno_caller Caller.
  - eapply reader_diagnostic_excludes_errno; [eassumption | | exact Caller].
    destruct action; cbn in Class |- *; congruence.
Qed.

Local Ltac rewrite_errno_source Caller :=
  match goal with At : current_process _ _ = Some ?p, Live : life ?p = Running ?st |- _ =>
    let Source := fresh "Source" in pose proof (Caller _ _ At Live) as Source;
    first [is_var st; subst st | discriminate Source]
  end.

(* Errno is resolved by the kernel layer, including while a reader session
   is open. The actual closed external union cannot answer this request. *)
Theorem linux_external_excludes_errno points program pid reply s s' sg args ret cc k m :
  (forall p st, current_process s pid = Some p -> life p = Running st -> st = errno_request sg args ret cc k m) ->
  mapping (host_of s) = None ->
  ~ external_call (ProductionDiagnostics.linux_integration points) program pid reply s s'.
Proof.
  intros Caller Unmapped.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. rewrite_errno_source Caller.
    match goal with Call : ProductionDiagnostics.diagnostic_reply _ _ _ _ _ _ _ |- _ => inversion Call end.
  - inversion Unmap; subst; congruence.
  - inversion Kill; subst. rewrite_errno_source Caller.
    match goal with Call : ProductionKill.kill_reply _ _ _ _ _ _ _ _ |- _ => inversion Call end.
  - inversion Signal; subst. rewrite_errno_source Caller.
    match goal with Call : ProductionSignalSetup.signal_setup_reply _ _ _ _ _ _ |- _ => inversion Call end.
  - inversion Libc; subst. rewrite_errno_source Caller.
    match goal with Call : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ => inversion Call; subst end.
    + match goal with Call : ConfigHeap.free_call _ _ _ _ |- _ => inversion Call end.
    + match goal with Call : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion Call end.
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
  - inversion Output; subst. rewrite_errno_source Caller.
    match goal with Call : ProductionOutputFile.output_reply _ _ _ _ _ _ _ _ |- _ => inversion Call end.
  - inversion Input; subst; rewrite_errno_source Caller.
  - eapply reader_external_excludes_errno; eassumption.
  - exact Impossible.
Qed.
