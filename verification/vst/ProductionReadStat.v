From Coq Require Import Lia List PArith ZArith Relation_Operators Strings.Ascii Strings.String.
From compcert Require Import AST Coqlib Ctypes Clight Clightdefs Cop Globalenvs Integers Maps Memdata Memory Values Errors.
From VST.veric Require Import val_lemmas.
From VST.zlist Require Import sublist.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigEndDiagnostics ConfigLibc ConfigLineInput ConfigReadReportIO
  ConfigWords MainInput MainReadParser ProcessDiagnostics ProductionDiagnostics ProductionFileOpen ProductionLibc
  ProductionClosedImages ProductionMainRead ProductionReadOpen ProductionReadRequests ProductionStartup ProductionUnmap ProductionKill ProductionSignalSetup ProgramLink.

Import ListNotations.
Local Open Scope Z_scope.

Definition reader := MainReadParser.linked_reader_caller.
Definition file_type := ProductionReadOpen.file_ptr.
Definition file_expr := Etempvar _input file_type.
Definition failed_open := Ebinop Oeq file_expr (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint.
Definition report_open_error := Scall None (Evar _perror (Tfunction [MainInput.path_type] tvoid cc_default))
  [Etempvar _path MainInput.path_type].
Definition failed_result := Eunop Oneg (Econst_int Int.one tint) tint.
Definition return_failure := Sreturn (Some failed_result).
Definition open_error := Ssequence report_open_error return_failure.
Definition open_check := Sifthenelse failed_open open_error Sskip.
Definition default_result := Sset _result failed_result.
Definition fileno_call := Scall (Some _t'3) (Evar _fileno (Tfunction [file_type] tint cc_default)) [file_expr].
Definition stat_types := [tint; tptr MainInput.t_stat].
Definition stat_call := Scall (Some _t'4) (Evar _fstat (Tfunction stat_types tint cc_default))
  [Etempvar _t'3 tint; Etempvar _info (tptr MainInput.t_stat)].
Definition stat_rest :=
  match ProductionReadOpen.after_open with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ guarded) finish)) => Kseq guarded (Kseq finish Kstop)
  | _ => Kstop
  end.
Definition test_stat := match stat_rest with Kseq body _ => body | _ => Sskip end.
Definition after_stat := match stat_rest with Kseq _ (Kseq body _) => body | _ => Sskip end.
Definition fileno_cont te k := Kcall (Some _t'3) reader (PTree.empty _) te
  (Kseq stat_call (Kseq test_stat (Kseq after_stat k))).
Definition stat_cont te k := Kcall (Some _t'4) reader (PTree.empty _) te
  (Kseq test_stat (Kseq after_stat k)).

Definition fileno_external : Clight.fundef := External
  (EF_external "fileno"%string (mksignature [AST.Xptr] AST.Xint cc_default)) [file_type] tint cc_default.
Definition stat_external : Clight.fundef := External
  (EF_external "fstat"%string (mksignature [AST.Xint; AST.Xptr] AST.Xint cc_default)) stat_types tint cc_default.
Definition perror_external : Clight.fundef := External
  (EF_external "perror"%string (mksignature [AST.Xptr] AST.Xvoid cc_default)) [MainInput.path_type] tvoid cc_default.

Theorem generated_read_stat_sites :
  ProductionReadOpen.after_open = Ssequence open_check
    (Ssequence default_result (Ssequence (Ssequence (Ssequence fileno_call stat_call) test_stat) after_stat)) /\
  match ProgramLink.linked with
  | Some program => PTree.get _fileno (prog_defmap program) = Some (Gfun fileno_external) /\
      PTree.get _fstat (prog_defmap program) = Some (Gfun stat_external) /\
      PTree.get _perror (prog_defmap program) = Some (Gfun perror_external)
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition reader_after_fopen (te : temp_env) (value : val) := PTree.set _input value (PTree.set _t'1 value te).
Definition reader_before_fileno te f := PTree.set _result (Vint Int.mone) (reader_after_fopen te f).

Local Lemma open_check_value (ge : genv) te m v is_null :
  (v = Vnullptr /\ is_null = true) \/
  (exists b, v = Vptr b Ptrofs.zero /\ Mem.valid_pointer m b 0 = true /\ is_null = false) ->
  eval_expr ge (PTree.empty _) (reader_after_fopen te v) m failed_open (Val.of_bool is_null).
Proof.
  intro Pointer. unfold failed_open.
  eapply eval_Ebinop with (v1 := v) (v2 := Vnullptr).
  - apply eval_Etempvar, PTree.gss.
  - eapply eval_Ecast with (v1 := Vint Int.zero); [constructor | reflexivity].
  - destruct Pointer as [[-> ->] | [b [-> [Valid ->]]]]; [reflexivity|].
    change (option_map Val.of_bool
      (if orb (Mem.valid_pointer m b 0) (Mem.valid_pointer m b (-1)) then Some false else None) =
      Some (Vint Int.zero)). now rewrite Valid.
Qed.

Local Ltac push rule := eapply rt1n_trans; [solve [rule] |].

Local Lemma execute_fopen_check (ge : genv) te k m v is_null :
  eval_expr ge (PTree.empty _) (reader_after_fopen te v) m failed_open (Val.of_bool is_null) ->
  ClightStackInit.ordinary_steps ge (Returnstate v (ProductionReadOpen.open_cont te k) m)
    (State reader (if is_null then open_error else Sskip) (Kseq (Ssequence default_result
      (Ssequence (Ssequence (Ssequence fileno_call stat_call) test_stat) after_stat)) k)
      (PTree.empty _) (reader_after_fopen te v) m).
Proof.
  intro Eval. unfold ProductionReadOpen.open_cont.
  push ltac:(apply ClightLocal.step_returnstate).
  push ltac:(apply ClightLocal.step_skip_seq).
  push ltac:(eapply ClightLocal.step_set; apply eval_Etempvar, PTree.gss).
  push ltac:(apply ClightLocal.step_skip_seq).
  lazymatch goal with
  | |- clos_refl_trans_1n _ _ _ ?target =>
      change (ClightStackInit.ordinary_steps ge
        (State reader (Ssequence open_check (Ssequence default_result
          (Ssequence (Ssequence (Ssequence fileno_call stat_call) test_stat) after_stat)))
          k (PTree.empty _) (reader_after_fopen te v) m) target)
  end.
  push ltac:(apply ClightLocal.step_seq).
  unfold open_check. push ltac:(eapply ClightLocal.step_ifthenelse with (b := is_null); [exact Eval | destruct is_null; reflexivity]).
  apply rt1n_refl.
Qed.

Local Lemma code_segments_compose ge a b c :
  ClightStackInit.ordinary_steps ge a b -> ClightStackInit.ordinary_steps ge b c ->
  ClightStackInit.ordinary_steps ge a c.
Proof.
  induction 1 as [|here middle end_state Move Rest IH]; intro Tail.
  - exact Tail.
  - eapply rt1n_trans; [exact Move | exact (IH Tail)].
Qed.

Theorem successful_fopen_requests_fileno program te k m b :
  ProgramLink.linked = Some program -> Mem.valid_pointer m b 0 = true ->
  let stream := Vptr b Ptrofs.zero in
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate stream (ProductionReadOpen.open_cont te k) m)
    (ProductionFileOpen.fileno_input stream (fileno_cont (reader_before_fileno te stream) k) m).
Proof.
  intros Linked Valid stream. destruct generated_read_stat_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as (Fileno & _).
  apply MainReadParser.defmap_callable in Fileno as (fn & Symbol & Found).
  eapply code_segments_compose; [eapply execute_fopen_check with (is_null := false) |].
  { apply open_check_value. right. exists b. exact (conj eq_refl (conj Valid eq_refl)). }
  push ltac:(apply ClightLocal.step_skip_seq).
  push ltac:(apply ClightLocal.step_seq).
  push ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone);
    eapply eval_Eunop with (v1 := Vint Int.one); [constructor|reflexivity]).
  push ltac:(apply ClightLocal.step_skip_seq).
  do 3 push ltac:(apply ClightLocal.step_seq).
  eapply rt1n_trans; [|apply rt1n_refl].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [file_type])
    (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [apply PTree.gempty | exact Symbol].
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := stream).
    + apply eval_Etempvar. unfold reader_before_fileno, reader_after_fopen.
      rewrite PTree.gso by discriminate. apply PTree.gss.
    + reflexivity.
    + constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found | congruence].
  - reflexivity.
Qed.

Definition error_cont te k := Kcall None reader (PTree.empty _) te
  (Kseq return_failure (Kseq (Ssequence default_result
    (Ssequence (Ssequence (Ssequence fileno_call stat_call) test_stat) after_stat)) k)).

Theorem failed_fopen_requests_perror program te k m b ofs :
  ProgramLink.linked = Some program -> PTree.get _path te = Some (Vptr b ofs) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate Vnullptr (ProductionReadOpen.open_cont te k) m)
    (Callstate perror_external [Vptr b ofs] (error_cont (reader_after_fopen te Vnullptr) k) m).
Proof.
  intros Linked Path. destruct generated_read_stat_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as (_ & _ & Perror).
  apply MainReadParser.defmap_callable in Perror as (fn & Symbol & Found).
  eapply code_segments_compose; [eapply execute_fopen_check with (is_null := true) |].
  { apply open_check_value. left. exact (conj eq_refl eq_refl). }
  unfold open_error. push ltac:(apply ClightLocal.step_seq).
  eapply rt1n_trans; [|apply rt1n_refl].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [MainInput.path_type])
    (tyres := tvoid) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [apply PTree.gempty | exact Symbol].
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vptr b ofs).
    + apply eval_Etempvar. unfold reader_after_fopen. rewrite !PTree.gso by discriminate. exact Path.
    + reflexivity.
    + constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found | congruence].
  - reflexivity.
Qed.

Theorem fileno_reply_requests_fstat program te k m fd b ofs :
  ProgramLink.linked = Some program -> PTree.get _info te = Some (Vptr b ofs) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint fd) (fileno_cont te k) m)
    (ProductionFileOpen.fstat_input fd (Vptr b ofs) (stat_cont (PTree.set _t'3 (Vint fd) te) k) m).
Proof.
  intros Linked StatPointer. destruct generated_read_stat_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as (_ & Stat & _).
  apply MainReadParser.defmap_callable in Stat as (fn & Symbol & Found).
  unfold fileno_cont.
  push ltac:(apply ClightLocal.step_returnstate).
  push ltac:(apply ClightLocal.step_skip_seq).
  eapply rt1n_trans; [|apply rt1n_refl].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := stat_types)
    (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [apply PTree.gempty | exact Symbol].
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vint fd).
    + apply eval_Etempvar, PTree.gss.
    + reflexivity.
    + eapply eval_Econs with (v1 := Vptr b ofs).
      * apply eval_Etempvar.
        change (PTree.get _info (PTree.set _t'3 (Vint fd) te) = Some (Vptr b ofs)).
        rewrite PTree.gso by discriminate. exact StatPointer.
      * reflexivity.
      * constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found | congruence].
  - reflexivity.
Qed.

Theorem fstat_reply_resumes_parser_guard program te k m result :
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint result) (stat_cont te k) m)
    (State reader (fst (MainReadParser.after_stat reader)) (MainReadParser.after_parser k)
      MainReadParser.caller_env (PTree.set _t'4 (Vint result) te) m).
Proof.
  unfold stat_cont. push ltac:(apply ClightLocal.step_returnstate).
  push ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
Qed.

Theorem failed_fopen_perror_returns program te k m :
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate Vundef (error_cont te k) m)
    (Returnstate (Vint Int.mone) (call_cont k) m).
Proof.
  unfold error_cont. push ltac:(apply ClightLocal.step_returnstate).
  push ltac:(apply ClightLocal.step_skip_seq).
  unfold return_failure. eapply rt1n_trans; [|apply rt1n_refl].
  eapply ClightLocal.step_return_1 with (v := Vint Int.mone)
    (k := Kseq (Ssequence default_result
           (Ssequence (Ssequence (Ssequence fileno_call stat_call) test_stat) after_stat)) k).
  - eapply eval_Eunop with (v1 := Vint Int.one); constructor || reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem fair_fopen_reply_follows_generated_branch points program call run ep path mode k original te n reply :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (ProductionFileOpen.fopen_input path mode (ProductionReadOpen.open_cont te k) original)
    (at_state run n) ->
  acquired_resources (at_state run n) = [] ->
  action_at run n = Some (ExternalEvent (root_pid call) reply) ->
  ProductionFileOpen.input_management program (root_pid call) reply (at_state run n) (at_state run (S n)) ->
  PTree.get _path te = Some path -> (exists b ofs, path = Vptr b ofs) ->
  exists j m,
    (n < j)%nat /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    output_handle (at_state run j) = output_handle (at_state run n) /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) original m /\
    diagnostics (libc (at_state run j)) = diagnostics (libc (at_state run n)) /\
    ((reply = ExternalOK /\ ProductionReadOpen.input_open_observed call run /\ exists b fd,
        let f := Vptr b Ptrofs.zero in
        single_root call ep (ProductionFileOpen.fileno_input f (fileno_cont (reader_before_fileno te f) k) m)
          (at_state run j) /\
        input_stream (libc (at_state run j)) = Some (open_input (root_pid call) f fd (input_attributes call)
            (ConfigLineInput.input_stream (disk_input (at_state run n)) false false))) \/
     (reply = ExternalFailed /\ single_root call ep
       (Callstate perror_external [path] (error_cont (reader_after_fopen te Vnullptr) k) m) (at_state run j) /\
       input_stream (libc (at_state run j)) = None /\ acquired_resources (at_state run j) = [])).
Proof.
  intros Linked Exec Fairly Root NoAcquisitions Action Reply PathTemp PathPointer.
  destruct (ProductionReadOpen.single_root_fopen_reply _ _ _ _ _ _ _ _ _ _ Root NoAcquisitions Reply)
    as (value & m & Returned & In & Out & Perm & Cases).
  assert (Handle : output_handle (at_state run (S n)) = output_handle (at_state run n))
    by (inversion Reply; reflexivity).
  assert (Heap : allocations (libc (at_state run (S n))) = allocations (libc (at_state run n)))
    by (inversion Reply; reflexivity).
  assert (Diagnostics : diagnostics (libc (at_state run (S n))) = diagnostics (libc (at_state run n)))
    by (inversion Reply; reflexivity).
  assert (Follow : forall goal,
    ClightStackInit.ordinary_steps (globalenv program) (Returnstate value (ProductionReadOpen.open_cont te k) m) goal ->
    exists j, (n < j)%nat /\ single_root call ep goal (at_state run j) /\
      disk_input (at_state run j) = disk_input (at_state run n) /\
      disk_output (at_state run j) = disk_output (at_state run n) /\
      output_handle (at_state run j) = output_handle (at_state run n) /\ libc (at_state run j) = libc (at_state run (S n)) /\
      acquired_resources (at_state run j) = acquired_resources (at_state run (S n))).
  { intros target Path. destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ Returned)
    as (j & Later & At & Frame). destruct Frame as (In' & Out' & Lib' & Acq' & Handle' & _).
    exists j. split; [lia|]. split; [exact At|]. repeat split; congruence. }
  destruct Cases as [(-> & b & fd & -> & Valid & Stream & Files) | (-> & -> & Closed & NoFiles)].
  - pose proof (successful_fopen_requests_fileno _ te k m b Linked Valid) as Steps.
    destruct (Follow _ Steps) as (j & Later & At & In' & Out' & Handle' & Lib' & _).
    exists j, m. split; [exact Later|]. split; [exact In'|]. split; [exact Out'|].
    split; [exact Handle'|]. split; [rewrite Lib'; exact Heap|]. split; [exact Perm|].
    split; [rewrite Lib'; exact Diagnostics|].
    left. split; [reflexivity|]. split.
    + exists n, ep, path, mode, (ProductionReadOpen.open_cont te k), original.
      split; [exact Action | split; [exact Root | now rewrite NoAcquisitions]].
    + exists b, fd. split; [exact At | now rewrite Lib'].
  - destruct PathPointer as (b & ofs & ->).
    pose proof (failed_fopen_requests_perror _ te k m b ofs Linked PathTemp) as Steps.
    destruct (Follow _ Steps) as (j & Later & At & In' & Out' & Handle' & Lib' & Acq').
    exists j, m. split; [exact Later|]. split; [exact In'|]. split; [exact Out'|].
    split; [exact Handle'|]. split; [rewrite Lib'; exact Heap|]. split; [exact Perm|].
    split; [rewrite Lib'; exact Diagnostics|].
    right. split; [reflexivity|]. split; [exact At|].
    rewrite Lib', Acq'. exact (conj Closed NoFiles).
Qed.

Local Lemma fileno_kernel_unsupported (ge : genv) f k m :
  kernel_unsupported ge (ProductionFileOpen.fileno_input f k m).
Proof.
  unfold kernel_unsupported, ProductionFileOpen.fileno_input, syscall. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Local Lemma single_root_current_exact call ep st s p :
  single_root call ep st s -> current_process s (root_pid call) = Some p -> p = process None ep (Running st).
Proof.
  intros Root Found. unfold current_process in Found.
  rewrite (root_processes _ _ _ _ Root), PTree.gss in Found. now injection Found.
Qed.

Local Lemma single_root_current_present {ledger : list Observation.Resource -> Prop} {writer} call ep st s :
  single_root_with_writer ledger writer call ep st s -> current_process s (root_pid call) = Some (process None ep (Running st)).
Proof. intro Root. unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. Qed.

Local Lemma at_read_management points program call ep st before reply after :
  single_root call ep st before -> output_handle before = None -> ProductionReadRequests.read_management_call st = true ->
  external_call (ProductionDiagnostics.linux_integration points) program (root_pid call) reply before after ->
  ProductionFileOpen.input_management program (root_pid call) reply before after.
Proof.
  intros Root NoOutput Managed External.
  eapply ProductionReadRequests.linux_external_at_input_management;
    [|exact (root_no_mapping _ _ _ _ Root)|exact NoOutput|exact External].
  intros p source Found Live. rewrite (single_root_current_exact _ _ _ _ _ Root Found) in Live.
  cbn [life] in Live. injection Live as <-. exact Managed.
Qed.

Local Lemma scheduled_fileno_reply_enabled points program call ep stream k m s :
  single_root call ep (ProductionFileOpen.fileno_input (stream_pointer stream) k m) s ->
  input_stream (libc s) = Some stream -> stream_owner stream = root_pid call ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Root Stream Owner.
  set (pid := root_pid call).
  set (p := process None ep (Running (ProductionFileOpen.fileno_input (stream_pointer stream) k m))).
  exists (ExternalEvent pid ExternalOK),
    (ProductionFileOpen.file_return s pid p (Vint (stream_descriptor stream)) k m (libc s) []).
  split; [reflexivity|]. apply ProductionReadOpen.linux_input_management_projects.
  - rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - exact (root_no_mapping _ _ _ _ Root).
  - apply ProductionFileOpen.FilenoInput with (f := stream).
    + exact (single_root_current_present _ _ _ _ Root).
    + reflexivity.
    + exact Stream.
    + exact Owner.
Qed.

Theorem fair_fileno_reply_requests_fstat points program call run ep stream te k m b ofs n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (ProductionFileOpen.fileno_input (stream_pointer stream) (fileno_cont te k) m)
    (at_state run n) ->
  input_stream (libc (at_state run n)) = Some stream -> stream_owner stream = root_pid call ->
  output_handle (at_state run n) = None -> PTree.get _info te = Some (Vptr b ofs) ->
  exists j, (n < j)%nat /\
    single_root call ep
      (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b ofs)
        (stat_cont (PTree.set _t'3 (Vint (stream_descriptor stream)) te) k) m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Root Stream Owner NoOutput Info.
  set (P := fun s => input_stream (libc s) = Some stream /\ output_handle s = None).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { unfold P. intros s s' [Active NoHandle] (_ & _ & Libc & _ & Handle & _).
    split; [rewrite Libc; exact Active | exact (eq_trans Handle NoHandle)]. }
  assert (Enabled : forall s,
    single_root call ep (ProductionFileOpen.fileno_input (stream_pointer stream) (fileno_cont te k) m) s ->
    P s -> pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here [Active _]. eapply scheduled_fileno_reply_enabled; eassumption. }
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Fairly
    (fileno_kernel_unsupported _ _ _ _) Preserve Enabled Root (conj Stream NoOutput))
    as (reply_at & reply & After & AtCall & [Active NoHandle] & Frame & Action & External).
  pose proof (at_read_management _ _ _ _ _ _ _ _ AtCall NoHandle eq_refl External) as Management.
  set (request := ProductionFileOpen.fileno_input (stream_pointer stream) (fileno_cont te k) m) in AtCall, Management.
  assert (Returned : single_root call ep (Returnstate (Vint (stream_descriptor stream)) (fileno_cont te k) m)
    (at_state run (S reply_at)) /\ single_root_resources (at_state run reply_at) (at_state run (S reply_at))).
  { inversion Management; subst;
      match goal with At : current_process (at_state run reply_at) (root_pid call) = Some ?p,
         Life : life ?p = Running _ |- _ =>
        rewrite (single_root_current_exact _ _ _ _ _ AtCall At) in Life |- *;
        cbn [life] in Life;
        unfold request, ProductionFileOpen.fileno_input, ProductionFileOpen.fopen_input,
          ProductionFileOpen.fstat_input, syscall in Life;
        try discriminate Life; injection Life; intros; subst
      end.
    assert (f = stream) as -> by congruence.
    split.
    - apply ProductionReadOpen.input_file_return_no_acquisition. exact AtCall.
    - unfold single_root_resources. cbn [ProductionFileOpen.file_return acquired_resources].
      rewrite app_nil_r. repeat split. }
  destruct Returned as [Returned Frame']. pose proof (fileno_reply_requests_fstat _ te k m (stream_descriptor stream) b ofs Linked Info) as Segment.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Segment _ Returned)
    as (finish & Later & AtStat & Frame''). exists finish. split; [lia|]. split; [exact AtStat|].
  destruct Frame as (In & Out & Libc & Acq & Handle & Sig & Sem & Adj).
  destruct Frame' as (In' & Out' & Libc' & Acq' & Handle' & Sig' & Sem' & Adj').
  destruct Frame'' as (In'' & Out'' & Libc'' & Acq'' & Handle'' & Sig'' & Sem'' & Adj'').
  repeat split; congruence.
Qed.

Theorem private_input_stat_size program :
  ProgramLink.linked = Some program -> @Ctypes.sizeof (globalenv program) MainInput.t_stat = 128.
Proof.
  assert (Computed : option_map (fun p => @Ctypes.sizeof (globalenv p) MainInput.t_stat)
    ProgramLink.linked = Some 128) by (vm_compute; reflexivity).
  intro Linked. rewrite Linked in Computed. now injection Computed.
Qed.

Theorem private_input_stat_store_exists program attr m b :
  ProgramLink.linked = Some program -> Mem.range_perm m b 0 128 Cur Freeable ->
  exists after, ProductionFileOpen.store_stat program attr m (Vptr b Ptrofs.zero) after.
Proof.
  intros Linked Slot. pose proof (ProductionFileOpen.linked_stat_layout _ Linked) as Layout.
  set (padding := repeat Byte.zero 128).
  assert (CanWrite : Mem.range_perm m b 0 (0 + Z.of_nat (List.length (map Byte padding))) Cur Writable).
  { unfold padding. rewrite length_map, repeat_length.
    intros ofs Range. apply Mem.perm_implies with (p1 := Freeable); [now apply Slot|constructor]. }
  destruct (Mem.range_perm_storebytes _ _ _ _ CanWrite) as (cleared & Clear).
  assert (Access : forall chunk offset, 0 <= offset -> offset + size_chunk chunk <= 128 ->
      (align_chunk chunk | offset) -> Mem.valid_access cleared chunk b offset Writable).
  { intros chunk ofs Start End Align. eapply Mem.storebytes_valid_access_1; [exact Clear|]. split; [|exact Align].
    intros z Valid. apply Mem.perm_implies with (p1 := Freeable); [apply Slot; lia|constructor]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vlong (device_number attr)) (Access Mint64 0
    ltac:(lia) ltac:(cbn; lia) ltac:(exists 0; reflexivity))) as (device & Device).
  assert (InodeAt : Mem.valid_access device Mint64 b 8 Writable).
  { eapply Mem.store_valid_access_1; [exact Device|]. apply Access; [lia | cbn; lia | exists 1; reflexivity]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vlong (inode_number attr)) InodeAt) as (inode & Inode).
  assert (ModeAt : Mem.valid_access inode Mint32 b 16 Writable).
  { eapply Mem.store_valid_access_1; [exact Inode|]. eapply Mem.store_valid_access_1; [exact Device|].
    apply Access; [lia | cbn; lia | exists 4; reflexivity]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (mode_bits attr)) ModeAt) as (after & Mode).
  exists after. eapply ProductionFileOpen.StoreStat with (bytes := padding); [exact Layout| |exact Clear|exact Device|exact Inode|exact Mode].
  unfold padding. now rewrite repeat_length.
Qed.

Local Lemma fstat_kernel_unsupported (ge : genv) fd dst k m :
  kernel_unsupported ge (ProductionFileOpen.fstat_input fd dst k m).
Proof.
  unfold kernel_unsupported, ProductionFileOpen.fstat_input, syscall. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Local Lemma scheduled_fstat_reply_enabled points program call ep stream k m b s :
  ProgramLink.linked = Some program ->
  single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m) s ->
  input_stream (libc s) = Some stream -> stream_owner stream = root_pid call ->
  Mem.range_perm m b 0 128 Cur Freeable ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Linked Root Stream Owner Slot.
  destruct (private_input_stat_store_exists _ (stream_attributes stream) m b Linked Slot) as (info & Store).
  set (pid := root_pid call).
  set (p := process None ep (Running (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m))).
  exists (ExternalEvent pid ExternalOK), (ProductionFileOpen.file_return s pid p (int_arg 0) k info (libc s) []).
  split; [reflexivity|]. apply ProductionReadOpen.linux_input_management_projects.
  - rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - exact (root_no_mapping _ _ _ _ Root).
  - apply ProductionFileOpen.FstatInputSuccess with (f := stream) (dst := Vptr b Ptrofs.zero) (m := m) (info := info) (err := None).
    + exact (single_root_current_present _ _ _ _ Root).
    + reflexivity.
    + exact Stream.
    + exact Owner.
    + exact Store.
    + split; [exact I|reflexivity].
Qed.

Theorem fair_single_root_fstat_reply points program call run ep stream k m b n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m)
    (at_state run n) ->
  input_stream (libc (at_state run n)) = Some stream -> stream_owner stream = root_pid call ->
  output_handle (at_state run n) = None -> Mem.range_perm m b 0 128 Cur Freeable ->
  exists j reply,
    (n <= j)%nat /\ single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m)
      (at_state run j) /\ single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    ProductionFileOpen.input_management program (root_pid call) reply (at_state run j) (at_state run (S j)).
Proof.
  intros Linked Exec Fairly Root Stream Owner NoOutput Slot.
  set (P := fun s => input_stream (libc s) = Some stream /\ output_handle s = None).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { unfold P. intros s s' [Active NoHandle] (_ & _ & Libc & _ & Handle & _).
    split; [rewrite Libc; exact Active | exact (eq_trans Handle NoHandle)]. }
  assert (Enabled : forall s,
    single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m) s ->
    P s -> pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here [Active _]. eapply scheduled_fstat_reply_enabled; eassumption. }
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Fairly
    (fstat_kernel_unsupported _ _ _ _ _) Preserve Enabled Root (conj Stream NoOutput))
    as (j & reply & Later & AtCall & [Active NoHandle] & Frame & Action & External).
  exists j, reply. split; [exact Later|]. split; [exact AtCall|]. split; [exact Frame|]. split; [exact Action|].
  exact (at_read_management _ _ _ _ _ _ _ _ AtCall NoHandle eq_refl External).
Qed.

Local Lemma stat_load_survives_errno p m m' err chunk b offset v :
  (forall target ofs, errno_cell p = Vptr target ofs -> target <> b) ->
  ProductionFileOpen.errno_reply p m err m' -> Mem.load chunk m b offset = Some v ->
  Mem.load chunk m' b offset = Some v.
Proof.
  intros Apart [_ Reply] Loaded. destruct err as [value|]; cbn [ConfigReadReportIO.report_errno] in Reply.
  - unfold set_errno in Reply. destruct (errno_cell p) eqn:Ptr; cbn [Mem.storev] in Reply; try discriminate.
    erewrite Mem.load_store_other; [exact Loaded | exact Reply |].
    left. intro Same. apply (Apart _ _ eq_refl). now symmetry.
  - now subst m'.
Qed.

Theorem single_root_fstat_reply program call ep stream k m b s reply s' :
  ProgramLink.linked = Some program ->
  single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m) s ->
  input_stream (libc s) = Some stream ->
  ProductionFileOpen.input_management program (root_pid call) reply s s' ->
  (forall target ofs, ep = Vptr target ofs -> target <> b) ->
  exists code m', single_root call ep (Returnstate (Vint code) k m') s' /\ single_root_resources s s' /\
    ProductionFileOpen.input_memory_frame ep (eq b) m m' /\
    ((reply = ExternalOK /\ code = Int.zero /\
      Mem.load Mint64 m' b 0 = Some (Vlong (device_number (stream_attributes stream))) /\
      Mem.load Mint64 m' b 8 = Some (Vlong (inode_number (stream_attributes stream))) /\
      Mem.load Mint32 m' b 16 = Some (Vint (mode_bits (stream_attributes stream)))) \/
     (reply = ExternalFailed /\ code = Int.mone)).
Proof.
  intros Linked Root Active Step Apart.
  set (request := ProductionFileOpen.fstat_input (stream_descriptor stream) (Vptr b Ptrofs.zero) k m) in *.
  inversion Step; subst;
    match goal with At : current_process s (root_pid call) = Some ?p, Life : life ?p = Running _ |- _ =>
      rewrite (single_root_current_exact _ _ _ _ _ Root At) in Life |- *; cbn [life] in Life;
      unfold request, ProductionFileOpen.fopen_input, ProductionFileOpen.fileno_input,
        ProductionFileOpen.fstat_input, syscall in Life;
      try discriminate Life; injection Life; intros; subst
    end.
  - assert (f = stream) as -> by congruence.
    eexists Int.zero, m'. split; [apply ProductionReadOpen.input_file_return_no_acquisition; exact Root |].
    split.
    + unfold single_root_resources. cbn [ProductionFileOpen.file_return acquired_resources].
      rewrite app_nil_r. repeat split.
    + match goal with |- ?Frame /\ _ => assert (Kept : Frame) end.
      { eapply ProductionFileOpen.input_memory_frame_trans.
        - eapply ProductionFileOpen.store_stat_frames_memory; eassumption.
        - match goal with At : current_process s (root_pid call) = Some ?p,
            Reply : ProductionFileOpen.errno_reply ?p info ?err m' |- _ =>
            pose proof (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (eq b) (proj2 Reply)) as Frame;
            rewrite (single_root_current_exact _ _ _ _ _ Root At) in Frame; exact Frame
          end. }
      split; [exact Kept|]. left. do 2 (split; [reflexivity|]).
      match goal with Store : ProductionFileOpen.store_stat _ _ _ _ _ |- _ =>
        destruct (ProductionFileOpen.store_stat_reads_identity _ _ _ _ _ Linked Store)
          as (dst & ofs & Ptr & Device & Inode & Mode); injection Ptr as <- <-
      end.
      cbn [Ptrofs.unsigned] in Device, Inode, Mode.
      assert (Frames : forall chunk offset value, Mem.load chunk info b offset = Some value ->
          Mem.load chunk m' b offset = Some value).
      { intros chunk offset value Load.
        match goal with At : current_process s (root_pid call) = Some ?p,
            Reply : ProductionFileOpen.errno_reply ?p info ?err m' |- _ =>
          eapply (stat_load_survives_errno p info m' err); [|exact Reply|exact Load];
          rewrite (single_root_current_exact _ _ _ _ _ Root At); exact Apart
        end. }
      repeat split; apply Frames; first [exact Device | exact Inode | exact Mode].
  - eexists Int.mone, m'. split; [apply ProductionReadOpen.input_file_return_no_acquisition; exact Root |].
    split.
    + unfold single_root_resources. cbn [ProductionFileOpen.file_return acquired_resources].
      rewrite app_nil_r. repeat split.
    + split; [|exact (or_intror (conj eq_refl eq_refl))].
      match goal with At : current_process s (root_pid call) = Some ?p, Store : set_errno ?p ?before ?err = Some m' |- _ =>
        pose proof (ProductionFileOpen.errno_reply_frames_memory p before m' (Some err) (eq b) Store) as Frame;
        rewrite (single_root_current_exact _ _ _ _ _ Root At) in Frame; exact Frame
      end.
Qed.

Definition stat_error_label := MainReadParser.read_global ___stringlit_2.
Definition stat_error_cont te k := Kcall None reader MainReadParser.caller_env te (MainReadParser.after_parser k).
Definition stat_error_request label te k m := Callstate perror_external [label] (stat_error_cont te k) m.

Theorem failed_fstat_requests_perror program te k m :
  ProgramLink.linked = Some program ->
  exists label, Genv.find_symbol (globalenv program) stat_error_label = Some label /\
    ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate (Vint Int.mone) (stat_cont te k) m)
      (stat_error_request (Vptr label Ptrofs.zero) (PTree.set _t'4 (Vint Int.mone) te) k m).
Proof.
  intro Linked.
  assert (Literal : match ProgramLink.linked with Some p =>
    PTree.get stat_error_label (prog_defmap p) = Some (Gvar v___stringlit_2) | None => False end)
    by (vm_compute; reflexivity).
  rewrite Linked in Literal. apply Genv.find_def_symbol in Literal as (label & Symbol & _).
  destruct generated_read_stat_sites as [_ Sites]. rewrite Linked in Sites.
  destruct Sites as (_ & _ & Perror).
  apply MainReadParser.defmap_callable in Perror as (fn & Perror & Found).
  exists label. split; [exact Symbol|].
  eapply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
  - apply fstat_reply_resumes_parser_guard.
  - push ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
      [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
        [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor|reflexivity] | reflexivity] | reflexivity]).
    eapply rt1n_trans; [|apply rt1n_refl]. unfold stat_error_request, stat_error_cont.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [MainInput.path_type])
      (tyres := tvoid) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * now apply eval_Evar_global; [apply PTree.gempty|].
      * now apply deref_loc_reference.
    + eapply eval_Econs with (v1 := Vptr label Ptrofs.zero).
      * eapply eval_Elvalue with (loc := label) (ofs := Ptrofs.zero) (bf := Full).
        -- now apply eval_Evar_global; [apply PTree.gempty|].
        -- now apply deref_loc_reference.
      * reflexivity.
      * constructor.
    + cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found | congruence].
    + reflexivity.
Qed.

Theorem fair_fstat_follows_generated_branch points program call run ep stream te k m info cfg n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (ProductionFileOpen.fstat_input (stream_descriptor stream)
    (Vptr info Ptrofs.zero) (stat_cont te k) m) (at_state run n) ->
  input_stream (libc (at_state run n)) = Some stream -> stream_owner stream = root_pid call ->
  output_handle (at_state run n) = None -> Mem.range_perm m info 0 128 Cur Freeable ->
  (forall target ofs, ep = Vptr target ofs -> target <> info) ->
  (exists b ofs, stream_pointer stream = Vptr b ofs) ->
  PTree.get _input te = Some (stream_pointer stream) -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  exists j m', (n < j)%nat /\ single_root_resources (at_state run n) (at_state run j) /\
    ProductionFileOpen.input_memory_frame ep (eq info) m m' /\
    ((single_root call ep (MainReadParser.parser_callstate (stream_pointer stream) (Vptr cfg Ptrofs.zero)
        (PTree.set _t'4 (Vint Int.zero) te) k m') (at_state run j) /\
      Mem.load Mint64 m' info 0 = Some (Vlong (device_number (stream_attributes stream))) /\
      Mem.load Mint64 m' info 8 = Some (Vlong (inode_number (stream_attributes stream))) /\
      Mem.load Mint32 m' info 16 = Some (Vint (mode_bits (stream_attributes stream)))) \/
     (exists failed_at label, (failed_at < j)%nat /\
       action_at run failed_at = Some (ExternalEvent (root_pid call) ExternalFailed) /\
       Genv.find_symbol (globalenv program) stat_error_label = Some label /\
       single_root call ep (stat_error_request (Vptr label Ptrofs.zero) (PTree.set _t'4 (Vint Int.mone) te) k m')
         (at_state run j))).
Proof.
  intros Linked Exec Fairly Root Active Owner NoHandle Writable Apart Pointer Stream Config.
  destruct (fair_single_root_fstat_reply _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly Root Active Owner NoHandle Writable)
    as (reply_at & reply & Later & AtCall & Frame1 & Action & Actual).
  assert (StillActive : input_stream (libc (at_state run reply_at)) = Some stream).
  { destruct Frame1 as (_ & _ & Same & _). now rewrite Same. }
  destruct (single_root_fstat_reply _ _ _ _ _ _ _ _ _ _ Linked AtCall StillActive Actual Apart)
    as (code & m' & Returned & Frame2 & Kept & Cases).
  assert (Follow : forall goal,
    ClightStackInit.ordinary_steps (globalenv program) (Returnstate (Vint code) (stat_cont te k) m') goal ->
    exists j, (reply_at < j)%nat /\ single_root call ep goal (at_state run j) /\ single_root_resources (at_state run n) (at_state run j)).
  { intros target Steps. destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Steps _ Returned)
      as (j & End & Here & Frame3).
    exists j. split; [lia|]. split; [exact Here|].
    unfold single_root_resources in *. decompose [and] Frame1. decompose [and] Frame2. decompose [and] Frame3.
    repeat split; congruence. }
  destruct Cases as [(_ & -> & Device & Inode & Mode) | (-> & ->)].
  - assert (Steps : ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate (Vint Int.zero) (stat_cont te k) m')
      (MainReadParser.parser_callstate (stream_pointer stream) (Vptr cfg Ptrofs.zero)
        (PTree.set _t'4 (Vint Int.zero) te) k m')).
    { eapply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
      - apply fstat_reply_resumes_parser_guard.
      - pose proof MainReadParser.linked_read_parser_sites as Sites. rewrite Linked in Sites.
        destruct Sites as (_ & Parser & _).
        apply MainReadParser.read_input_enters_parser.
        + now apply MainReadParser.defmap_callable.
        + destruct Pointer as (b & ofs & ->). exact I.
        + exact I.
        + now rewrite PTree.gso by discriminate.
        + now rewrite PTree.gso by discriminate.
        + apply PTree.gss. }
    destruct (Follow _ Steps) as (j & End & Here & Frame).
    exists j, m'. split; [lia|]. split; [exact Frame|]. split; [exact Kept|].
    left. exact (conj Here (conj Device (conj Inode Mode))).
  - destruct (failed_fstat_requests_perror _ te k m' Linked) as (label & Symbol & Steps).
    destruct (Follow _ Steps) as (j & End & Here & Frame).
    exists j, m'. split; [lia|]. split; [exact Frame|]. split; [exact Kept|].
    right. exists reply_at, label. exact (conj End (conj Action (conj Symbol Here))).
Qed.

Theorem representable_path_supplies_perror_label m path text :
  c_string_at m path text -> Z.of_nat (S (List.length text)) < Ptrofs.modulus ->
  ConfigLibc.dry_cstring m path (ConfigWords.bytes (String.string_of_list_ascii text)).
Proof.
  intros (NoNul & b & ofs & -> & Loaded) Size.
  unfold ConfigWords.bytes. rewrite String.list_ascii_of_string_of_list_ascii.
  change (ConfigLibc.dry_cstring m (Vptr b ofs) (map byte_of_ascii text)).
  unfold ConfigLibc.dry_cstring, ConfigLibc.cstring_size.
  rewrite Zlength_correct, length_map. rewrite Nat2Z.inj_succ in Size, Loaded.
  split.
  - intro Found. apply in_map_iff in Found as (ch & ByteZero & Member).
    apply NoNul. replace (ascii_of_nat 0) with ch; [exact Member |].
    unfold byte_of_ascii in ByteZero.
    apply (f_equal Byte.unsigned) in ByteZero.
    rewrite Byte.unsigned_repr, Byte.unsigned_zero in ByteZero.
    + change (Z.of_nat (nat_of_ascii ch) = Z.of_nat 0) in ByteZero.
      apply Nat2Z.inj in ByteZero. now rewrite <- ByteZero, ascii_nat_embedding.
    + pose proof (nat_ascii_bounded ch). change (0 <= Z.of_nat (nat_of_ascii ch) <= 255). lia.
  - split; [exact Size |].
    unfold ConfigLibc.terminated_bytes. now rewrite map_app, map_map.
Qed.

(* Boundary of the configuration-reader contract, reached from production
   startup with the actual stream and the original main continuation. *)
Theorem fair_execution_reaches_read_boundary points program call run :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  exists j ep m le te cfg info,
    let k := ProductionMainRead.main_read_cont le te in
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    disk_input (at_state run j) = input_image call /\ disk_output (at_state run j) = output_image call /\
    output_handle (at_state run j) = None /\ allocations (libc (at_state run j)) = [] /\
    (exists origin before globals cell log error_text,
      Genv.init_mem (loader_program program) = Some globals /\
      Genv.find_symbol (globalenv program) _stderr = Some cell /\
      Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m /\
      diagnostics (libc (at_state run j)) = Some (ProcessDiagnostics.diagnostic_stream (root_pid call) log [] [] [] error_text) /\
      isptr log /\ Mem.load Mptr m cell 0 = Some log /\
      ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.stack_initial_loads le m /\
      ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before m /\
      (exists eb ofs, ep = Vptr eb ofs /\ Mem.valid_block before eb /\ ~ Mem.valid_block globals eb /\
        Mem.valid_access m Mint32 eb (Ptrofs.unsigned ofs) Writable) /\
      ProductionFileOpen.errno_initialized m ep /\
      (forall b, Mem.valid_block globals b -> Mem.valid_block before b) /\
      ProductionFileOpen.input_memory_frame ep (eq info) origin m /\
      (forall d, ProductionClosedImages.closed_block d m cfg) /\
      ProductionMainRead.main_cleanup_initialized le te m /\
      ProductionMainRead.loader_output_argument call te before globals ep m log) /\
    ((input_stream (libc (at_state run j)) = None /\ acquired_resources (at_state run j) = [] /\ exists failed_at path reader_te,
        (failed_at < j)%nat /\ action_at run failed_at = Some (ExternalEvent (root_pid call) ExternalFailed) /\
        ConfigLibc.dry_cstring m path (ConfigWords.bytes (String.string_of_list_ascii (input_path call))) /\
        single_root call ep (Callstate perror_external [path] (error_cont reader_te k) m) (at_state run j)) \/
     (ProductionReadOpen.input_open_observed call run /\ exists b fd reader_te,
       let f := Vptr b Ptrofs.zero in
       input_stream (libc (at_state run j)) = Some (open_input (root_pid call) f fd (input_attributes call)
            (ConfigLineInput.input_stream (input_image call) false false)) /\
       PTree.get _input reader_te = Some f /\ PTree.get _config reader_te = Some (Vptr cfg Ptrofs.zero) /\
       PTree.get _result reader_te = Some (Vint Int.mone) /\
       ((single_root call ep (MainReadParser.parser_callstate f (Vptr cfg Ptrofs.zero) reader_te k m) (at_state run j) /\
         Mem.load Mint64 m info 0 = Some (Vlong (device_number (input_attributes call))) /\
         Mem.load Mint64 m info 8 = Some (Vlong (inode_number (input_attributes call))) /\
         Mem.load Mint32 m info 16 = Some (Vint (mode_bits (input_attributes call)))) \/
        (exists failed_at label, (failed_at < j)%nat /\
         action_at run failed_at = Some (ExternalEvent (root_pid call) ExternalFailed) /\
         Genv.find_symbol (globalenv program) stat_error_label = Some label /\
         single_root call ep (stat_error_request (Vptr label Ptrofs.zero) reader_te k m) (at_state run j))))).
Proof.
  intros Exec Fairly.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & mem & block & fn & argv & errno & cell & Link & _)]; exact Link. }
  destruct (ProductionReadOpen.fair_execution_requests_fopen _ _ _ _ Linked Exec Fairly) as
    (start & ep & original & le & te & reader_te & argv & path & mode & cfg & info & before & Root & Text & Mode &
     Args & Path & Config & Info & ConfigCell & InfoCell & Own & Image & Apart & PathApart & In & Out & Acquired & NoHandle &
     NoSem & Unconfigured & stream & error_text & globals & cell & Libc & LogPointer & LogLoad & Err & GlobalBefore & Loaded &
     Stderr & Globals & Old & Distinct & Initialized & Cleanup & OutputArgument).
  assert (Closed : input_stream (libc (at_state run start)) = None) by (rewrite Libc; reflexivity).
  destruct (ProductionReadOpen.fair_single_root_fopen_reply _ _ _ _ _ _ _ _ _ _ Exec Fairly Root Text Mode Closed)
    as (opened_at & reply & _ & AtOpen & Frame & OpenAction & Open).
  destruct Frame as (In' & Out' & Libc' & OpenAcquisitions & Handle' & _).
  assert (NoHeap : allocations (libc (at_state run opened_at)) = []) by (rewrite Libc', Libc; reflexivity).
  assert (Pointer : exists b ofs, path = Vptr b ofs) by (destruct Text as [_ [b [ofs [Ptr _]]]]; eauto).
  rewrite Acquired in OpenAcquisitions.
  destruct (fair_fopen_reply_follows_generated_branch _ _ _ _ _ _ _ _ _ _ _ _
    Linked Exec Fairly AtOpen OpenAcquisitions OpenAction Open Path Pointer)
    as (branch_at & opened_mem & OpenBefore & In'' & Out'' & Handle'' & Heap & OpenFrame & OpenDiagnostics & Cases).
  assert (OpenDiagnostics' : diagnostics (libc (at_state run branch_at)) =
      Some (ProcessDiagnostics.diagnostic_stream (root_pid call) stream [] [] [] error_text)).
  { now rewrite OpenDiagnostics, Libc', Libc. }
  assert (IsInfo : ~ Mem.valid_block before info).
  { destruct ProductionMainRead.generated_main_read_prefix as (_ & _ & InfoType & _).
    destruct (Own _ _ InfoType) as (slot & AtSlot & Fresh & _).
    rewrite InfoCell in AtSlot. now injection AtSlot as <-. }
  assert (KeptImage : forall after, ProductionFileOpen.input_memory_frame ep (eq info) original after ->
    forall d, ProductionClosedImages.closed_block d after cfg).
  { intros after (Keep & _) d. eapply ProductionClosedImages.closed_unchanged; [exact Keep| |now apply ProductionClosedImages.scalar_closed_block].
    intro z. split.
    - intros offset Same. destruct Err as (eb & eo & Ptr & Live & _). rewrite Same in Ptr. injection Ptr as <- _.
      destruct ProductionMainRead.generated_main_read_prefix as (_ & ConfigType & _).
      destruct (Own _ _ ConfigType) as (slot & AtSlot & Fresh & _). rewrite ConfigCell in AtSlot. injection AtSlot as <-.
      exact (Fresh Live).
    - eapply Distinct; [exact InfoCell|exact ConfigCell|discriminate]. }
  assert (KeptArgument : forall after, ProductionFileOpen.input_memory_frame ep (eq info) original after ->
    ProductionMainRead.loader_output_argument call te before globals ep after stream).
  { intros after (Kept & _).
    destruct OutputArgument as (Channel & table & offset & target & ofs & Argument & Private). split; [exact Channel|].
    exists table, offset, target, ofs. split; [|exact Private].
    eapply ProductionMainRead.output_argument_preserved; [exact Argument|].
    eapply Mem.unchanged_on_implies; [exact Kept|]. intros peer pos ArgBlock _.
    destruct (Private peer ArgBlock) as (Live & _ & ArgErrnoApart). split; [exact ArgErrnoApart|].
    intros <-. contradiction. }
  assert (CallerFrame : forall after,
    ProductionFileOpen.input_memory_frame ep (eq info) original after ->
    Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals after /\
    Mem.load Mptr after cell 0 = Some stream /\ ProductionMainRead.stack_initial_loads le after /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before after /\
    (exists eb ofs, ep = Vptr eb ofs /\ Mem.valid_block before eb /\ ~ Mem.valid_block globals eb /\
      Mem.valid_access after Mint32 eb (Ptrofs.unsigned ofs) Writable) /\
    ProductionFileOpen.errno_initialized after ep /\
    (forall b, Mem.valid_block globals b -> Mem.valid_block before b) /\
    ProductionMainRead.main_cleanup_initialized le te after).
  { intros after (Keep & Perm & Errno).
    assert (OutsideGlobals : forall b, Mem.valid_block globals b -> ProductionFileOpen.outside_errno ep b /\ info <> b).
    { intros b Valid. split.
      - intros ofs Same. destruct Err as (eb & eo & Ptr & _ & Fresh & _). rewrite Same in Ptr. injection Ptr as <- _.
        contradiction.
      - intro Same. subst b. exact (IsInfo (GlobalBefore _ Valid)). }
    assert (CellValid : Mem.valid_block globals cell).
    { eapply Genv.find_symbol_not_fresh; [exact Loaded|]. rewrite ProductionStartup.loader_preserves_identifiers. exact Stderr. }
    split.
    - eapply Mem.unchanged_on_trans; [exact Globals|].
      eapply Mem.unchanged_on_implies; [exact Keep|]. intros b ofs [_ Valid] _. now apply OutsideGlobals.
    - split.
      + eapply Mem.load_unchanged_on; [exact Keep | intros; exact (OutsideGlobals _ CellValid) | exact LogLoad].
      + split.
        * intros [[id ofs] chunk] value At. cbn [ClightStackInit.scalar_load]. intros b ty Lookup.
          assert (IsConfig : id = _config).
          { unfold ProductionMainRead.config_initial_loads in At. apply in_app_or in At as [At|At].
            - cbn [List.In] in At. destruct At as [At|[At|[At|[]]]]; now inversion At.
            - apply in_flat_map in At as (i & _ & At). cbn [List.In] in At.
              destruct At as [At|[At|[]]]; now inversion At. }
          subst id. rewrite ConfigCell in Lookup. injection Lookup as <- <-.
          eapply Mem.load_unchanged_on; [exact Keep| |exact (Initialized _ _ At _ _ ConfigCell)].
          intros i Bound. split.
          -- intros offset Same. destruct Err as (eb & eo & Ptr & Live & _ & Write). rewrite Same in Ptr. injection Ptr as <- <-.
             destruct ProductionMainRead.generated_main_read_prefix as (_ & ConfigType & _).
             destruct (Own _ _ ConfigType) as (slot & AtSlot & Fresh & _). rewrite ConfigCell in AtSlot. injection AtSlot as <-.
             exact (Fresh Live).
          -- eapply Distinct; [exact InfoCell|exact ConfigCell|discriminate].
        * split.
          -- intros id ty Local. destruct (Own _ _ Local) as (b & At & New & Range).
             exists b. split; [exact At|]. split; [exact New|]. intros i Bounds. apply Perm, Range, Bounds.
          -- destruct Err as (eb & ofs & Ptr & Live & New & [Write Aligned] & Zero). split.
             ++ exists eb, ofs. split; [exact Ptr|]. split; [exact Live|]. split; [exact New|]. split; [|exact Aligned].
                intros i Range. apply Perm, Write, Range.
             ++ split.
                ** apply Errno.
                   --- intros target <-. exact (fun pos Same => Apart info pos Same eq_refl).
                   --- now exists Int.zero.
                ** split; [exact GlobalBefore |].
                   eapply ProductionMainRead.main_cleanup_preserved_by_unchanged_memory; [exact Cleanup|exact Keep|].
                   intros id b ty Active Found i.
                   pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup id) as Local.
                   rewrite Found in Local. symmetry in Local.
                   destruct (Own id ty Local) as (slot & AtSlot & Fresh & _).
                   rewrite Found in AtSlot. injection AtSlot as <-.
                   split.
                   --- intros pos Same. rewrite Same in Ptr. injection Ptr as <- _.
                       exact (Fresh Live).
                   --- intro Same. subst info.
                       apply (Distinct id _input_info b b ty MainInput.t_stat Found InfoCell); [|reflexivity].
                       destruct Active as [-> | ->]; discriminate. }
  destruct Cases as [(_ & InputOpened & b & fd & AtFileno & Active) | (-> & AtReport & NoStream & NoFiles)].
  - set (k := ProductionMainRead.main_read_cont le te) in *.
    set (f := Vptr b Ptrofs.zero) in *.
    set (file := open_input (root_pid call) f fd (input_attributes call)
       (ConfigLineInput.input_stream (input_image call) false false)).
    set (fileno_te := reader_before_fileno reader_te f) in *.
    rewrite In', In in Active.
    assert (InfoArg : PTree.get _info fileno_te = Some (Vptr info Ptrofs.zero)).
    { unfold fileno_te, reader_before_fileno, reader_after_fopen. now rewrite !PTree.gso by discriminate. }
    assert (AtFileno' : single_root call ep (ProductionFileOpen.fileno_input (stream_pointer file)
      (fileno_cont fileno_te k) opened_mem) (at_state run branch_at)) by exact AtFileno.
    assert (Owner : stream_owner file = root_pid call) by reflexivity.
    assert (NoHandle' : output_handle (at_state run branch_at) = None) by congruence.
    destruct (fair_fileno_reply_requests_fstat _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly
        AtFileno' Active Owner NoHandle' InfoArg) as (stat_at & _ & AtStat & Frame2).
    assert (Slot : Mem.range_perm opened_mem info 0 128 Cur Freeable).
    { destruct ProductionMainRead.generated_main_read_prefix as (_ & _ & InfoType & _).
      destruct (Own _ _ InfoType) as (slot & AtSlot & _ & Free).
      rewrite InfoCell in AtSlot. injection AtSlot as <-.
      rewrite (private_input_stat_size _ Linked) in Free. intros ofs Bounds.
      apply (proj1 (proj2 OpenFrame)), Free, Bounds. }
    set (stat_te := PTree.set _t'3 (Vint (stream_descriptor file)) fileno_te) in *.
    assert (StreamArg : PTree.get _input stat_te = Some (stream_pointer file)).
    { unfold stat_te, fileno_te, reader_before_fileno, reader_after_fopen.
      do 2 (rewrite PTree.gso by discriminate). apply PTree.gss. }
    assert (ConfigArg : PTree.get _config stat_te = Some (Vptr cfg Ptrofs.zero)).
    { unfold stat_te, fileno_te, reader_before_fileno, reader_after_fopen. now rewrite !PTree.gso by discriminate. }
    assert (DefaultResult : PTree.get _result stat_te = Some (Vint Int.mone)).
    { unfold stat_te, fileno_te, reader_before_fileno. rewrite PTree.gso by discriminate. apply PTree.gss. }
    destruct Frame2 as (In2 & Out2 & Lib2 & _ & Handle2 & _).
    destruct (fair_fstat_follows_generated_branch _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fairly AtStat
        ltac:(now rewrite Lib2) Owner ltac:(congruence) Slot Apart
        ltac:(exists b, Ptrofs.zero; reflexivity) StreamArg ConfigArg) as (j & m & _ & Frame3 & StatFrame & Branch).
    destruct Frame3 as (In3 & Out3 & Lib3 & _ & Handle3 & _).
    assert (Ready : input_stream (libc (at_state run j)) = Some file) by (now rewrite Lib3, Lib2).
    exists j, ep, m, le, te, cfg, info. cbn zeta.
    split; [exact ConfigCell|]. split; [exact InfoCell|]. do 3 (split; [congruence|]).
    split; [now rewrite Lib3, Lib2, Heap|].
    assert (Frames : ProductionFileOpen.input_memory_frame ep (eq info) original m).
    { eapply ProductionFileOpen.input_memory_frame_trans; [|exact StatFrame].
      eapply ProductionFileOpen.input_memory_frame_weaken with (writes := fun _ => False);
        [intros ? []|exact OpenFrame]. }
    destruct (CallerFrame _ Frames) as (GV & SL & IV & SF & EW & EI & LB & CL).
    split.
    { exists original, before, globals, cell, stream, error_text. rewrite Lib3, Lib2.
      specialize (KeptImage _ Frames). repeat (split; [assumption|]). exact (KeptArgument _ Frames). }
    right. split; [exact InputOpened|].
    destruct Branch as [(Parser & Device & Inode & ModeBits) | (failed_at & label & BeforeReport & StatAction & Symbol & Report)].
    + exists b, fd, (PTree.set _t'4 (Vint Int.zero) stat_te). cbn zeta.
      split; [exact Ready|]. split; [now rewrite PTree.gso by discriminate|].
      split; [now rewrite PTree.gso by discriminate|].
      split; [now rewrite PTree.gso by discriminate|].
      left. exact (conj Parser (conj Device (conj Inode ModeBits))).
    + exists b, fd, (PTree.set _t'4 (Vint Int.mone) stat_te). cbn zeta.
      split; [exact Ready|]. split; [now rewrite PTree.gso by discriminate|].
      split; [now rewrite PTree.gso by discriminate|].
      split; [now rewrite PTree.gso by discriminate|].
      right. exists failed_at, label. exact (conj BeforeReport (conj StatAction (conj Symbol Report))).
  - exists branch_at, ep, opened_mem, le, te, cfg, info. cbn zeta.
    split; [exact ConfigCell|]. split; [exact InfoCell|]. do 3 (split; [congruence|]).
    split; [congruence|].
    assert (Frames : ProductionFileOpen.input_memory_frame ep (eq info) original opened_mem).
    { eapply ProductionFileOpen.input_memory_frame_weaken with (writes := fun _ => False);
        [intros ? []|exact OpenFrame]. }
    destruct (CallerFrame _ Frames) as (GV & SL & IV & SF & EW & EI & LB & CL).
    split.
    { exists original, before, globals, cell, stream, error_text.
      specialize (KeptImage _ Frames). repeat (split; [assumption|]). exact (KeptArgument _ Frames). }
    left. split; [exact NoStream|]. split; [exact NoFiles|].
    exists opened_at, path, (reader_after_fopen reader_te Vnullptr).
    assert (Retained : c_string_at opened_mem path (input_path call)).
    { destruct Text as (NoNul & b & ofs & -> & LoadPath). split; [exact NoNul|].
      exists b, ofs. split; [reflexivity|].
      eapply Mem.loadbytes_unchanged_on; [exact (proj1 OpenFrame)| |exact LoadPath].
      intros i Range. split; [|tauto]. intros eo. now apply (PathApart b ofs eo). }
    pose proof (execution_argument_strings_fit _ _ _ _ Exec) as Fits.
    pose proof (representable_path_supplies_perror_label _ _ _ Retained
      (Fits (input_path call) ltac:(now right; left))) as Label.
    exact (conj OpenBefore (conj OpenAction (conj Label AtReport))).
Qed.

Definition stat_failure_close_cont te k :=
  Kcall (Some _t'5) reader MainReadParser.caller_env te (MainReadParser.after_close k).
Definition stat_failure_close_request f te k m :=
  Callstate MainReadParser.close_stream_external [f] (stat_failure_close_cont te k) m.

Theorem failed_fstat_perror_requests_close program te k m b ofs :
  ProgramLink.linked = Some program -> PTree.get _input te = Some (Vptr b ofs) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate Vundef (stat_error_cont te k) m)
    (stat_failure_close_request (Vptr b ofs) te k m).
Proof.
  intros Linked Input. pose proof MainReadParser.linked_read_parser_sites as Sites.
  rewrite Linked in Sites. destruct Sites as (_ & _ & Close).
  apply MainReadParser.defmap_callable in Close as (fn & Symbol & Found).
  unfold stat_error_cont, MainReadParser.after_parser.
  push ltac:(apply ClightLocal.step_returnstate).
  push ltac:(apply ClightLocal.step_skip_seq).
  push ltac:(apply ClightLocal.step_seq).
  push ltac:(apply ClightLocal.step_seq).
  eapply rt1n_trans; [|apply rt1n_refl]. unfold stat_failure_close_request, stat_failure_close_cont.
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [file_type])
    (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global; [apply PTree.gempty|].
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vptr b ofs).
    + now apply eval_Etempvar.
    + reflexivity.
    + constructor.
  - cbn [Genv.find_funct]. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Found | congruence].
  - reflexivity.
Qed.

Definition report_ready call s :=
  exists log, diagnostics (libc s) = Some log /\ ProcessDiagnostics.stderr_owner log = root_pid call /\
    (exists b ofs, ProcessDiagnostics.stderr_pointer log = Vptr b ofs).

Lemma perror_kernel_unsupported (ge : genv) msg k m :
  kernel_unsupported ge (Callstate perror_external [msg] k m).
Proof.
  unfold kernel_unsupported, perror_external, syscall. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Local Lemma produce_perror_reply p stderr text label msg k m old :
  (exists b ofs, stderr = Vptr b ofs) ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) ->
  Mem.loadv Mint32 m (errno_cell p) = Some (Vint old) ->
  (exists b ofs, errno_cell p = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  exists attempt emitted m',
    ConfigEndDiagnostics.libc_end_report p stderr text (ConfigEndDiagnostics.FileErrorReport label)
      (Callstate perror_external [msg] k m) attempt emitted (Returnstate Vundef k m').
Proof.
  intros Pointer Label Errno Writable.
  assert (Stream : match stderr with Vptr _ _ => True | _ => False end) by (destruct Pointer as (b & ofs & ->); exact I).
  set (kind := ConfigEndDiagnostics.FileErrorReport label).
  set (bytes := ConfigEndDiagnostics.end_report_bytes text kind old).
  destruct (Z_le_dec (Zlength bytes) Int.max_signed) as [Fits | Large].
  - exists (ConfigEndDiagnostics.end_report_attempt kind old), bytes, m.
    exact (ConfigEndDiagnostics.RunEndReport _ _ _ kind msg k m m old (Int.repr (Zlength bytes)) None bytes
      Stream Label Errno (ConfigReadReportIO.ReportWritten bytes None Fits) eq_refl).
  - destruct Writable as (b & ofs & At & Slot).
    destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 1)) Slot) as (m' & Stored).
    assert (StoreErr : set_errno p m 1 = Some m') by (unfold set_errno; now rewrite At).
    exists (ConfigEndDiagnostics.end_report_attempt kind old), (firstn 0 bytes), m'.
    exact (ConfigEndDiagnostics.RunEndReport _ _ _ kind msg k m m' old Int.mone (Some 1) (firstn 0 bytes)
      Stream Label Errno (ConfigReadReportIO.ReportWriteFailed bytes 0 Int.mone 1
       ltac:(lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; split; congruence)) StoreErr).
Qed.

Local Lemma scheduled_perror_reply_enabled {ledger : list Observation.Resource -> Prop} {writer} points program call ep label msg k m old s :
  single_root_with_writer ledger writer call ep (Callstate perror_external [msg] k m) s -> report_ready call s ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Root (log & Log & Owner & Stream) Label Loaded Writable.
  set (pid := root_pid call).
  set (request := Callstate perror_external [msg] k m).
  set (p := process None ep (Running request)).
  destruct (produce_perror_reply p (ProcessDiagnostics.stderr_pointer log) (ProcessDiagnostics.stderr_error_text log)
    label msg k m old Stream Label Loaded Writable) as (attempt & emitted & m' & Report).
  set (updated := libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
    (allocations (libc s))).
  assert (Here : current_process s pid = Some p) by exact (single_root_current_present _ _ _ _ Root).
  exists (ExternalEvent pid ExternalOK), (ProductionLibc.update_libc s pid p (Returnstate Vundef k m') None updated).
  split; [reflexivity|].
  eapply ProductionExternal; [exact Here|reflexivity| |reflexivity|].
  - unfold pid. rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc external_call].
    do 4 right. left. split; [reflexivity|].
    assert (Invisible : visible_mapping s (Some pid) = None).
    { unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Root). now destruct (uses_shared_view s (Some pid)). }
    eapply ProductionLibc.ScheduledLibc with (before := request) (imported := m).
    + exact Here.
    + reflexivity.
    + now rewrite Invisible.
    + eapply (ProductionLibc.ReportError _ _ _ _ _ log label attempt emitted); eassumption.
    + now rewrite Invisible.
Qed.

Theorem fair_single_root_perror_returns {ledger : list Observation.Resource -> Prop} {writer} points program call run ep label msg k m old n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root_with_writer ledger writer call ep (Callstate perror_external [msg] k m) (at_state run n) ->
  report_ready call (at_state run n) ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  exists j m' error log attempt emitted, (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root_with_writer ledger writer call ep (Returnstate Vundef k m') (at_state run (S j)) /\
    at_state run (S j) = ProductionLibc.update_libc (at_state run j) (root_pid call)
      (process None ep (Running (Callstate perror_external [msg] k m))) (Returnstate Vundef k m') None
      (libc_state (input_stream (libc (at_state run j))) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
        (allocations (libc (at_state run j)))) /\
    single_root_resources (at_state run n) (at_state run j) /\ diagnostics (libc (at_state run n)) = Some log /\
    ConfigReadReportIO.report_errno (process None ep (Running (Callstate perror_external [msg] k m))) m error m'.
Proof.
  intros Linked Exec Fairly Root Ready Label Loaded Writable.
  set (P := report_ready call).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { unfold P, report_ready. intros s s' Active (_ & _ & Libc & _). now rewrite Libc. }
  assert (Enabled : forall s,
    single_root_with_writer ledger writer call ep (Callstate perror_external [msg] k m) s -> P s ->
    pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here Active. eapply scheduled_perror_reply_enabled; eassumption. }
  assert (NoWrite : no_writev_request (Callstate perror_external [msg] k m)) by (intro Eq; discriminate Eq).
  destruct (fair_single_root_external_reply_writer program _ call run ep (EF_external "perror"%string (mksignature [AST.Xptr] AST.Xvoid cc_default)) [MainInput.path_type] tvoid cc_default [msg] k m n P Linked Exec Fairly
    (or_intror NoWrite) (perror_kernel_unsupported _ _ _ _) Preserve Enabled Root Ready)
    as (j & reply & Later & AtCall & _ & Frame & Action & External).
  destruct (ProductionReadRequests.linux_external_returns_perror _ _ _ _ _ _ _ _ _ _
    (single_root_current_present _ _ _ _ AtCall) eq_refl
    (root_no_mapping _ _ _ _ AtCall) (root_not_detached _ _ _ _ AtCall) External)
    as (m' & error & log & attempt & emitted & -> & Updated & Log & Errno & _).
  exists j, m', error, log, attempt, emitted. split; [exact Later|]. split; [exact Action|].
  split; [|refine (conj Updated (conj Frame (conj _ Errno))); now rewrite <- (proj1 (proj2 (proj2 Frame)))].
  rewrite Updated. unfold ProductionLibc.update_libc, merge_runtime. rewrite (root_not_detached _ _ _ _ AtCall).
  constructor; cbn [host_of runtime timed_process_host update_life replace_processes processes parent_pid errno_cell].
  - exact (root_invocation _ _ _ _ AtCall).
  - change (PTree.set (root_pid call) (process None ep (Running (Returnstate Vundef k m')))
      (processes (host_of (at_state run j))) =
      PTree.set (root_pid call) (process None ep (Running (Returnstate Vundef k m'))) (PTree.empty _)).
    now rewrite (root_processes _ _ _ _ AtCall), PTree.set2.
  - reflexivity.
  - exact (root_no_timer _ _ _ _ AtCall).
  - exact (root_no_output _ _ _ _ AtCall).
  - reflexivity.
  - exact (root_input_ledger _ _ _ _ AtCall).
Qed.

Theorem fair_perror_then_ordinary points program call run ep label msg k m old n
    (resume : mem -> state) :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (Callstate perror_external [msg] k m) (at_state run n) ->
  report_ready call (at_state run n) -> output_handle (at_state run n) = None ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  (forall m', ClightStackInit.ordinary_steps (globalenv program) (Returnstate Vundef k m') (resume m')) ->
  exists j m' error log attempt emitted, (n < j)%nat /\ single_root call ep (resume m') (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = input_stream (libc (at_state run n)) /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    output_handle (at_state run j) = output_handle (at_state run n) /\
    diagnostics (libc (at_state run n)) = Some log /\
    diagnostics (libc (at_state run j)) = Some (ProcessDiagnostics.after_end_report log attempt emitted) /\
    ConfigReadReportIO.report_errno (process None ep (Running (Callstate perror_external [msg] k m))) m error m'.
Proof.
  intros Linked Exec Fairly Root Ready NoOutput Label Loaded Writable Continue.
  destruct (fair_single_root_perror_returns _ _ _ _ _ _ _ _ _ _ _
      Linked Exec Fairly Root Ready Label Loaded Writable)
    as (reply_at & m' & error & log & attempt & emitted & Later & _ & Returned & Updated & Before & Log & Errno).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly (Continue m') _ Returned)
    as (j & End & Here & After).
  exists j, m', error, log, attempt, emitted. split; [lia|]. split; [exact Here|].
  destruct Before as (In & Out & Libc & Acq & Handle & _).
  destruct After as (In' & Out' & Libc' & Acq' & Handle' & _).
  rewrite In', Out', Libc', Acq', Handle', Updated.
  cbn [ProductionLibc.update_libc disk_input disk_output libc input_stream allocations acquired_resources output_handle diagnostics].
  rewrite In, Out, Libc, Acq, Handle. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
    (conj eq_refl (conj eq_refl (conj Log (conj eq_refl Errno)))))))).
Qed.

Theorem fair_failed_fopen_returns points program call run ep label path te k m old n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (Callstate perror_external [path] (error_cont te k) m) (at_state run n) ->
  report_ready call (at_state run n) -> output_handle (at_state run n) = None ->
  ConfigLibc.dry_cstring m path (ConfigWords.bytes label) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  input_stream (libc (at_state run n)) = None ->
  exists j m', (n < j)%nat /\
    single_root call ep (Returnstate (Vint Int.mone) (call_cont k) m') (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = None /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    output_handle (at_state run j) = None /\ ProductionFileOpen.input_memory_frame ep (fun _ => False) m m'.
Proof.
  intros Linked Exec Fairly Root Ready NoOutput Label Loaded Writable Closed.
  destruct (fair_perror_then_ordinary _ _ _ _ _ _ _ _ _ _ _
      (fun m' => Returnstate (Vint Int.mone) (call_cont k) m') Linked Exec Fairly Root Ready NoOutput
      Label Loaded Writable (failed_fopen_perror_returns program te k))
    as (j & m' & error & log & attempt & emitted & Later & Here & In & Out & Stream & Heap & Acq & Handle & _ & _ & Errno).
  exists j, m'. split; [exact Later|]. split; [exact Here|].
  refine (conj In (conj Out (conj _ (conj Heap (conj Acq (conj _ _)))))); try congruence.
  exact (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Errno).
Qed.

Theorem fair_failed_fstat_requests_close points program call run ep label stream te k m old b ofs n :
  ProgramLink.linked = Some program ->
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (stat_error_request label te k m) (at_state run n) ->
  report_ready call (at_state run n) -> output_handle (at_state run n) = None ->
  ConfigLibc.dry_cstring m label (ConfigWords.bytes "stat input"%string) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable) ->
  input_stream (libc (at_state run n)) = Some stream ->
  stream_pointer stream = Vptr b ofs -> PTree.get _input te = Some (Vptr b ofs) ->
  exists j m' error log attempt emitted, (n < j)%nat /\
    single_root call ep (stat_failure_close_request (stream_pointer stream) te k m') (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = Some stream /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    output_handle (at_state run j) = None /\ diagnostics (libc (at_state run n)) = Some log /\
    diagnostics (libc (at_state run j)) = Some (ProcessDiagnostics.after_end_report log attempt emitted) /\
    ConfigReadReportIO.report_errno (process None ep (Running (stat_error_request label te k m))) m error m' /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m m'.
Proof.
  intros Linked Exec Fairly Root Ready NoOutput Label Loaded Writable Active Pointer Input.
  rewrite Pointer.
  destruct (fair_perror_then_ordinary _ _ _ _ _ _ _ _ _ _ _
      (stat_failure_close_request (Vptr b ofs) te k) Linked Exec Fairly Root Ready NoOutput Label Loaded Writable
      ltac:(intro m'; exact (failed_fstat_perror_requests_close program te k m' b ofs Linked Input)))
    as (j & m' & error & log & attempt & emitted & Later & Here & In & Out & Stream & Heap & Acq & Handle
      & Log & Updated & Errno).
  exists j, m', error, log, attempt, emitted. split; [exact Later|]. split; [exact Here|].
  refine (conj In (conj Out (conj _ (conj Heap (conj Acq (conj _ (conj Log (conj Updated (conj Errno _)))))))));
    try congruence.
  exact (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Errno).
Qed.

Theorem fair_fault_free_execution_reaches_parser points program call run :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ~ failure_seen run ->
  exists j ep m le te cfg info b fd reader_te,
    let f := Vptr b Ptrofs.zero in
    single_root call ep (MainReadParser.parser_callstate f (Vptr cfg Ptrofs.zero) reader_te
      (ProductionMainRead.main_read_cont le te) m) (at_state run j) /\
    PTree.get _config le = Some (cfg, MainInput.t_config) /\
    PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    PTree.get _input reader_te = Some f /\ PTree.get _config reader_te = Some (Vptr cfg Ptrofs.zero) /\
    disk_input (at_state run j) = input_image call /\ disk_output (at_state run j) = output_image call /\
    output_handle (at_state run j) = None /\ allocations (libc (at_state run j)) = [] /\
    input_stream (libc (at_state run j)) = Some (open_input (root_pid call) f fd (input_attributes call)
            (ConfigLineInput.input_stream (input_image call) false false)) /\
    Mem.load Mint64 m info 0 = Some (Vlong (device_number (input_attributes call))) /\
    Mem.load Mint64 m info 8 = Some (Vlong (inode_number (input_attributes call))) /\
    Mem.load Mint32 m info 16 = Some (Vint (mode_bits (input_attributes call))).
Proof.
  intros Exec Fairly NoFault.
  assert (Clean : forall n, action_at run n <> Some (ExternalEvent (root_pid call) ExternalFailed)).
  { intros n At. apply NoFault. exists n, (ExternalEvent (root_pid call) ExternalFailed). split; [exact At|exact I]. }
  destruct (fair_execution_reaches_read_boundary _ _ _ _ Exec Fairly)
    as (j & ep & m & le & te & cfg & info & Config & Info & In & Out & Handle & NoHeap & _ & Branch).
  destruct Branch as [(_ & _ & failure & path & tmps & _ & Open & _ & _) | (_ & b & fd & reader_te & Active & Stream & Object & _ & Status)].
  - exact (False_rect _ (Clean _ Open)).
  - destruct Status as [(Parser & Device & Inode & Mode) | (failure & label & _ & Stat & _)].
    + exists j, ep, m, le, te, cfg, info, b, fd, reader_te. cbn zeta.
      split; [exact Parser|]. repeat split; assumption.
    + exact (False_rect _ (Clean _ Stat)).
Qed.
