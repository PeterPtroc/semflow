From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import IpcClight IpcCreateEntry IpcSetallFailure ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ConfigNumberEntry IpcCreateInit IpcCreateScheduled IpcFailureReturn
  MainCleanupEntry MainReadParser MainReapReturn ProcessLinuxFile ProductionReadStat ProgramLink.
Local Notation create := IpcCreateInit.linked_create.
Local Notation errno := ConfigNumberEntry.number_errno_external.
Local Notation cpath := ProcessLinuxFile.unchanged_c_steps.
Local Notation guard := IpcSetallFailure.remove_guard.
Local Notation restore := IpcSetallFailure.restore_tail.
Local Notation outer k := (Kseq IpcCreateScheduled.return_semid k).
Definition label := IpcCreateInit.ipc_global ___stringlit_1.
Local Definition report := Scall None (Evar _perror (Tfunction [tptr tuchar] tvoid cc_default))
  [Evar label (tarray tuchar 37)].
Definition removed_temps cap sid ep err r := PTree.set _t'3 (Vint r) (saved_temps cap sid ep err).
Definition report_cont k values arg te := Kcall None create (stack_bindings values arg) te (Kseq restore (outer k)).
Local Definition write_errno := Sassign (Ederef (Etempvar _t'4 (tptr tint)) tint) (Etempvar _saved tint).
Local Definition finish k := Kseq (Sreturn (Some IpcCreateEntry.minus_one)) (outer k).
Definition restore_cont k values arg te := Kcall (Some _t'4) create (stack_bindings values arg) te
  (Kseq write_errno (finish k)).
Local Ltac control tac := eapply Relation_Operators.rt1n_trans; [split; [tac | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac resume := control ltac:(apply ClightLocal.step_returnstate); skip.
Local Ltac remove_reply r taken result :=
  unfold MainCleanupEntry.remove_kernel_cont, MainCleanupEntry.remove_return; resume;
  control ltac:(eapply ClightLocal.step_return_1 with (v := Vint r);
    [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]);
  unfold remove_cont; resume;
  change guard with (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tint) IpcCreateEntry.minus_one tint) report Sskip);
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := taken) (v1 := Vint result);
    [eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity] | reflexivity]).

Local Lemma restore_requests_errno program k values arg te m :
  ProgramLink.linked = Some program ->
  cpath (globalenv program) (State create restore (outer k) (stack_bindings values arg) te m)
    (Callstate errno [] (restore_cont k values arg te) m).
Proof.
  intro Link. pose proof MainReapReturn.linked_errno_symbol as Symbol. rewrite Link in Symbol.
  destruct Symbol as (fn & Position & Function).
  change restore with (Ssequence (Ssequence (ConfigNumberEntry.number_errno_stmt _t'4) write_errno)
    (Sreturn (Some IpcCreateEntry.minus_one))). do 2 seq.
  unfold ConfigNumberEntry.number_errno_stmt.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity]
    | apply eval_Enil | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem removed_requests_errno program k values arg cap sid ep err m :
  ProgramLink.linked = Some program ->
  cpath (globalenv program) (Returnstate (Vint Int.zero)
    (MainCleanupEntry.remove_kernel_cont (remove_cont k values arg cap sid ep err) sid) m)
    (Callstate errno [] (restore_cont k values arg (removed_temps cap sid ep err Int.zero)) m).
Proof.
  intro Link. remove_reply Int.zero false Int.zero. skip. exact (restore_requests_errno _ _ _ _ _ _ Link).
Qed.

Theorem denied_requests_perror program k values arg cap sid ep err m text :
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) label = Some text ->
  cpath (globalenv program) (Returnstate (Vint Int.mone)
    (MainCleanupEntry.remove_kernel_cont (remove_cont k values arg cap sid ep err) sid) m)
    (Callstate ProductionReadStat.perror_external [Vptr text Ptrofs.zero]
      (report_cont k values arg (removed_temps cap sid ep err Int.mone)) m).
Proof.
  intros Link Text. destruct ProductionReadStat.generated_read_stat_sites as [_ Sites]. rewrite Link in Sites.
  destruct Sites as (_ & _ & Perror). apply MainReadParser.defmap_callable in Perror as (fn & Position & Function).
  remove_reply Int.mone true Int.one. unfold report.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tptr tuchar])
    (tyres := tvoid) (cconv := cc_default) (vargs := [Vptr text Ptrofs.zero]);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
       [apply eval_Evar_global; [reflexivity|exact Position] | apply deref_loc_reference; reflexivity]
    | eapply eval_Econs with (v1 := Vptr text Ptrofs.zero);
      [eapply eval_Elvalue with (loc := text) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; [reflexivity|exact Text] | apply deref_loc_reference; reflexivity]
      |reflexivity|constructor] | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem reported_requests_errno program k values arg te m :
  ProgramLink.linked = Some program ->
  cpath (globalenv program) (Returnstate Vundef (report_cont k values arg te) m)
    (Callstate errno [] (restore_cont k values arg te) m).
Proof. intro Link. unfold report_cont. resume. exact (restore_requests_errno _ _ _ _ _ _ Link). Qed.

Definition restored_temps te (ep : val) := PTree.set _t'4 ep te.
Theorem restore_saved_errno ge k values arg cap sid eb eo err r m out region :
  let te := removed_temps cap sid (Vptr eb eo) err r in
  import_shared region m = Some m -> import_shared region out = Some out ->
  Mem.store Mint32 m eb (Ptrofs.unsigned eo) (Vint err) = Some out ->
  Smallstep.star ordinary_view_step ge
    (Returnstate (Vptr eb eo) (restore_cont k values arg te) m,region) E0
    (IpcFailureReturn.returning_error (outer k) values arg (restored_temps te (Vptr eb eo)) out,region).
Proof.
  intros te Sync Post Store. set (regs := restored_temps te (Vptr eb eo)).
  set (at_write := State create write_errno (finish k) (stack_bindings values arg) regs m).
  assert (Before : cpath ge (Returnstate (Vptr eb eo) (restore_cont k values arg te) m) at_write).
  { unfold restore_cont. resume. apply Relation_Operators.rt1n_refl. }
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0);
    [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Before Sync)| |reflexivity].
  eapply Smallstep.star_left with (s2 := (State create Sskip (finish k) (stack_bindings values arg) regs out,region))
    (t1 := E0) (t2 := E0); [| |reflexivity].
  - apply OrdinaryViewStep with (synchronized := m); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Post)].
    unfold at_write, write_errno. cbn [with_mem].
    eapply ClightLocal.step_assign with (loc := eb) (ofs := eo) (bf := Full) (v2 := Vint err) (v := Vint err);
      [apply eval_Ederef, eval_Etempvar, PTree.gss | apply eval_Etempvar; reflexivity | reflexivity
      | eapply assign_loc_value; [reflexivity | exact Store]].
  - apply Smallstep.star_one. apply OrdinaryViewStep with (synchronized := out);
      [exact Post|apply ClightLocal.step_skip_seq|exact (shared_snapshot_round_trip _ _ _ Post)].
Qed.
