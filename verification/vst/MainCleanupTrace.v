From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainCleanupEntry MainReapFinish ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require ClightLocal MainClose MainMmap MainWait ProcessLinuxFile ProgramLink ScalarStore TraceCall
  TraceClight TraceLockedEntry WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition trace_write_func := ProgramLink.rename_func TraceCall.trace_rename TraceClight.f_trace_write.
Local Definition trace_write_symbol := MainMmap.main_rename _trace_write.
Local Definition trace_types := [tptr MainClose.t_shared; tint].
Local Definition trace_error_code :=
  match after_remove_cleanup with
  | Ssequence (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ save) _)) _) _ => save
  | _ => Sskip end.
Local Definition trace_error_guard :=
  match after_remove_cleanup with Ssequence (Ssequence _ guard) _ => guard | _ => Sskip end.
Definition after_trace_cleanup :=
  match after_remove_cleanup with Ssequence _ tail => tail | _ => Sskip end.

Definition cleanup_regs k le te b cap sid :=
  match main_after_remove k le te b cap sid Mem.empty with State _ _ _ _ regs _ => regs | _ => te end.
Local Definition trace_regs k le te b cap sid := PTree.set _t'20 (Vptr b Ptrofs.zero)
  (PTree.set _t'19 (Vint Int.one) (cleanup_regs k le te b cap sid)).
Definition main_trace_cont k le te b cap sid :=
  Kcall (Some _t'12) MainMmap.linked_main le (trace_regs k le te b cap sid)
    (Kseq trace_error_code (Kseq trace_error_guard (Kseq after_trace_cleanup k))).
Definition at_main_trace_write k le te b cap sid fd m :=
  Callstate (Ctypes.Internal trace_write_func) [Vptr b Ptrofs.zero; Vint fd]
    (main_trace_cont k le te b cap sid) m.

Local Lemma linked_trace_write_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) trace_write_symbol = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Ctypes.Internal trace_write_func)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Definition cleanup_trace_regs regs b := PTree.set _t'20 (Vptr b Ptrofs.zero) (PTree.set _t'19 (Vint Int.one) regs).
Definition cleanup_trace_cont k le regs b :=
  Kcall (Some _t'12) MainMmap.linked_main le (cleanup_trace_regs regs b)
    (Kseq trace_error_code (Kseq trace_error_guard (Kseq after_trace_cleanup k))).

Theorem write_reaped_trace program k le regs run reaped b fd jm F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainClose.t_run) ->
  le ! _all_reaped = Some (reaped, tbool) -> le ! trace_write_symbol = None ->
  regs ! _output_fd = Some (Vint fd) ->
  app_pred (reaped_flag reaped true * (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * F))%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State MainMmap.linked_main after_remove_cleanup k le regs (m_dry jm))
    (Callstate (Ctypes.Internal trace_write_func) [Vptr b Ptrofs.zero; Vint fd]
      (cleanup_trace_cont k le regs b) (m_dry jm)).
Proof.
  intros Linked Run Reaped Unshadowed Fd Owned.
  pose proof linked_trace_write_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  assert (Cell : (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * (reaped_flag reaped true * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  pose proof (ScalarStore.load_owned_scalar jm tbool Mbool (Vptr reaped Ptrofs.zero) (Vint Int.one) _ _
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned) as ReapedLoad.
  assert (Shared : forall ts, @Clight.eval_expr (globalenv program) le ts (m_dry jm) MainMmap.run_shared (Vptr b Ptrofs.zero)).
  { intro ts. eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
    - apply MainMmap.eval_run_shared; assumption.
    - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact (TraceLockedEntry.read_shared_cell jm run b _ Cell)]. }
  assert (Descriptor : (cleanup_trace_regs regs b) ! _output_fd = Some (Vint fd)).
  { unfold cleanup_trace_regs. now do 2 rewrite PTree.gso by discriminate. }
  do 3 seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.one);
    eapply eval_Elvalue with (loc := reaped) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_local | apply deref_loc_value with (chunk := Mbool); [reflexivity | exact ReapedLoad]]). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [apply eval_Etempvar, PTree.gss | reflexivity]).
  do 2 seq. control ltac:(eapply ClightLocal.step_set with (v := Vptr b Ptrofs.zero); apply Shared). skip.
  unfold cleanup_trace_cont.
  eapply Relation_Operators.rt1n_trans; [split |].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := trace_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; assumption | apply deref_loc_reference; reflexivity].
    + unfold trace_types. eapply eval_Econs with (v1 := Vptr b Ptrofs.zero);
        [apply eval_Etempvar, PTree.gss | reflexivity |].
      eapply eval_Econs with (v1 := Vint fd); [now apply eval_Etempvar | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - reflexivity.
  - apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_main_writes_trace_after_reaping program k le te run reaped b cap sid fd jm F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainClose.t_run) ->
  le ! _all_reaped = Some (reaped, tbool) -> le ! trace_write_symbol = None ->
  (cleanup_regs k le te b cap sid) ! _output_fd = Some (Vint fd) ->
  app_pred (reaped_flag reaped true * (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * F))%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (main_after_remove k le te b cap sid (m_dry jm))
    (at_main_trace_write k le te b cap sid fd (m_dry jm)).
Proof.
  intros Linked Run Reaped Unshadowed Fd Owned.
  exact (write_reaped_trace program k le (cleanup_regs k le te b cap sid) run reaped b fd jm F
    Linked Run Reaped Unshadowed Fd Owned).
Qed.

Definition main_after_trace_success k le te b cap sid m :=
  State MainMmap.linked_main after_trace_cleanup k le
    (PTree.set _t'11 (Vint Int.zero) (PTree.set _t'12 (Vint Int.zero) (trace_regs k le te b cap sid))) m.

Theorem linked_main_continues_after_trace_success ge k le te b cap sid m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint Int.zero) (main_trace_cont k le te b cap sid) m)
    (main_after_trace_success k le te b cap sid m).
Proof.
  unfold main_trace_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | reflexivity]). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  apply Relation_Operators.rt1n_refl.
Qed.
