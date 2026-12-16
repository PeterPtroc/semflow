From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import IpcClight IpcCreateEntry.
From SemFlow Require ClightLocal ConfigNumberEntry IpcCreateInit IpcCreateReturn IpcCreateScheduled
  MainCleanupEntry MainReapReturn ProcessLinuxFile ProgramLink.

Local Notation create := IpcCreateInit.linked_create.
Local Notation errno := ConfigNumberEntry.number_errno_external.
Local Notation cpath := ProcessLinuxFile.unchanged_c_steps.
Local Definition failed_temps cap sid := PTree.set _t'5 (Vint Int.mone) (semget_temps cap sid).
Local Definition read_errno := Sset _saved (Ederef (Etempvar _t'2 (tptr tint)) tint).
Local Definition failure_tail := match IpcCreateReturn.failure_branch with Ssequence _ t => t | _ => Sskip end.
Local Definition remove_guard := match failure_tail with Ssequence (Ssequence _ g) _ => g | _ => Sskip end.
Local Definition restore_tail := match failure_tail with Ssequence _ t => t | _ => Sskip end.
Definition save_cont k values arg cap sid :=
  Kcall (Some _t'2) create (stack_bindings values arg) (failed_temps cap sid)
    (Kseq read_errno (Kseq failure_tail (Kseq IpcCreateScheduled.return_semid k))).
Definition saved_temps cap sid ep err := PTree.set _saved (Vint err) (PTree.set _t'2 ep (failed_temps cap sid)).
Definition remove_cont k values arg cap sid ep err :=
  Kcall (Some _t'3) create (stack_bindings values arg) (saved_temps cap sid ep err)
    (Kseq remove_guard (Kseq restore_tail (Kseq IpcCreateScheduled.return_semid k))).

Local Ltac control tac := eapply Relation_Operators.rt1n_trans; [split; [tac | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac call_errno fn Position Function :=
  unfold ConfigNumberEntry.number_errno_stmt;
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity]
    | apply eval_Enil | exact Function | reflexivity]).

Theorem setall_failure_requests_errno program k values arg cap sid m :
  ProgramLink.linked = Some program ->
  cpath (globalenv program)
    (Returnstate (Vint Int.mone) (IpcCreateScheduled.setall_reply k values arg cap sid) m)
    (Callstate errno [] (save_cont k values arg cap sid) m).
Proof.
  intro Link. pose proof MainReapReturn.linked_errno_symbol as Symbol. rewrite Link in Symbol.
  destruct Symbol as (fn & Position & Function).
  unfold IpcCreateScheduled.setall_reply, IpcCreateInit.setall_cont, ProcessLinuxFile.unchanged_c_steps.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  change IpcCreateScheduled.setall_guard with
    (Sifthenelse (Ebinop Oeq (Etempvar _t'5 tint) IpcCreateEntry.minus_one tint) IpcCreateReturn.failure_branch Sskip).
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity] | reflexivity]).
  change IpcCreateReturn.failure_branch with
    (Ssequence (Ssequence (ConfigNumberEntry.number_errno_stmt _t'2) read_errno) failure_tail).
  do 2 seq. call_errno fn Position Function. apply Relation_Operators.rt1n_refl.
Qed.

Theorem saved_errno_requests_remove program k values arg cap sid eb eo err m :
  ProgramLink.linked = Some program -> Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint err) ->
  cpath (globalenv program) (Returnstate (Vptr eb eo) (save_cont k values arg cap sid) m)
    (MainCleanupEntry.at_remove_request (remove_cont k values arg cap sid (Vptr eb eo) err) sid m).
Proof.
  intros Link Load. pose proof MainCleanupEntry.linked_remove_symbol as Symbol. rewrite Link in Symbol.
  destruct Symbol as (fn & Position & Function).
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt;
    [|exact (MainCleanupEntry.linked_ipc_remove_requests_semctl _ _ _ _ Link)].
  unfold save_cont, read_errno. control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(apply ClightLocal.step_set with (v := Vint err);
    eapply eval_Elvalue with (loc := eb) (ofs := eo) (bf := Full);
    [apply eval_Ederef, eval_Etempvar, PTree.gss | eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]]).
  skip. change failure_tail with (Ssequence (Ssequence
    (Scall (Some _t'3) (Evar MainCleanupEntry.remove_symbol (Tfunction [tint] tint cc_default)) [Etempvar _semid tint])
    remove_guard) restore_tail).
  do 2 seq. control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default) (vargs := [Vint sid]);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
       [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity]
    | eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar; reflexivity | reflexivity | constructor]
    | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.
