From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry MainForkReturn MainMmap ProcessCore
  ProductionWorkerReason ProductionWorkerReport ProductionWorkerIdentity ProductionWorkerDispatch
  ProductionDiagnostics ProductionExitCut ProductionWorkerExit.
From SemFlow Require ClightLocal MainReapReport ProductionSingleRoot ProductionMainSignal ProductionReportSites ProgramLink MmapGuard.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition print_temps te ep err detail stream :=
  PTree.set _t'25 (ptr stream) (PTree.set _t'4 detail (reason_temps te ep err)).
Definition print_stmt := match print_tail with Ssequence _ c => c | _ => Sskip end.
Definition print_site k ve te ep err detail stream :=
  State MainForkReturn.code print_stmt (report_cont k) ve (print_temps te ep err detail stream).
Definition printed_cont k ve te ep err detail stream :=
  Kcall None MainForkReturn.code ve (print_temps te ep err detail stream) (report_cont k).
Definition failure_exit_cont k ve te ep err detail stream :=
  Kcall None MainForkReturn.code ve (print_temps te ep err detail stream)
    (Kseq MainForkReturn.record_child (spawn_iter_cont k)).

Lemma worker_print_path (ge : Clight.genv) k ve te ep err detail cell stream :
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some cell ->
  guarded_path ge (fun m => Mem.load Mptr m cell 0 = Some (ptr stream))
    (Returnstate detail (text_cont k ve te ep err)) (print_site k ve te ep err detail stream).
Proof.
  intros Free Symbol. next_guarded ltac:(apply ClightLocal.step_returnstate).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v:=ptr stream); eapply eval_Elvalue with
    (loc:=cell) (ofs:=Ptrofs.zero) (bf:=Full);
    [apply eval_Evar_global; [exact Free|exact Symbol]|eapply deref_loc_value with (chunk:=Mptr);
      [reflexivity|assumption]]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
Qed.

Lemma worker_print_exit program k ve te ep err detail stream v :
  ProgramLink.linked = Some program -> PTree.get __exit ve = None ->
  control_path (globalenv program) (Returnstate v (printed_cont k ve te ep err detail stream))
    (quit_request Int.one (failure_exit_cont k ve te ep err detail stream)).
Proof.
  intros Link Free. pose proof ProductionWorkerExit.linked_exit as Symbol. rewrite Link in Symbol.
  destruct Symbol as (fn & Address & Callee).
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_call with (vf := ptr fn)
    (tyargs := [tint]) (tyres := tvoid) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [exact Free|exact Address]|now apply deref_loc_reference]|
      eapply eval_Econs with (v1 := Vint Int.one); [constructor|reflexivity|constructor]|exact Callee|reflexivity]).
  apply rt1n_refl.
Qed.

Local Lemma print_link : match ProgramLink.linked with Some program =>
  let ge := globalenv program in
    match PTree.get _Actor (genv_cenv ge) with
    | Some co => Ctypes.field_offset ge _name (co_members co) = Errors.OK (0,Full)
    | None => False end
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Definition name_arg := match print_stmt with Scall _ _ (_ :: _ :: x :: _) => x | _ => Econst_int Int.zero tint end.
Lemma worker_name_arg program ve te m cfg i : ProgramLink.linked = Some program -> 0 <= i < 32 ->
  PTree.get _config te = Some (ptr cfg) -> PTree.get _i te = Some (counter i) ->
  Clight.eval_expr (globalenv program) ve te m name_arg (actor_at cfg i).
Proof.
  intros Link Range Config Index. pose proof MainReapReport.linked_actor_layout as Layout.
  pose proof print_link as Shape. rewrite Link in Layout,Shape.
  cbn zeta in Shape. destruct (PTree.get _Actor (genv_cenv (globalenv program))) as [co|] eqn:Found; [|contradiction].
  rename Shape into Member.
  unfold actor_at. eapply eval_Elvalue with (loc:=cfg) (ofs:=actor_ofs i) (bf:=Full); [|now apply deref_loc_reference].
  rewrite <- (Ptrofs.add_zero (actor_ofs i)).
  eapply eval_Efield_struct with (ofs:=actor_ofs i) (delta:=0) (co:=co); [|reflexivity|exact Found|exact Member].
  eapply eval_Elvalue with (loc:=cfg) (ofs:=actor_ofs i) (bf:=Full); [apply eval_Ederef|now apply deref_loc_copy].
  unfold MainReapReport.actor_layout in Layout.
  destruct (PTree.get _Config (genv_cenv (globalenv program))) as [conf|] eqn:Lookup; [|contradiction].
  destruct Layout as (Field & Size).
  eapply eval_Ebinop with (v1 := Vptr cfg (Ptrofs.repr 40)) (v2 := counter i).
  - eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr 40) (bf := Full).
    + change (Ptrofs.repr 40) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 40)).
      eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 40) (co := conf);
        [|reflexivity | exact Lookup | exact Field].
      eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Ederef,eval_Etempvar. exact Config.
      * apply deref_loc_copy. reflexivity.
    + apply deref_loc_reference. reflexivity.
  - apply eval_Etempvar. exact Index.
  - change (Some (Vptr cfg (Ptrofs.add (Ptrofs.repr 40)
       (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) (Tstruct _Actor noattr))) (Ptrofs.of_int64 (Int64.repr i))))) =
       Some (Vptr cfg (Ptrofs.repr (40 + 20 * i)))).
    unfold MainReapReport.t_actor in Size. unfold Ptrofs.of_int64. rewrite Size, Int64.unsigned_repr by rep_lia.
    now rewrite ptrofs_mul_repr, ptrofs_add_repr.
Qed.

Theorem worker_vararg program pid parent errno k ve te ep err slot ofs stream fmt cfg i :
  let detail := Vptr slot ofs in
  ProgramLink.linked = Some program -> 0 <= i < 32 ->
  PTree.get _config te = Some (ptr cfg) -> PTree.get _i te = Some (counter i) ->
  PTree.get _fprintf ve = None -> PTree.get (main_rename ___stringlit_13) ve = None ->
  Genv.find_symbol (globalenv program) (main_rename ___stringlit_13) = Some fmt ->
  identity_reply (globalenv program) pid parent errno
    (print_site k ve te ep err detail stream)
    (worker_print stream (ptr fmt) (actor_at cfg i) detail (printed_cont k ve te ep err detail stream)).
Proof.
  intros detail Link Range Config Index Local Free Symbol.
  pose proof ProductionReportSites.linked_sites as Sites. rewrite Link in Sites.
  assert (Move : forall step w p m, reduce step (globalenv program) pid p w
    (print_site k ve te ep err detail stream m) CStep (Running
      (worker_print stream (ptr fmt) (actor_at cfg i) detail (printed_cont k ve te ep err detail stream) m)) w).
  { intros step w p m.
    destruct (ProductionMainSignal.linked_function_value program ve (print_temps te ep err detail stream) m _fprintf
      [tptr (Tstruct __IO_FILE noattr);tptr tuchar] tint fprintf_cc _ Local (proj1 Sites)) as (fn & Expr & Find).
    eapply ReduceVararg with (ptr:=ptr fn) (fixed:=[tptr (Tstruct __IO_FILE noattr);tptr tuchar])
      (rty:=tint) (cc:=fprintf_cc); [reflexivity|reflexivity|change (2 < 4)%nat; lia|exact Expr|exact Find|].
    eapply eval_Econs with (v1:=ptr stream); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1:=ptr fmt); [|reflexivity|].
    { eapply eval_Elvalue with (loc:=fmt) (ofs:=Ptrofs.zero) (bf:=Full);
        [apply eval_Evar_global; [exact Free|exact Symbol]|now apply deref_loc_reference]. }
    eapply eval_Econs with (v1:=actor_at cfg i); [eapply worker_name_arg; [exact Link|exact Range|
        unfold print_temps,reason_temps,failed_temps,fork_temps; repeat rewrite PTree.gso by discriminate;exact Config|
        unfold print_temps,reason_temps,failed_temps,fork_temps; repeat rewrite PTree.gso by discriminate;exact Index]|reflexivity|].
    eapply eval_Econs with (v1:=detail); [apply eval_Etempvar;unfold print_temps;rewrite PTree.gso by discriminate;apply PTree.gss|reflexivity|constructor]. }
  split; [intro;split;reflexivity|]. split; [intro;split;reflexivity|]. split; [intro;exact I|].
  split; [intros;apply Move|]. intros w archived fresh op l w' Actual.
  eapply ProductionSingleRoot.linux_local_c_reduction_forced; [|apply Move|exact Actual];exact I.
Qed.
