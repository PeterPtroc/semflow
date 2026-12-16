From Coq Require Import List ZArith Strings.String.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Globalenvs Integers Maps Memory Values.
From SemFlow Require Import MainClight.
From SemFlow Require ClightLocal MainClose MainMmap MainSharedInit MmapGuard ProcessCore ProgramLink SharedInit.

Import ListNotations.
Local Open Scope Z_scope.

Definition mmap_types := [tptr tvoid; tulong; tint; tint; tint; tlong].
Definition mmap_decl := Tfunction mmap_types (tptr tvoid) cc_default.
Definition mmap_signature := mksignature [Xptr; Xlong; Xint; Xint; Xint; Xlong] Xptr cc_default.
Definition mmap_external : Clight.fundef := External (EF_external "mmap" mmap_signature) mmap_types (tptr tvoid) cc_default.
Definition mmap_operands :=
  [Ecast (Econst_int Int.zero tint) (tptr tvoid);
   Esizeof MainClose.t_shared tulong;
   Ebinop Oor (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 2) tint) tint;
   Ebinop Oor (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 32) tint) tint;
   Eunop Oneg (Econst_int Int.one tint) tint;
   Econst_int Int.zero tint].
Definition map_call := Scall (Some _t'6) (Evar _mmap mmap_decl) mmap_operands.

Theorem linked_main_mmap_request :
  match ProgramLink.linked with
  | Some program =>
    MainMmap.after_mmap (fn_body MainMmap.linked_main) =
      Some (map_call, MainMmap.save_reply, MainMmap.check_mapping, MainMmap.after_check) /\
    match Genv.find_symbol (globalenv program) _mmap with
    | Some b => Genv.find_funct_ptr (globalenv program) b = Some mmap_external
    | None => False
    end
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Definition mmap_length := Ptrofs.to_int64 (Ptrofs.repr SharedInit.shared_size).
Theorem mmap_argument_size : Int64.unsigned mmap_length = SharedInit.shared_size.
Proof. vm_compute. reflexivity. Qed.

Definition mmap_values := [Vnullptr; Vlong mmap_length; ProcessCore.int_arg 3; ProcessCore.int_arg 33;
  ProcessCore.int_arg (-1); Vlong Int64.zero].

Local Lemma mmap_operand_values (ge : genv) le te m :
  @Ctypes.sizeof ge MainClose.t_shared = SharedInit.shared_size ->
  eval_exprlist ge le te m mmap_operands mmap_types mmap_values.
Proof.
  intro Size. unfold mmap_operands, mmap_types, mmap_values.
  eapply eval_Econs with (v1 := Vnullptr).
  - eapply eval_Ecast with (v1 := Vint Int.zero); constructor || reflexivity.
  - reflexivity.
  - eapply eval_Econs with (v1 := Vlong mmap_length).
    + unfold mmap_length. rewrite <- Size. apply eval_Esizeof.
    + reflexivity.
    + eapply eval_Econs with (v1 := ProcessCore.int_arg 3).
      * eapply eval_Ebinop with (v1 := Vint (Int.repr 1)) (v2 := Vint (Int.repr 2)); constructor || reflexivity.
      * reflexivity.
      * eapply eval_Econs with (v1 := ProcessCore.int_arg 33).
        -- eapply eval_Ebinop with (v1 := Vint (Int.repr 1)) (v2 := Vint (Int.repr 32)); constructor || reflexivity.
        -- reflexivity.
        -- eapply eval_Econs with (v1 := ProcessCore.int_arg (-1)).
           ++ eapply eval_Eunop with (v1 := Vint Int.one); constructor || reflexivity.
           ++ reflexivity.
           ++ eapply eval_Econs with (v1 := Vint Int.zero); constructor || reflexivity.
Qed.

Definition mmap_tail k := Kseq MainMmap.save_reply (Kseq (Ssequence MainMmap.check_mapping MainMmap.after_check) k).
Definition at_mmap_call k le te m := State MainMmap.linked_main map_call (mmap_tail k) le te m.
Definition waiting_for_mmap k le te m :=
  Callstate mmap_external mmap_values (Kcall (Some _t'6) MainMmap.linked_main le te (mmap_tail k)) m.

Theorem main_mmap_call_enters_kernel program k le te m :
  ProgramLink.linked = Some program -> PTree.get _mmap le = None ->
  ClightLocal.ordinary_step (globalenv program) (at_mmap_call k le te m) (waiting_for_mmap k le te m).
Proof.
  intros Linked Global.
  pose proof linked_main_mmap_request as Request. rewrite Linked in Request. destruct Request as (_ & External).
  destruct (Genv.find_symbol (globalenv program) _mmap) as [b |] eqn:Symbol; [|contradiction].
  pose proof MainSharedInit.linked_main_shared_init as Layout. rewrite Linked in Layout.
  destruct Layout as (_ & _ & Size).
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := mmap_types)
    (tyres := tptr tvoid) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + apply deref_loc_reference. reflexivity.
  - exact (mmap_operand_values (globalenv program) le te m Size).
  - cbn [Genv.find_funct].
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact External | congruence].
  - reflexivity.
Qed.

(* The kernel reply keeps the Clight call continuation, including the
   caller's locals and the statements checked by linked_main_mmap_request. *)
Theorem main_mmap_return_continuation w w' pid p k le te m shared size :
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped shared size) w' ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (waiting_for_mmap k le te m) ->
  exists dry,
    PTree.get pid (ProcessCore.processes w') = Some (ProcessCore.process (ProcessCore.parent_pid p)
       (ProcessCore.errno_cell p)
       (ProcessCore.Running (MainMmap.mmap_replied k le te dry (Vptr shared Ptrofs.zero)))).
Proof.
  intros (program & Linked & Schedule) Present Live.
  inversion Schedule as [before reduced self proc original synchronized event next region Found Active Imported Reduced Exported]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = waiting_for_mmap k le te m) as -> by congruence.
  cbn [ProcessCore.with_mem waiting_for_mmap] in Reduced.
  inversion Reduced; subst.
  eexists. apply PTree.gss.
Qed.

Theorem main_mmap_failed_return w w' pid p k le te m :
  ProcessCore.clight_production_fragment w pid ProcessCore.MappingFailed w' ->
  ProcessCore.mapping w = None -> PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (waiting_for_mmap k le te m) ->
  exists dry err,
    ProcessCore.set_errno p m err = Some dry /\ ProcessCore.mapping w' = None /\
    PTree.get pid (ProcessCore.processes w') = Some (ProcessCore.process (ProcessCore.parent_pid p)
       (ProcessCore.errno_cell p)
       (ProcessCore.Running (MainMmap.mmap_replied k le te dry MmapGuard.map_failed_value))).
Proof.
  intros (program & Linked & Schedule) Map Present Live.
  inversion Schedule as [before reduced self proc original synchronized event next region Found Active Imported Reduced Exported]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = waiting_for_mmap k le te m) as -> by congruence.
  cbn [ProcessCore.state_mem waiting_for_mmap] in Imported.
  rewrite Map in Imported. cbn [ProcessCore.import_shared] in Imported. injection Imported as <-.
  cbn [ProcessCore.with_mem waiting_for_mmap] in Reduced.
  inversion Reduced; subst.
  cbn [ProcessCore.reconcile ProcessCore.state_mem] in Exported.
  rewrite Map in Exported. cbn [ProcessCore.export_shared] in Exported. injection Exported as <-.
  do 2 eexists. split; [eassumption |]. split; [reflexivity | apply PTree.gss].
Qed.
