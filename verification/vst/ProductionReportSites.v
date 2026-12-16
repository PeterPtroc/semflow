From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionMainLiterals ProductionLiteralReply ProductionDiagnostics.
From SemFlow Require ClightLocal ClightStackInit MainInput MainMmap ProductionMainSignal ProductionOutputFile
  ProductionOutputGuard ProductionReadStat ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Notation code := ProductionOutputGuard.output_code.
Local Ltac advance proof := eapply next; [proof|].
Local Ltac sequence := advance ltac:(apply ClightLocal.step_seq).
Local Ltac skip_sequence := advance ltac:(apply ClightLocal.step_skip_seq).
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition error_site id len := Scall None (Evar _perror (Tfunction [MainInput.path_type] tvoid cc_default))
  [Evar (MainMmap.main_rename id) (tarray tuchar len)].
Definition file_ptr := tptr (Tstruct __IO_FILE noattr).
Definition print_site temp id len := Ssequence (Sset temp (Evar _stderr file_ptr))
  (Scall None (Evar _fprintf (Tfunction [file_ptr; tptr tuchar] tint fprintf_cc))
    [Etempvar temp file_ptr; Evar (MainMmap.main_rename id) (tarray tuchar len)]).
Definition bad_close_test := Sifthenelse (ProductionMainOutput.failed_fd _t'5) (error_site ___stringlit_8 13) Sskip.
Definition bad_return := Sreturn (Some ProductionMainOutput.minus_one).
Definition close_k slot te k := Kcall (Some _t'5) code (output_env slot) te (Kseq bad_close_test (Kseq bad_return k)).
Definition report_k slot te k := Kcall None code (output_env slot) te (output_after_stat k).
Definition close_fn : Clight.fundef := External (EF_external "close"%string
  (mksignature [AST.Xint] AST.Xint cc_default)) [tint] tint cc_default.
Local Lemma linked_sites : match ProgramLink.linked with Some p =>
  PTree.get _fprintf (prog_defmap p) = Some (Gfun fprintf_fn) /\ PTree.get _close (prog_defmap p) = Some (Gfun close_fn)
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Lemma perror_site_steps program f le te k m id len : ProgramLink.linked = Some program ->
  PTree.get _perror le = None -> PTree.get (MainMmap.main_rename id) le = None ->
  Genv.find_symbol (globalenv program) (MainMmap.main_rename id) = Some (text_block program id) ->
  ClightStackInit.ordinary_steps (globalenv program) (State f (error_site id len) k le te m)
    (Callstate ProductionReadStat.perror_external [text_ptr program id] (Kcall None f le te k) m).
Proof.
  intros Link Local Fn Symbol. destruct ProductionReadStat.generated_read_stat_sites as [_ Sites].
  rewrite Link in Sites. destruct Sites as (_ & _ & Perror).
  destruct (ProductionMainSignal.linked_function_value program le te m _perror [MainInput.path_type] tvoid cc_default _ Local Perror)
    as (b & Function & Callee).
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := ptr b) (tyargs := [MainInput.path_type])
    (tyres := tvoid) (cconv := cc_default); [reflexivity|exact Function| |exact Callee|reflexivity].
  eapply eval_Econs with (v1 := text_ptr program id); [|reflexivity|constructor].
  eapply eval_Elvalue with (loc := text_block program id) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma print_site_steps program f le te k m temp id len cell stream : ProgramLink.linked = Some program ->
  PTree.get _fprintf le = None -> PTree.get _stderr le = None -> PTree.get (MainMmap.main_rename id) le = None ->
  Genv.find_symbol (globalenv program) (MainMmap.main_rename id) = Some (text_block program id) ->
  Genv.find_symbol (globalenv program) _stderr = Some cell -> Mem.load Mptr m cell 0 = Some (ptr stream) ->
  ClightStackInit.ordinary_steps (globalenv program) (State f (print_site temp id len) k le te m)
    (literal_request stream (text_ptr program id) (Kcall None f le (PTree.set temp (ptr stream) te) k) m).
Proof.
  intros Link Local Global Fn Symbol Stderr Load. pose proof linked_sites as Sites. rewrite Link in Sites.
  destruct (ProductionMainSignal.linked_function_value program le (PTree.set temp (ptr stream) te) m _fprintf
    [file_ptr;tptr tuchar] tint fprintf_cc _ Local (proj1 Sites)) as (b & Function & Callee).
  sequence. advance ltac:(apply ClightLocal.step_set; eapply eval_Elvalue with (loc := cell) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_global|eapply deref_loc_value; [reflexivity|exact Load]]).
  skip_sequence. eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := ptr b) (tyargs := [file_ptr;tptr tuchar])
    (tyres := tint) (cconv := fprintf_cc); [reflexivity|exact Function| |exact Callee|reflexivity].
  eapply eval_Econs with (v1 := ptr stream); [apply eval_Etempvar, PTree.gss|reflexivity|].
  eapply eval_Econs with (v1 := text_ptr program id); [|reflexivity|constructor].
  eapply eval_Elvalue with (loc := text_block program id) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma report_reaches_close program slot te k ret m fd : ProgramLink.linked = Some program -> PTree.get _fd te = Some (Vint fd) ->
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate ret (report_k slot te k) m)
    (ProductionOutputFile.close_request fd (close_k slot te k) m).
Proof.
  intros Link Fd. pose proof linked_sites as Sites. rewrite Link in Sites.
  destruct (ProductionMainSignal.linked_function_value program (output_env slot) te m _close [tint] tint cc_default _
    eq_refl (proj2 Sites)) as (b & Function & Callee).
  advance ltac:(apply ClightLocal.step_returnstate). skip_sequence. sequence. sequence.
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := ptr b) (tyargs := [tint])
    (tyres := tint) (cconv := cc_default); [reflexivity|exact Function| |exact Callee|reflexivity].
  eapply eval_Econs with (v1 := Vint fd); [apply eval_Etempvar; exact Fd|reflexivity|constructor].
Qed.
