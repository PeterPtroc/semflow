From Coq Require Import Lia List Relation_Operators ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput.
From SemFlow Require ClightLocal ClightStackInit MainInput ProductionDiagnosticFrame ProductionDiagnostics
  ProductionMainSignal ProductionOutputGuard ProductionReadStat ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Notation code := ProductionOutputGuard.output_code.
Local Ltac advance proof := eapply next; [proof|].
Local Ltac sequence := advance ltac:(apply ClightLocal.step_seq).
Local Ltac skip_sequence := advance ltac:(apply ClightLocal.step_skip_seq).

Definition error_cont slot te k := Kcall None code (output_env slot) (opened_output_regs te Int.mone)
  (Kseq (Sreturn (Some ProductionMainOutput.minus_one))
    (Kseq (Ssequence (Ssequence ProductionMainOutput.stat_call ProductionMainOutput.check_stat)
      ProductionOutputGuard.after_stat) k)).

Lemma open_failed_report program slot te k m path ofs :
  ProgramLink.linked = Some program -> PTree.get _path te = Some (Vptr path ofs) ->
  ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate (Vint Int.mone) (open_cont (output_env slot) te k) m)
    (Callstate ProductionReadStat.perror_external [Vptr path ofs] (error_cont slot te k) m).
Proof.
  intros Linked Path. destruct (ProductionMainOutput.linked_output_stat_sites _ Linked) as [Site _].
  destruct ProductionReadStat.generated_read_stat_sites as [_ Sites].
  rewrite Linked in Sites. destruct Sites as (_ & _ & Perror).
  destruct (ProductionMainSignal.linked_function_value program (output_env slot) (opened_output_regs te Int.mone) m
    _perror [MainInput.path_type] tvoid cc_default _ eq_refl Perror) as (b & Function & Callee).
  unfold open_cont. advance ltac:(apply ClightLocal.step_returnstate).
  skip_sequence. unfold ProductionMainOutput.save_open_fd.
  advance ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone); apply eval_Etempvar, PTree.gss).
  skip_sequence. rewrite Site. sequence. unfold ProductionMainOutput.check_open.
  advance ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq Int.mone Int.mone)) (b := true);
    [apply ProductionMainOutput.eval_failed_fd, PTree.gss|reflexivity]).
  sequence. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := [MainInput.path_type]) (tyres := tvoid) (cconv := cc_default).
  - reflexivity.
  - exact Function.
  - eapply eval_Econs with (v1 := Vptr path ofs); [apply eval_Etempvar|reflexivity|constructor].
    cbn [set_opttemp]. rewrite !PTree.gso by discriminate. exact Path.
  - exact Callee.
  - reflexivity.
Qed.

Lemma open_failed_return program slot te k m :
  ProgramLink.linked = Some program -> is_call_cont k -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists after, ClightStackInit.ordinary_steps (globalenv program)
    (Returnstate Vundef (error_cont slot te k) m) (Returnstate (Vint Int.mone) k after) /\
    Mem.free m slot 0 128 = Some after /\ Mem.unchanged_on (fun b _ => b <> slot) m after.
Proof.
  intros Linked Call Perm.
  destruct (Mem.range_perm_free m slot 0 128 Perm) as (after & Freed).
  assert (Stack : blocks_of_env (globalenv program) (output_env slot) = [(slot, 0, 128)]).
  { change ([(slot, 0, @Ctypes.sizeof (globalenv program) MainInput.t_stat)] = [(slot, 0, 128)]).
    now rewrite (ProductionReadStat.private_input_stat_size _ Linked). }
  exists after. split.
  - unfold error_cont. advance ltac:(apply ClightLocal.step_returnstate). skip_sequence.
    eapply next with (y := Returnstate (Vint Int.mone) (call_cont (Kseq (Ssequence (Ssequence ProductionMainOutput.stat_call ProductionMainOutput.check_stat) ProductionOutputGuard.after_stat) k)) after).
    + eapply ClightLocal.step_return_1 with (v := Vint Int.mone).
      * eapply eval_Eunop with (v1 := Vint Int.one); [constructor|reflexivity].
      * reflexivity.
      * rewrite Stack. cbn [Mem.free_list]. now rewrite Freed.
    + destruct k; try contradiction; apply done.
  - split; [exact Freed|]. eapply Mem.free_unchanged_on; [exact Freed|]. intros ofs Range Apart. exact (Apart eq_refl).
Qed.

From SemFlow Require ProductionFileOpen ProductionLibc.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem fair_failed_open points program call run ep slot te k m path ofs old n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  single_root call ep (Returnstate (Vint Int.mone) (open_cont (output_env slot) te k) m) (at_state run n) ->
  output_handle (at_state run n) = None -> PTree.get _path te = Some (Vptr path ofs) ->
  c_string_at m (Vptr path ofs) (output_path call) -> Mem.loadv Mint32 m ep = Some (Vint old) ->
  (exists b pos, ep = Vptr b pos /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned pos) Writable) ->
  is_call_cont k -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists j reported after, (n < j)%nat /\ single_root call ep (Returnstate (Vint Int.mone) k after) (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = input_stream (libc (at_state run n)) /\
    allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    output_handle (at_state run j) = None /\ errno_effect ep m reported /\ Mem.free reported slot 0 128 = Some after /\
    Mem.unchanged_on (fun b _ => b <> slot) reported after.
Proof.
  intros Link Exec Fair Root Handle Path Text Loaded Writable Call Perm.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair
    (open_failed_report program slot te k m path ofs Link Path) n Root) as (i & Time & At & First).
  pose proof (execution_argument_strings_fit _ _ _ _ Exec (output_path call) ltac:(now right; right; left)) as Size.
  pose proof (ProductionReadStat.representable_path_supplies_perror_label _ _ _ Text Size) as Label.
  destruct (ProductionReadStat.fair_single_root_perror_returns _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair At
    (ProductionDiagnosticFrame.reachable_report_ready _ _ _ _ (execution_reaches_states _ _ _ _ Exec i))
    Label Loaded Writable)
    as (r & reported & error & log & attempt & emitted & Later & _ & Returned & Update & Second & Log & Errno).
  pose proof (ProductionMainOutput.errno_preserves_access _ _ _ _ Errno) as Effect.
  pose proof (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Errno) as Frame.
  assert (Range : Mem.range_perm reported slot 0 128 Cur Freeable).
  { intros i' B. exact (proj1 (proj2 Frame) slot i' Freeable (Perm i' B)). }
  destruct (open_failed_return program slot te k reported Link Call Range) as (after & PathBack & Freed & Private).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair PathBack (S r) Returned)
    as (j & End & Result & In' & Out' & Libc' & Acq' & Handle' & _).
  destruct (single_root_resources_trans _ _ _ First Second) as (In & Out & Libc & Acq & OutHandle & _).
  exists j,reported,after. split; [lia|]. split; [exact Result|].
  rewrite In',Out',Libc',Acq',Handle',Update.
  cbn [ProductionLibc.update_libc disk_input disk_output libc input_stream allocations acquired_resources output_handle].
  rewrite In,Out,Libc,Acq,OutHandle,Handle. do 6 (split; [reflexivity|]). exact (conj Effect (conj Freed Private)).
Qed.
