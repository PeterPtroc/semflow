From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionOpenChoice ProductionFailureOpen ProductionOutputMemory ProductionConfigImage.
From SemFlow Require ProductionDiagnostics ProductionFileOpen ProductionOutputGuard ProgramLink.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition output_pending program call run ep ready n slot fd m finish :=
  (n < finish)%nat /\ output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
  0 <= Int.signed fd /\ Mem.range_perm m slot 0 128 Cur Freeable /\
  (exists allocated, Mem.alloc ready 0 128 = (allocated,slot) /\ stat_effect ep slot allocated m) /\
  output_diagnostics program run ep m /\
  disk_input (at_state run finish) = disk_input (at_state run n) /\
  disk_output (at_state run finish) = Some (match disk_output (at_state run n) with Some bytes => bytes | None => nil end) /\
  libc (at_state run finish) = libc (at_state run n) /\
  sigchld_configured (at_state run finish) = sigchld_configured (at_state run n) /\ output_window run finish.

Definition dispatch_at call run ep k slot fd m finish target :=
  exists temps, output_root call ep (State ProductionOutputGuard.output_code target (output_after_stat k)
    (output_env slot) temps m) (at_state run finish) /\ PTree.get _fd temps = Some (Vint fd).

Definition guard_failure target := target = ProductionMainOutput.stat_error \/
  target = ProductionOutputGuard.nonregular_output \/ target = ProductionOutputGuard.alias_output.

Theorem fair_stat_choice points program call conf records run ep le regs ready info n path ofs k :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  output_at_stat call run ep k ready info path ofs n ->
  exists slot fd m finish target,
    output_pending program call run ep ready n slot fd m finish /\ dispatch_at call run ep k slot fd m finish target /\
    (guard_failure target \/ (target = ProductionOutputGuard.truncate_output /\
      ProductionOutputGuard.regular_mode (mode_bits (output_attributes call)) = true /\ aliased_paths call = false)).
Proof.
  intros Link Exec Fair Context (j & slot & te & fd & allocated & after & Later & At & Handle & Nonnegative & Path & Input &
    Alloc & Effect & Open & Disk & Output & Libc & Signal & Window).
  destruct (signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context) as (Diag & Outside & Stat & Closed).
  pose proof (Mem.fresh_block_alloc _ _ _ _ _ Alloc) as Fresh.
  assert (SlotOutside : ProductionFileOpen.outside_errno ep slot).
  { intros pos Err. exact (Fresh (error_block_live _ _ (proj1 (proj2 Diag)) _ _ Err)). }
  assert (Apart : slot <> info).
  { intros ->. apply Fresh. pose proof (Mem.load_valid_access _ _ _ _ _ (proj1 Stat)) as Access.
    exact (Mem.perm_valid_block ready info 0 Cur Readable (proj1 Access 0 ltac:(cbn; lia))). }
  pose proof (ProductionFileOpen.input_memory_frame_trans _ _ _ _ _ (allocation_frame ep _ _ _ Alloc) Open) as Before.
  assert (StatInfo : ProductionOutputGuard.stat_loads after info (input_attributes call)).
  { eapply ProductionMainOutput.stat_loads_unchanged; [exact (proj1 Before)| |exact Stat]. intros z. split; [exact Outside|tauto]. }
  assert (Writable : Mem.range_perm after slot 0 128 Cur Freeable).
  { intros z Range. apply (proj1 (proj2 Open)). eapply Mem.perm_alloc_2; eassumption. }
  assert (InputReg : PTree.get _input_info (opened_output_regs te fd) = Some (Vptr info Ptrofs.zero)).
  { unfold opened_output_regs. now repeat rewrite PTree.gso by discriminate. }
  destruct (fair_output_stat_dispatch points program call run ep fd slot info (output_env slot) (opened_output_regs te fd)
    k after j Link Exec Fair At ltac:(now rewrite Libc) Handle Writable SlotOutside Outside Apart eq_refl InputReg (PTree.gss _ _ _) StatInfo)
    as (i & finish & reply & m & temps & target & Start & End & Event & Choice & Fd & Frame & Access & Memory & Outcome).
  exists slot,fd,m,finish,target. split.
  - destruct Frame as (In & Out & L & Acq & D & Sg & _). unfold output_pending. rewrite In,Out,L,D,Sg.
    split; [lia|]. refine (conj Handle (conj Nonnegative (conj _ (conj _ (conj _ (conj Disk (conj Output (conj Libc (conj Signal _))))))))).
    + intros z Range. exact (proj1 (proj2 Memory) _ _ _ (Writable _ Range)).
    + exists allocated. split; [exact Alloc|]. split; [exact (eq_trans (proj1 Access) (proj1 Effect))|].
      split; [exact (image_join _ _ _ (proj1 (proj2 Effect)) (proj1 (proj2 Access)))|].
      eapply Mem.unchanged_on_trans; [|exact (proj2 (proj2 Access))].
      eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 Effect))|]. tauto.
    + eapply diagnostic_frame with (writes := eq slot); [exact Diag| |intros b <-; exact Fresh].
      eapply ProductionFileOpen.input_memory_frame_trans; [|exact Memory].
      eapply ProductionFileOpen.input_memory_frame_weaken; [|exact Before]. tauto.
    + destruct Window as (o & Earlier & Limit & Raised & Same & Rest). exists o. split; [lia|].
      exact (conj Limit (conj Raised (conj (eq_trans Acq Same) Rest))).
  - split; [exists temps; exact (conj Choice Fd)|].
    destruct Outcome as [(Error & _)|(Guard & _)]; [left; left; exact Error|].
    destruct (ProductionOutputGuard.regular_mode (mode_bits (output_attributes call))) eqn:Regular.
    + destruct (ProductionOutputGuard.same_inode (output_attributes call) (input_attributes call)) eqn:Alias.
      * left. right. right. unfold ProductionOutputGuard.output_choice in Guard. now rewrite Regular,Alias in Guard.
      * right. split; [unfold ProductionOutputGuard.output_choice in Guard; now rewrite Regular,Alias in Guard|].
        split; [reflexivity|]. exact (proj2 (output_identity_allows_truncate call ltac:(unfold ProductionOutputGuard.output_choice; now rewrite Regular,Alias))).
    + left. right. left. unfold ProductionOutputGuard.output_choice in Guard. now rewrite Regular in Guard.
Qed.
