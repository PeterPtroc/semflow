From Coq Require Import Lia List ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput.
From SemFlow Require MainInput ProductionDiagnostics ProductionFailedOpen ProductionMainMap ProductionFileOpen
  ProductionMainRead ProductionMainSignal ProductionOutputFile ProductionOutputGuard ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma written_errno_access ep m err m' :
  Mem.storev Mint32 m ep (int_arg err) = Some m' ->
  Mem.loadv Mint32 m' ep = Some (int_arg err) /\
  (exists b pos, ep = Vptr b pos /\ Mem.valid_access m' Mint32 b (Ptrofs.unsigned pos) Writable).
Proof.
  destruct ep as [| | | | |b pos]; cbn [Mem.storev Mem.loadv]; intro Store; try discriminate Store.
  split; [now rewrite (Mem.load_store_same _ _ _ _ _ _ Store)|].
  exists b,pos. split; [reflexivity|]. eapply Mem.store_valid_access_1; [exact Store|].
  eapply Mem.store_valid_access_3; exact Store.
Qed.

Local Lemma open_error_store program s pid ep path k m after effects :
  ProductionOutputFile.output_reply program s pid (process None ep (Running (ProductionOutputFile.open_request path k m)))
    (ProductionOutputFile.open_request path k m) ExternalFailed (Returnstate (Vint Int.mone) k after) effects ->
  exists err, Mem.storev Mint32 m ep (int_arg err) = Some after.
Proof.
  inversion 1; subst; try discriminate.
  match goal with H : set_errno _ _ ?e = _ |- _ => exists e; exact H end.
Qed.

Definition output_rejected call run ep k m n :=
  exists j after, (n < j)%nat /\ single_root call ep (Returnstate (Vint Int.mone) k after) (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = None /\ allocations (libc (at_state run j)) = allocations (libc (at_state run n)) /\
    output_handle (at_state run j) = None /\ Mem.unchanged_on (outside_errno_bytes ep) m after /\
    (forall b pos kind, PMap.get b (Mem.mem_access after) pos kind = PMap.get b (Mem.mem_access m) pos kind).

Definition output_window run finish := exists opened,
  (opened < finish)%nat /\ (file_handle_count (acquired_resources (at_state run opened)) <= 1)%nat /\
  file_handle_count (acquired_resources (at_state run (S opened))) = S (file_handle_count (acquired_resources (at_state run opened))) /\
  acquired_resources (at_state run finish) = acquired_resources (at_state run (S opened)) /\
  active_output (at_state run (S opened)) = None /\ output_handle (at_state run (S opened)) <> None /\
  exists call ep path k m, single_root call ep (ProductionOutputFile.open_request path k m) (at_state run opened).

Definition output_at_stat call run ep k m info path ofs n :=
  exists j slot te fd allocated after, (n < j)%nat /\
    output_root call ep (ProductionFileOpen.fstat_input fd (Vptr slot Ptrofs.zero)
      (output_stat_cont (output_env slot) (opened_output_regs te fd) k) after) (at_state run j) /\
    output_handle (at_state run j) = Some (output_descriptor (root_pid call) fd) /\ 0 <= Int.signed fd /\
    PTree.get _path te = Some (Vptr path ofs) /\ PTree.get _input_info te = Some (Vptr info Ptrofs.zero) /\
    Mem.alloc m 0 128 = (allocated,slot) /\ errno_effect ep allocated after /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) allocated after /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = Some (match disk_output (at_state run n) with Some bytes => bytes | None => [] end) /\
    libc (at_state run j) = libc (at_state run n) /\ sigchld_configured (at_state run j) = sigchld_configured (at_state run n) /\
    output_window run j.

Theorem fair_output_choice points program call run ep le te table offset path ofs info m n :
  let k := main_output_cont le (PTree.set _t'29 (Vptr path ofs) te) in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  single_root call ep (ProductionMainSignal.main_after_signal le te m) (at_state run n) ->
  (forall id, option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  ProductionMainRead.output_argument_at call te table offset path ofs m -> (forall pos, ep <> Vptr path pos) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  output_rejected call run ep k m n \/ output_at_stat call run ep k m info path ofs n.
Proof.
  intros k Link Exec Fair Root Layout Info Argument Apart Closed Handle.
  destruct (fair_main_calls_open_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root Layout Info Argument)
    as (f & AfterMain & AtFunction & First).
  destruct (fair_open_output_requests_open points program call run ep path ofs info k m f Link Exec Fair AtFunction)
    as (o & slot & env & regs & ready & AfterEntry & AtOpen & Second & -> & InputInfo & Path & Alloc).
  destruct (single_root_resources_trans _ _ _ First Second) as (Input & Output & Libc & _ & Handle' & Signal & _).
  assert (Text : c_string_at ready (Vptr path ofs) (output_path call)).
  { eapply ProductionMainRead.output_argument_preserved in Argument; [exact (proj2 (proj2 Argument))|].
    exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Alloc). }
  destruct (fair_output_open_reply points program call run ep _ _ _ _ Link Exec Fair AtOpen
    ltac:(now rewrite Libc) ltac:(now rewrite Handle') Text)
    as (j & code & next & effects & Later & Event & Start & Keep & Reply & Took).
  destruct Keep as (In & Out & L & _ & Closed' & Sig & _).
  destruct (output_open_reply_shape _ _ _ _ _ _ _ _ _ _ Reply) as (fd & m' & -> & Access & Memory & Outcome).
  destruct Outcome as [(-> & Nonnegative & ->) | (-> & -> & ->)].
  - right. pose proof (ProductionMainOutput.open_publishes_descriptor _ _ _ _ fd
      (Returnstate (Vint fd) (open_cont (output_env slot) regs k) m') Start) as Opened.
    rewrite <- Took in Opened.
    pose proof (open_success_requests_stat program (output_env slot) regs k m' slot fd Link eq_refl eq_refl Nonnegative) as Steps.
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps (S j) Opened)
      as (finish & End & At & I & O & B & Resources & D & Sg & _).
    rewrite Took in I,O,B,D,Sg.
    exists finish,slot,regs,fd,ready,m'. split; [lia|].
    refine (conj At (conj D (conj Nonnegative (conj Path (conj InputInfo (conj Alloc (conj Access (conj Memory _)))))))).
    rewrite I,O,B,Sg. cbn [ProductionOutputFile.publish_output ProductionOutputFile.acquire_output
      ProductionOutputFile.input_bytes_after ProductionOutputFile.output_bytes_after disk_input disk_output libc sigchld_configured].
    rewrite In, Out, L, Sig, Input, Output, Libc, Signal. do 4 (split; [reflexivity|]).
    exists j. split; [lia|]. split; [exact (input_phase_file_bound _ (root_input_ledger _ _ _ _ Start))|].
    split.
    + rewrite Took. cbn [ProductionOutputFile.publish_output ProductionOutputFile.acquire_output
        ProductionOutputFile.output_acquisitions acquired_resources]. rewrite file_handle_count_app.
      change (file_handle_count (acquired_resources (at_state run j)) + 1 = S (file_handle_count (acquired_resources (at_state run j))))%nat. lia.
    + split; [exact Resources|]. split; [rewrite Took; reflexivity|]. split; [rewrite Took; intro Impossible; discriminate Impossible|].
      do 5 eexists. exact Start.
  - left. assert (Store : exists err, Mem.storev Mint32 ready ep (int_arg err) = Some m').
    { exact (open_error_store _ _ _ _ _ _ _ _ _ Reply). }
    destruct Store as (err & Store). destruct (written_errno_access _ _ _ _ Store) as (Load & Write).
    assert (Returned : single_root call ep (Returnstate (Vint Int.mone) (open_cont (output_env slot) regs k) m') (at_state run (S j))).
    { rewrite Took. exact (ProductionMainOutput.output_preserves_root _ _ _ _ _ _ Start). }
    assert (Unopened : output_handle (at_state run (S j)) = None).
    { rewrite Took. change (output_handle (at_state run j) = None). now rewrite Closed', Handle'. }
    assert (Label : c_string_at m' (Vptr path ofs) (output_path call)).
    { destruct Text as (NoNul & b & p & Ptr & Bytes). injection Ptr as <- <-. split; [exact NoNul|].
      exists path,ofs. split; [reflexivity|]. eapply Mem.loadbytes_unchanged_on; [exact (proj2 (proj2 Access))| |exact Bytes].
      intros pos Range off Equal. contradiction (Apart off). }
    assert (Perm : Mem.range_perm m' slot 0 128 Cur Freeable).
    { intros pos Bounds. apply (proj1 (proj2 Memory)). eapply Mem.perm_alloc_2; eassumption. }
    destruct (ProductionFailedOpen.fair_failed_open points program call run ep slot regs k m' path ofs (Int.repr err) (S j)
      Link Exec Fair Returned Unopened Path Label Load Write I Perm)
      as (finish & reported & after & End & Final & Input' & Output' & Stream & Ids & _ & FinalHandle & Effect & Freed & Private).
    exists finish,after. split; [lia|]. split; [exact Final|]. rewrite Input', Output', Stream, Ids, Took.
    cbn [ProductionOutputFile.publish_output ProductionOutputFile.unchanged_effects
      ProductionOutputFile.input_bytes_after ProductionOutputFile.output_bytes_after disk_input disk_output libc].
    rewrite In, Out, L, Input, Output, Libc, Closed. do 4 (split; [reflexivity|]). split; [exact FinalHandle|].
    split.
    + eapply Mem.unchanged_on_implies with (P := fun b pos => outside_errno_bytes ep b pos /\ b <> slot).
      * eapply Mem.unchanged_on_trans with (m2 := reported).
        -- eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc|].
           eapply Mem.unchanged_on_implies; [exact (Mem.unchanged_on_trans _ _ _ _ (proj2 (proj2 Access)) (proj2 (proj2 Effect)))|].
           intros b pos [OutSide _] _. exact OutSide.
        -- eapply Mem.unchanged_on_implies; [exact Private|]. intros b pos [_ Other] _. exact Other.
      * intros b pos Outside Live. split; [exact Outside|]. intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc Live).
    + exact (ProductionMainMap.temporary_slot_access _ _ _ _ _ Alloc (eq_trans (proj1 Effect) (proj1 Access)) Freed).
Qed.
