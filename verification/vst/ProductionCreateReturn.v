From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionMainInitialize ProductionStartupFrame ProductionDeniedReply IpcFailureReturn.
From SemFlow Require ConfigOwned IpcCreateEntry IpcCreateReturn ProcessLinuxFile ProductionDiagnostics ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma stack_load_before_free ranges m out chunk b pos v :
  Mem.free_list m ranges = Some out -> Mem.load chunk out b pos = Some v -> Mem.load chunk m b pos = Some v.
Proof.
  revert m. induction ranges as [|[[a lo] hi] rest IH]; intros m Free Load; cbn [Mem.free_list] in Free.
  - now injection Free as ->.
  - destruct (Mem.free m a lo hi) as [mid|] eqn:Step; [|discriminate Free].
    eapply Mem.load_free_2; [exact Step|exact (IH _ Free Load)].
Qed.

Definition error_return call run ep n k view sem (F : mpred) :=
  exists j w jm, (n <= j)%nat /\ attached_root call w (at_state run j) /\
    root_alone call ep (Returnstate (Vint Int.mone) (call_cont k) (m_dry jm)) w /\
    mapping w = Some view /\ semaphore_set w = sem /\ import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
    F (m_phi jm) /\ (exists err, Mem.loadv Mint32 (m_dry jm) ep = Some (Vint err)) /\
    attached_resources (at_state run n) (at_state run j) /\ root_moves call run n j.

Theorem fair_create_stack_release points program call run eb eo n w st k te jm values arg view err F :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) -> root_alone call ep st w ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  values <> shared_block view -> arg <> shared_block view ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) st (returning_error k values arg te (m_dry jm)) ->
  Mem.load Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) = Some (Vint err) ->
  (ConfigOwned.owned (IpcCreateReturn.stack_slots values arg) * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  error_return call run ep n k view (semaphore_set w) (errno_bytes eb eo * F)%logic.
Proof.
  intros ep Link Exec Fair At Alone Map Sync V A Path Load Frame.
  set (root := process None ep (Running st)).
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  destruct (release_create_stack _ _ _ _ _ _ _ _ _ _ _ _ Link Present eq_refl Map Sync V A Path Frame)
    as (after & ready & Steps & End & Mapped & Sem & Refreshed & Kept & Free).
  destruct (fair_attached_root_follows_c_steps points program call run ep st w after n Link Exec Fair
    (stock_c_steps_are_linux_c_steps _ _ _ _ Steps) At Alone) as (j & target & Later & Here & Only & Resources & Moves).
  pose proof (proj2 (Mem.load_valid_access _ _ _ _ _ Load)) as Align.
  destruct (Mem.valid_access_load _ _ _ _ (Mem.valid_access_implies _ _ _ _ Writable Readable
    (errno_bytes_access _ _ _ _ Align Kept) ltac:(constructor))) as (value & Read).
  pose proof (stack_load_before_free _ _ _ _ _ _ _ Free Read) as Original.
  rewrite Load in Original. injection Original as <-.
  exists j,after,ready. exact (conj Later (conj Here (conj (root_alone_at _ _ _ _ _ Only End)
    (conj Mapped (conj Sem (conj Refreshed (conj Kept (conj (ex_intro _ err Read) (conj Resources Moves))))))))).
Qed.

Theorem semget_failure_returns points program call run eb eo n w k values arg cap jm view F :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  denied_request points program call run (Vptr eb eo) n w (IpcCreateEntry.waiting_for_semget k values arg cap (m_dry jm)) ->
  mapping w = Some view -> semaphore_set w = None -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  eb <> shared_block view -> values <> shared_block view -> arg <> shared_block view ->
  (IpcCreateEntry.stack_cells values arg * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  attached_resources (at_state run n) (at_state run (S n)) /\
  error_return call run (Vptr eb eo) (S n) k view None (errno_bytes eb eo * F)%logic.
Proof.
  intros Link Exec Fair Denied Map Empty Sync Private V A Owned.
  set (slots := ConfigOwned.owned (IpcCreateReturn.stack_slots values arg)).
  assert (Frame : (errno_bytes eb eo * (slots * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. sep_apply (unused_create_stack values arg). unfold slots. cancel. }
  destruct (denied_call_reply points program call run eb eo n w _ _ _ _ _ _ jm view _ Denied Map Sync Private Frame)
    as (after & ready & err & At & Alone & Mapped & Same & _ & Import & Load & Kept & Resources).
  split; [exact Resources|]. rewrite <- Empty, <- Same.
  eapply (fair_create_stack_release points program call run eb eo (S n) after _ (Kseq IpcCreateEntry.setup_after_semget k)
    (IpcCreateEntry.semget_temps cap Int.mone) ready values arg view (Int.repr err) F Link Exec Fair At Alone Mapped Import V A
    (semget_error_guard _ _ _ _ _ _) Load).
  eapply WritevMemory.use_derives; [|exact Kept]. unfold slots. cancel.
Qed.
