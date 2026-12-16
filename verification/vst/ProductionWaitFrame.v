From SemFlow Require Import ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_lemmas compcert_rmaps res_predicates.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainReapEntry ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionLedger ProductionMemoryFrame ProductionParent ProductionSpawn ProductionStartupFrame ProductionWait.
From SemFlow Require MainWait ProductionComposition ProductionDiagnostics ProgramLink WaitOracle WaitStatus
  WorkerSpawnResources WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma errno_bytes_store jm eb eo v out R :
  (errno_bytes eb eo * R)%logic (m_phi jm) -> Mem.store Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) v = Some out ->
  exists after, m_dry after = out /\ (errno_bytes eb eo * R)%logic (m_phi after).
Proof.
  intros (cell & frame & Joined & Bytes & Own) Store.
  set (P := fun b pos => ~ adr_range (eb, Ptrofs.unsigned eo) 4 (b,pos)).
  assert (Dec : forall b pos, {P b pos} + {~ P b pos}).
  { intros b pos. unfold P. destruct (adr_range_dec (eb,Ptrofs.unsigned eo) 4 (b,pos)); tauto. }
  assert (Same : Mem.unchanged_on P (m_dry jm) out).
  { eapply Mem.store_unchanged_on; [exact Store|]. intros pos Range Outside. apply Outside. now split. }
  assert (Write : forall b pos, ~ P b pos -> writable (b,pos) cell).
  { intros b pos Inside. destruct (adr_range_dec (eb,Ptrofs.unsigned eo) 4 (b,pos)) as [[Eq Range]|Away];
      [|contradiction]. cbn in Eq, Range. subst b.
    pose proof (VALspec_range_bytes_writable _ _ _ _ writable_Ews Bytes (pos - Ptrofs.unsigned eo)
      ltac:(cbn; lia)) as At. unfold adr_add in At. cbn [fst snd] in At.
    now replace (Ptrofs.unsigned eo + (pos - Ptrofs.unsigned eo)) with pos in At by lia. }
  destruct (unchanged_preserves_private_frame P Dec _ _ _ _ Same
    ltac:(intros; now rewrite (Mem.store_access _ _ _ _ _ _ Store)) Joined Write)
    as (after & rest & Dry & _ & _ & Join & _ & Kept & Changed).
  exists after. split; [exact Dry|]. exists rest, frame. refine (conj Join (conj _ Own)).
  intros [b pos]. specialize (Bytes (b,pos)). unfold jam in Bytes |- *. simpl in Bytes |- *.
  destruct (adr_range_dec (eb,Ptrofs.unsigned eo) 4 (b,pos)) as [Inside|Outside].
  - destruct Bytes as (old & rd & At). exists (contents_at out (b,pos)), rd.
    rewrite Changed by (intro Away; exact (Away Inside)). unfold inflate_store. rewrite resource_at_make_rmap, At. reflexivity.
  - now rewrite (Kept _ _ Outside).
Qed.

Definition parent_wait_frame eb eo status (old : val) (R : mpred) :=
  (errno_bytes eb eo * (data_at Tsh tint old (Vptr status Ptrofs.zero) * R))%logic.

Lemma wait_frame_private eb eo status old R b :
  eb <> b -> status <> b -> private_to b R -> private_to b (parent_wait_frame eb eo status old R).
Proof.
  intros E S Other bytes. apply WorkerSpawnResources.sepcon_private; [now apply errno_bytes_private|].
  apply WorkerSpawnResources.sepcon_private; [|apply Other].
  apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact S.
Qed.

Theorem wait_effect_frame children status eb eo jm op reply out old R :
  (parent_wait_frame eb eo status old R * TT)%logic (m_phi jm) ->
  wait_effect children status eb eo (m_dry jm) op reply out ->
  exists after, m_dry after = out /\
    (parent_wait_frame eb eo status (MainWait.result_status reply old) R * TT)%logic (m_phi after) /\
    ((op = WaitFailed 4 /\ reply = None /\ Mem.load Mint32 out eb (Ptrofs.unsigned eo) = Some (int_arg 4)) \/
     (exists child, In child children /\ op = Reaped child Int.zero /\ reply = Some (child, WaitStatus.ExitedWith Int.zero))).
Proof.
  intros Owned [(-> & -> & Store)|(child & Member & -> & -> & Store)].
  - assert (Cells : (errno_bytes eb eo * (data_at Tsh tint old (Vptr status Ptrofs.zero) * (R * TT)))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold parent_wait_frame. cancel. }
    destruct (errno_bytes_store _ _ _ _ _ _ Cells Store) as (after & Dry & Frame).
    exists after. refine (conj Dry (conj _ (or_introl (conj eq_refl (conj eq_refl _))))).
    { eapply WritevMemory.use_derives; [|exact Frame]. unfold parent_wait_frame. cbn [MainWait.result_status]. cancel. }
    rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - assert (Frame : (data_at Tsh tint old (Vptr status Ptrofs.zero) * (errno_bytes eb eo * (R * TT)))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold parent_wait_frame. cancel. }
    destruct (WaitOracle.wait_int_store jm _ _ Int.zero _ Frame) as (after & Write & _ & Cells).
    change (Mem.store Mint32 (m_dry jm) status 0 (Vint Int.zero) = Some (m_dry after)) in Write.
    exists after. split; [congruence|]. split.
    + eapply WritevMemory.use_derives; [|exact Cells]. unfold parent_wait_frame. cbn [MainWait.result_status].
      change (WaitStatus.wait_word (WaitStatus.ExitedWith Int.zero)) with Int.zero. cancel.
    + right. exists child. auto.
Qed.

Theorem fair_wait_owned points program call run n eb eo b jm k te status children old R :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  eb <> b -> status <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> private_to b R ->
  (parent_wait_frame eb eo status old R * TT)%logic (m_phi jm) ->
  Forall (fun child => Z.pos child <= Int.max_signed) children -> ledger pid children (at_state run n) ->
  at_control pid None ep b (m_dry jm) (at_waitpid_with_temps k te Int.mone (Vptr status Ptrofs.zero)) (at_state run n) ->
  exists j op reply after,
    (n <= j)%nat /\ root_gap run pid status n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid op)) /\
    ((op = WaitFailed 4 /\ reply = None /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4)) \/
     (exists child, In child children /\ op = Reaped child Int.zero /\ reply = Some (child, WaitStatus.ExitedWith Int.zero))) /\
    (parent_wait_frame eb eo status (MainWait.result_status reply old) R * TT)%logic (m_phi after) /\
    ledger pid (remaining_after children reply) (at_state run (S j)) /\
    at_control pid None ep b (m_dry after) (Returnstate (Vint (MainWait.pid_of reply)) (wait_dispatch_cont k te)) (at_state run (S j)).
Proof.
  intros pid ep Linked Exec Fair Healthy Private Status Align Outside Owned Fits Inv Start.
  assert (Access : Mem.valid_access (m_dry jm) Mint32 eb (Ptrofs.unsigned eo) Writable).
  { apply (errno_bytes_access jm eb eo (data_at Tsh tint old (Vptr status Ptrofs.zero) * (R * TT))%logic Align).
    eapply WritevMemory.use_derives; [|exact Owned]. unfold parent_wait_frame. cancel. }
  destruct (fair_wait_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Private Status Access Fits Inv Start)
    as (j & op & bytes & fresh & reply & out & Later & Quiet & Action & Direct & Effect & New & At).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct
    (wait_frame_private _ eo _ old _ _ Private Status Outside bytes) Owned) as (synced & <- & Cells).
  destruct (wait_effect_frame _ _ _ _ _ _ _ _ _ _ Cells Effect) as (after & <- & Frame & Outcome).
  exists j, op, reply, after. split; [exact Later|]. exact (conj Quiet (conj Action (conj Outcome (conj Frame (conj New At))))).
Qed.
