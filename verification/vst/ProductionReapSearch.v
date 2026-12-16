From SemFlow Require Import ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainReapSearch MainReapTable ProcessCore ProcessSleep
  ProductionControl ProductionExecution ProductionLedger ProductionOrdinary ProductionParent ProductionReap
  ProductionSpawn ProductionWaitFrame.
From SemFlow Require MainChildEntry MainForkReturn MainReapStart ProductionComposition ProductionDiagnostics
  ProgramLink WorkerSpawnResources WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma clear_entry_contract program ext pid ep b k children producers status cfg temps slots child i jm R :
  let count := Zlength slots in let ve := MainChildEntry.child_env children producers status in
  0 <= i < count -> count <= 32 -> Znth i slots = Some child -> NoDup (outstanding slots) ->
  PTree.get _index temps = Some (counter i) -> children <> b -> cfg <> b -> private_to b R ->
  (spawn_frame children (pid_cells slots) cfg count R * TT)%logic (m_phi jm) ->
  local_step_contract program ext pid
    (at_control pid None ep b (m_dry jm) (MainReapSearch.at_clear (MainReapSearch.after_wait_cont k) ve temps))
    (owned_control pid None ep b (m_dry jm) (cleared_entry (MainReapSearch.after_wait_cont k) ve temps)
      (spawn_frame children (pid_cells (upd_Znth i slots None)) cfg count R)).
Proof.
  intros count ve Range Count Entry Unique Index Table Cfg Private Frame.
  eapply private_effect_contract; [intro; now split|intro; now split| |exact Frame|].
  - now apply spawn_frame_outside.
  - intros bytes fresh region Sync Own.
    destruct (clear_reaped_entry program k children producers status cfg temps slots (shared_view b bytes) child i fresh
      (R * TT)%logic Range Count Entry Unique Index Table Sync
      ltac:(eapply WritevMemory.use_derives; [|exact Own]; unfold spawn_frame, table_frame, count; cancel))
      as (after & Store & Current & _ & Post).
    exists after. split; [exact Store|]. split; [exact Current|].
    eapply WritevMemory.use_derives; [|exact Post]. unfold spawn_frame, table_frame, count. cancel.
Qed.

(* The kernel ledger has already lost the zombie. The parent table catches
   up exactly at a scheduled store, even with arbitrary peer steps. *)
Theorem fair_parent_clears_pid points program call run n ep b k children producers status cfg te remaining slots child jm R :
  let pid := root_pid call in let count := Zlength slots in let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  children <> b -> cfg <> b -> private_to b R -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  count <= 32 -> NoDup (outstanding slots) -> Forall (fun x => Z.pos x <= Int.max_signed) (outstanding slots) ->
  In child (outstanding slots) -> (spawn_frame children (pid_cells slots) cfg count R * TT)%logic (m_phi jm) ->
  ledger pid (remove Pos.eq_dec child (outstanding slots)) (at_state run n) ->
  at_control pid None ep b (m_dry jm) (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining))
    (at_state run n) ->
  exists j i temps after, let next := upd_Znth i slots None in
    (n <= j)%nat /\ local_actions run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    0 <= i < count /\ Znth i slots = Some child /\ outstanding next = remove Pos.eq_dec child (outstanding slots) /\
    ledger pid (outstanding next) (at_state run (S j)) /\
    PTree.get _index temps = Some (counter i) /\ PTree.get _pid__1 temps = Some (pid_result child) /\
    PTree.get _remaining temps = Some (counter remaining) /\ preserved_temps reap_lookup_changes te temps /\
    (spawn_frame children (pid_cells next) cfg count R * TT)%logic (m_phi after) /\
    at_control pid None ep b (m_dry after) (cleared_entry (MainReapSearch.after_wait_cont k) ve temps) (at_state run (S j)).
Proof.
  intros pid count ve Linked Exec Fair Healthy Table Cfg Private Config Count Unique Fits Member Own Inv Start.
  rewrite Forall_forall in Fits.
  assert (Bounds : Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots).
  { apply Forall_forall. intros op At x ->. now apply Fits, outstanding_iff. }
  pose proof (proj1 (MainForkReturn.pid_word_distinct child (Fits child Member))) as NoErr.
  destruct (reaped_pid_search program k children producers status cfg te remaining slots (shared_view b []) child
    (R * TT)%logic Linked NoErr Count Unique Bounds Member Config Table) as
    (i & temps & Range & Entry & Path & Index & Pid & Remaining & Kept & Removed).
  assert (Guard : refresh_guard b (m_dry jm) (lookup_memory children cfg count slots (R * TT)%logic)).
  { intros bytes m Import.
    destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import
      (spawn_frame_outside _ _ _ _ _ _ Table Cfg Private bytes) Own) as (fresh & Dry & Frame).
    exists fresh. split; [now symmetry|]. unfold spawn_frame, table_frame in Frame.
    rewrite !VST.msl.seplog.sepcon_assoc in Frame. exact Frame. }
  destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Inv Guard Path Start) as (t & Later & Prefix & Ledger & At).
  destruct (deadline_local_contract _ _ _ _ _ _ _ _ Linked Exec Fair Healthy (ledger_local_frame _ _ _ _) Ledger At
    (at_control_peer points program _ _ _ _ _ _)
    ltac:(apply edit_source; intro m; eapply stack_store with (id := _children) (slot := children)
        (ty := MainChildEntry.children_type); [intro Eq; discriminate Eq|reflexivity|]; intro fresh;
      exact (@ClightPrivateArray.eval_long_index MainWait.CompSpecs I32 Signed 32 _children children
        (shared_view b nil) (globalenv program) (MainChildEntry.child_env children producers status) temps ltac:(vm_compute; congruence) eq_refl Table fresh i _index ltac:(lia) Index))
    (clear_entry_contract program (linux points) pid ep b k children producers status cfg temps slots child i jm R
      Range Count Entry Unique Index Table Cfg Private Own)) as (j & Next & Suffix & Action & Final & after & Stored & Post & _).
  exists j, i, temps, after. cbn zeta. rewrite Removed.
  split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Prefix Suffix)|]. exact (conj Action (conj Range (conj Entry (conj eq_refl (conj Final
    (conj Index (conj Pid (conj Remaining (conj Kept (conj Post Stored)))))))))).
Qed.
