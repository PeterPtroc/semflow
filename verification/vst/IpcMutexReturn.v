From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import Ipc IpcClight IpcMutexEntry ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack ProcessLinuxFile ProcessStackView ProgramLink WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.
Local Open Scope logic_derives.

Local Definition stack_slots b := [ConfigOwned.id_allocation b 6].

Local Lemma linked_mutex_ranges :
  match ProgramLink.linked with Some program => forall b,
    blocks_of_env (globalenv program) (mutex_env b) = map ConfigReadStack.stack_range (stack_slots b)
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma batch_owns_stack unlock b :
  batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) |-- ConfigOwned.owned (stack_slots b).
Proof.
  change (batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) |--
    (memory_block Tsh 6 (Vptr b Ptrofs.zero) * emp)).
  eapply VST.msl.seplog.derives_trans with (Q := memory_block Tsh 6 (Vptr b Ptrofs.zero)).
  - destruct unlock; unfold mutex_batch, batch_at;
      exact (data_at_memory_block Tsh t_sembuf _ (Vptr b Ptrofs.zero)).
  - cancel.
Qed.

Local Definition mutex_value k unlock sid b r m :=
  State (mutex_function unlock) IpcMutexEntry.mutex_return k (mutex_env b)
    (PTree.set _t'1 (Vint r) (mutex_temps unlock sid)) m.

Local Lemma mutex_gets_result ge k unlock sid b r m :
  ProcessLinuxFile.unchanged_c_steps ge (Returnstate (Vint r) (mutex_cont k unlock sid b) m)
    (mutex_value k unlock sid b r m).
Proof.
  unfold mutex_cont, mutex_value.
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_returnstate | reflexivity] |].
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
  apply Relation_Operators.rt1n_refl.
Qed.

(* apply returns into its lock or unlock caller. The wrapper's own
   return releases only the sembuf stack block. *)
Theorem linked_mutex_return program k unlock sid b r jm view (F : mpred) :
  ProgramLink.linked = Some program -> is_call_cont k ->
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists final,
    Smallstep.star ordinary_view_step (globalenv program)
      (Returnstate (Vint r) (mutex_cont k unlock sid b) (m_dry jm), Some view) E0
      (Returnstate (Vint r) k (m_dry final), Some view) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry final) = Mem.nextblock (m_dry jm) /\ app_pred F (m_phi final).
Proof.
  intros Linked Caller Private Sync Own.
  assert (Stack : app_pred (ConfigOwned.owned (stack_slots b) * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. apply VST.msl.seplog.sepcon_derives;
      [apply batch_owns_stack | apply VST.msl.seplog.derives_refl]. }
  destruct (ConfigReadStack.free_owned_stack (stack_slots b) jm F
    ltac:(repeat constructor; cbn; lia) Stack) as (final & Free & Ghost & Blocks & Frame).
  assert (PrivateRange : Forall (fun range => fst (fst range) <> shared_block view)
    (map ConfigReadStack.stack_range (stack_slots b))) by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ PrivateRange Free Sync) as FinalSync.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ (mutex_gets_result (globalenv program) k unlock sid b r (m_dry jm)) Sync) as Prefix.
  pose proof linked_mutex_ranges as Layout. rewrite Linked in Layout.
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  exists final. split; [|exact (conj FinalSync (conj Ghost (conj Blocks Frame)))].
  eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
  apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync | |].
  - rewrite <- Call at 2. unfold mutex_value, IpcMutexEntry.mutex_return.
    eapply ClightLocal.step_return_1 with (v := Vint r).
    + apply eval_Etempvar, PTree.gss.
    + now destruct unlock.
    + now rewrite Layout.
  - exact (shared_snapshot_round_trip _ _ _ FinalSync).
Qed.
