From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops compcert_rmaps semax_call.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProductionControl ProductionExecution
  ProductionParent ProductionWorkerBound ProductionWorkerDispatch WorkerClight.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack ProcessStackView ProductionComposition
  ProductionDiagnostics ProgramLink TraceRecordWrite WorkerDelay WorkerEntry WorkerSpawnResources WritevMemory.

Import JuicyMemOps.
#[local] Existing Instance WorkerDelay.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ts := WorkerDelay.t_timespec.

Definition delay_env slot := PTree.set _remaining (slot, ts) empty_env.
Definition delay_temps ms := PTree.set _ms (WorkerEntry.vint ms) (create_undef_temps (fn_temps delay_code)).
Definition delay_call k ms := Callstate (Ctypes.Internal delay_code) [WorkerEntry.vint ms] k.
Definition delay_entry k ms slot := State delay_code (fn_body delay_code) k (delay_env slot) (delay_temps ms).
Definition delay_return k slot te := State delay_code (Sreturn (Some (Econst_int Int.zero tint))) k (delay_env slot) te.
Definition delay_frame slot (P : mpred) := (memory_block Tsh 16 (Vptr slot Ptrofs.zero) * P)%logic.
Local Definition slots slot := [ConfigOwned.id_allocation slot 16].

Lemma linked_delay_layout :
  match ProgramLink.linked with Some program =>
    @Ctypes.sizeof (globalenv program) ts = 16 /\
    TraceRecordWrite.member_at (globalenv program) _timespec _tv_sec 0 /\
    TraceRecordWrite.member_at (globalenv program) _timespec _tv_nsec 8 /\
    forall slot, blocks_of_env (globalenv program) (delay_env slot) = map ConfigReadStack.stack_range (slots slot)
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Lemma delay_frame_private slot b P : slot <> b -> private_to b P -> private_to b (delay_frame slot P).
Proof.
  intros Different Outside bytes. apply WorkerSpawnResources.sepcon_private; [|apply Outside].
  apply WorkerSpawnResources.memory_block_private; [lia|intros view [= <-]; exact Different].
Qed.

Lemma delay_entry_effect points program pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  source_frame program pid (at_control pid parent ep b (m_dry base) (delay_call k ms)) /\
  private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (delay_call k ms))
    (fun s => exists slot, slot <> b /\ owned_control pid parent ep b (m_dry base) (delay_entry k ms slot) (delay_frame slot P) s).
Proof.
  intros Linked Live Private Owned. split.
  - apply edit_source; intros m fresh a H Bad; exact Bad.
  - eapply indexed_framed_effect with (Q := fun slot => delay_frame slot P);
      [intro; now split|intros x m; now split|exact Private|exact Owned|].
    intros bytes jm view Sync Own Blocks. pose proof linked_delay_layout as Layout. rewrite Linked in Layout.
    destruct (juicy_mem_alloc jm 0 16) as (stack & slot) eqn:Alloc.
    assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars delay_code) = (delay_env slot, stack)).
    { change (alloc_juicy_variables (globalenv program) empty_env jm [(_remaining, ts)] = (delay_env slot, stack)).
      cbn [alloc_juicy_variables]. now rewrite (proj1 Layout), Alloc. }
    assert (Dry : Mem.alloc (m_dry jm) 0 16 = (m_dry stack, slot)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Alloc).
    assert (Enter : function_entry2 (globalenv program) delay_code [WorkerEntry.vint ms] (m_dry jm)
      (delay_env slot) (delay_temps ms) (m_dry stack)).
    { apply function_entry2_intro.
      - constructor; [simpl; tauto|constructor].
      - vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil.
      - unfold list_disjoint. vm_compute. intros x y X Y ->. intuition congruence.
      - exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
      - reflexivity. }
    assert (Valid : Mem.valid_block (m_dry jm) b) by (unfold Mem.valid_block; now rewrite Blocks).
    assert (Current : import_shared view (m_dry stack) = Some (m_dry stack)).
    { inversion Enter; subst. eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
    exists slot, stack. split.
    + intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Dry Valid).
    + split.
      * apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
        exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Enter).
      * split; [exact Current|].
        pose proof (juicy_mem_alloc_block _ _ _ _ _ Alloc Own ltac:(vm_compute; split; congruence)) as Frame.
        unfold delay_frame. rewrite VST.msl.seplog.sepcon_assoc, VST.msl.seplog.sepcon_comm. exact Frame.
Qed.

Theorem deadline_delay_entry points program call run n stop pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  exists j slot stack, (n < j <= stop)%nat /\ no_commit run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (delay_frame slot P * TT)%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (delay_entry k ms slot) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Private Owned Start.
  destruct (delay_entry_effect points program pid parent ep b base k ms P Linked Live Private Owned) as [Cert Entry].
  destruct (deadline_quiet_contract _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
    (at_control_peer points program _ _ _ _ _ _) Cert (private_step_local _ _ _ _ _ Entry)) as (j & Later & Quiet & _ & slot & Fresh & stack & Next & Frame & Valid).
  exists (S j), slot, stack. split; [lia|]. split; [exact Quiet|exact (conj Fresh (conj (Valid Live) (conj Frame Next)))].
Qed.

Theorem bounded_delay_entry points program call run n stop pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  exists j slot stack, (n < j <= stop)%nat /\ no_commit run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (delay_frame slot P * TT)%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (delay_entry k ms slot) (at_state run j).
Proof. intros L E H T D. exact (deadline_delay_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D)). Qed.

Definition delay_tail := match fn_body delay_code with Ssequence _ tail => tail | _ => Sskip end.

Lemma delay_zero_path ge k slot : control_path ge (delay_entry k 0 slot)
  (delay_return (Kseq delay_tail k) slot (delay_temps 0)).
Proof.
  unfold delay_entry. next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|constructor|reflexivity]|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition delay_exit k slot te (failed : bool) := State delay_code
  (Sreturn (Some (if failed then Eunop Cop.Oneg (Econst_int (Int.repr 1) tint) tint else Econst_int Int.zero tint)))
  k (delay_env slot) te.

Lemma delay_exit_effect points program pid parent ep b base k slot te P failed :
  ProgramLink.linked = Some program -> slot <> b -> private_to b P -> (delay_frame slot P * TT)%logic (m_phi base) ->
  source_frame program pid (at_control pid parent ep b (m_dry base) (delay_exit k slot te failed)) /\
  private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (delay_exit k slot te failed))
    (owned_control pid parent ep b (m_dry base) (Returnstate (if failed then Vint Int.mone else Vint Int.zero) (call_cont k)) P).
Proof.
  intros Linked Fresh Private Owned. split.
  - apply edit_source; intro m; apply stack_return; intro Eq; discriminate Eq.
  - eapply framed_effect_contract; [intro; now split|intro; now split|exact (delay_frame_private _ _ _ Fresh Private)|exact Owned|].
    intros bytes jm view Sync Own.
    assert (Stack : (ConfigOwned.owned (slots slot) * (P * TT))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold delay_frame.
      change (ConfigOwned.owned (slots slot)) with (memory_block Tsh 16 (Vptr slot Ptrofs.zero) * emp)%logic. cancel. }
    destruct (ConfigReadStack.free_owned_stack (slots slot) jm _ ltac:(repeat constructor; cbn; lia) Stack)
      as (after & Free & _ & _ & Post).
    assert (Outside : Forall (fun range => fst (fst range) <> shared_block (shared_view b bytes))
      (map ConfigReadStack.stack_range (slots slot))) by (repeat constructor; assumption).
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Current.
    exists after. split; [|exact (conj Current Post)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    pose proof linked_delay_layout as Layout. rewrite Linked in Layout. destruct failed.
    + eapply ClightLocal.step_return_1 with (v := Vint Int.mone);
        [eapply eval_Eunop; [constructor|reflexivity]|reflexivity|now rewrite (proj2 (proj2 (proj2 Layout)))].
    + eapply ClightLocal.step_return_1 with (v := Vint Int.zero);
        [constructor|reflexivity|now rewrite (proj2 (proj2 (proj2 Layout)))].
Qed.

Lemma delay_return_effect points program pid parent ep b base k slot te P :
  ProgramLink.linked = Some program -> slot <> b -> private_to b P -> (delay_frame slot P * TT)%logic (m_phi base) ->
  source_frame program pid (at_control pid parent ep b (m_dry base) (delay_return k slot te)) /\
  private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (delay_return k slot te))
    (owned_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (call_cont k)) P).
Proof. exact (delay_exit_effect points program pid parent ep b base k slot te P false). Qed.

Theorem deadline_delay_return points program call run n stop pid parent ep b base k slot te P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  slot <> b -> private_to b P -> (delay_frame slot P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_return k slot te) (at_state run n) ->
  exists j after, (n < j <= stop)%nat /\ no_commit run pid n j /\ Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Fresh Private Owned Start.
  destruct (delay_return_effect points program pid parent ep b base k slot te P Linked Fresh Private Owned) as [Cert Release].
  destruct (deadline_quiet_contract _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
    (at_control_peer points program _ _ _ _ _ _) Cert (private_step_local _ _ _ _ _ Release)) as (j & Later & Quiet & _ & after & Next & Frame & Valid).
  exists (S j), after. split; [|split; [exact Quiet|exact (conj (Valid Live) (conj Frame Next))]].
  lia.
Qed.

Theorem bounded_delay_return points program call run n stop pid parent ep b base k slot te P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> private_to b P -> (delay_frame slot P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_return k slot te) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ no_commit run pid n j /\ Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof. 
  intros L E H T D V F P0 O A.
  destruct (deadline_delay_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V F P0 O A)
    as (j & after & B & Post). exists j,after. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (Post))))). lia.
 Qed.

Theorem deadline_delay_zero points program call run n stop pid parent ep b base k P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k 0) (at_state run n) ->
  exists j after, (n < j <= stop)%nat /\ no_commit run pid n j /\ Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Private Owned Start.
  destruct (deadline_delay_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Live Private Owned Start)
    as (t & slot & stack & Later & Q0 & Fresh & Valid & Frame & Entry).
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy (proj2 Later) End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (delay_zero_path _ k slot)) Entry) as (u & Order & Q1 & Return).
  destruct (deadline_delay_return _ _ _ _ u stop _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Valid Fresh Private Frame Return)
    as (j & after & Bounds & Q2 & Result). exists j, after. split; [lia|]. split; [|exact Result].
  exact (quiet_join _ _ _ _ _ Q0 (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Q1) Q2)).
Qed.

Theorem bounded_delay_zero points program call run n stop pid parent ep b base k P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k 0) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ no_commit run pid n j /\ Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof. 
  intros L E H T D V P0 O A.
  destruct (deadline_delay_zero _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V P0 O A)
    as (j & after & B & Post). exists j,after. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (Post))))). lia.
 Qed.
