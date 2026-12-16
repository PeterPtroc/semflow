From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ConfigHeap ConfigHeapCalls ConfigOwned ProcessCore ProductionExecution ProductionLibc
  ProductionSingleRoot ProductionRootKernel ProductionCleanupRoot ProductionCleanupDispatch ProductionCleanupReport
  ProductionConfigDestroy.
From SemFlow Require ConfigEndDiagnostics ProcessLinuxFile ProcessStackView ProductionDiagnostics ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Definition private_ids region ids := NoDup (map id_block ids) /\ Forall (fun a => region_private region (id_block a)) ids.
Definition private_release (region : option SharedView) : ReleaseContract.
Proof.
  refine {| token := fun _ => TT; matches := fun ids _ => private_ids region ids;
    distinct := fun _ _ H => proj1 H; release := _ |}.
  intros jm a ids R k Size [Unique Private] Own.
  destruct (release physical_release jm a ids R k Size Unique Own) as (m & after & Call & Dry & Rest & Keep).
  exists m,after. exact (conj Call (conj Dry (conj (conj Rest (Forall_inv_tail Private)) Keep))).
Defined.

Definition destroy_position call ep region st s := cleanup_root call ep region st s /\
  import_shared region (state_mem st) = Some (state_mem st) /\ active_output s = None.

Lemma destroy_advance points program call run ep region source target :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProcessLinuxFile.unchanged_c_steps (globalenv program) source target ->
  forall n, destroy_position call ep region source (at_state run n) -> exists j, (n <= j)%nat /\
    destroy_position call ep region target (at_state run j) /\ single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Link Exec Fair Path n (Root & Sync & Writer).
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Root Sync Path) as (j & J & End & W & Resources).
  exists j. split; [exact J|]. split; [|exact Resources]. split; [exact End|]. split; [|exact (eq_trans W Writer)].
  assert (Same : state_mem source = state_mem target).
  { clear -Path. induction Path as [|s t u [_ Eq] _ IH]; [reflexivity|exact (eq_trans Eq IH)]. }
  rewrite <- Same. exact Sync.
Qed.

Lemma actual_free s pid p a ids k m out next updated :
  allocations (libc s) = a :: ids -> NoDup (map id_block (a::ids)) ->
  Mem.free m (id_block a) 0 (id_size a) = Some out ->
  libc_reply s pid p (free_request (id_pointer a) k m) next updated ->
  next = Returnstate Vundef k out /\ updated = libc_state None (diagnostics (libc s)) ids.
Proof.
  intros Ledger Unique Expected Reply. inversion Reply; subst.
  - match goal with F : free_call _ _ _ _ |- _ => rewrite Ledger in F; inversion F; subst end.
    match goal with R : libc_free _ _ _ _ _ |- _ => destruct (free_head_effect _ _ _ _ _ Unique R) as (-> & Actual) end.
    split; [congruence|reflexivity].
  - match goal with R : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion R end.
  - match goal with R : ProductionFormat.format_reply _ _ |- _ => inversion R end.
Qed.

Theorem fair_cleanup_free points program call run ep region a rest k jm (R : mpred) n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> 0 < id_size a -> private_ids region (a :: rest) ->
  (allocation_at a * (TT * R))%logic (m_phi jm) ->
  destroy_position call ep region (free_request (id_pointer a) k (m_dry jm)) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = None ->
  allocations (libc (at_state run n)) = a :: rest ->
  exists j after, (n < j)%nat /\ destroy_position call ep region (Returnstate Vundef k (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = rest /\ private_ids region rest /\ (TT * R)%logic (m_phi after) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  intros Link Exec Fair Size Ids Own (Root & Sync & Writer) Inactive NoFd Ledger.
  destruct (release (private_release region) jm a rest R k Size Ids Own) as (out & after & Free & Dry & Tail & Frame). subst out.
  destruct Ids as [Unique Private].
  assert (Expected : Mem.free (m_dry jm) (id_block a) 0 (id_size a) = Some (m_dry after)).
  { inversion Free; subst. match goal with R : libc_free _ _ _ _ _ |- _ => exact (proj2 (free_head_effect _ _ _ _ _ Unique R)) end. }
  assert (Post : import_shared region (m_dry after) = Some (m_dry after)).
  { destruct region as [v|]; [|reflexivity]. exact (ProcessStackView.private_free_keeps_import _ _ _ _ _ _
      (Forall_inv Private v eq_refl) Expected Sync). }
  set (request := free_request (id_pointer a) k (m_dry jm)) in *.
  assert (Untimed : ~ timed_control request) by (unfold request,free_request,free_external,timed_control,kernel_control; simpl;intuition discriminate).
  destruct (fair_cleanup_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root eq_refl Untimed Sync)
    as (t & reply & next & view & Le & Here & Resources & Action & Export & [[Ok [updated [Reply Update]]]|(effects & Bad & _)]).
  { intros s At (_ & _ & _ & Lib & _). eapply cleanup_libc_enabled with (next := Returnstate Vundef k (m_dry after));
      [exact At|exact Sync| |exact Post].
    eapply ReleaseAfterRead with (rest := rest); rewrite Lib; [exact Inactive|rewrite Ledger;exact Free]. }
  2: { inversion Bad. }
  destruct Resources as (Active & In & Out & Lib & Acq & Handle & _ & Sem & _).
  destruct (actual_free _ _ _ _ _ _ _ _ _ _ (eq_trans (f_equal allocations Lib) Ledger) Unique Expected Reply) as (-> & ->).
  change (export_shared region (m_dry after) = Some view) in Export.
  rewrite (shared_snapshot_round_trip _ _ _ Post) in Export. injection Export as <-.
  exists (S t),after. rewrite Update. split; [lia|]. split.
  - split; [eapply cleanup_update; [exact Here|reflexivity]|]. exact (conj Post (eq_trans Active Writer)).
  - exact (conj eq_refl (conj (eq_trans Handle NoFd) (conj eq_refl (conj Tail (conj Frame (conj In (conj Out (conj Acq Sem)))))))).
Qed.
