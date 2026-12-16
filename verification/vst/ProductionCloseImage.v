From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionControl ProductionExecution ProductionHeldEntry ProductionIntervalPool
  ProductionPoolFrame ProductionPoolStore ProductionPublicImage ProductionQueuePool ProductionRunningPool ProductionSharedPath.
From SemFlow Require ProductionDiagnostics ProgramLink TraceRecordProof.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation host run t := (host_of (at_state run t)).

(* The entry snapshot names the writer in the running family. Replaying a
   scalar edit uses the actual endpoint bytes, even if a peer has exited. *)
Theorem transfer_scalar points program call run b cfg tasks t u pid parent ep base c bytes synced ch z v after next :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  at_control pid parent ep b base c (at_state run t) -> (forall m, state_mem (c m) = m) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes -> import_shared (backing b bytes) base = Some synced ->
  Mem.store ch synced b z (Vint v) = Some after -> 0 <= z -> z + size_chunk ch <= Z.of_nat (length bytes) ->
  mapping (host run u) = backing b next -> length next = length bytes -> import_shared (backing b next) base = Some after ->
  public_transfer program b cfg tasks run t u.
Proof.
  intros Linked Exec Time At Param Visible Import Write Start Fit Map Len Direct Interval (old & common & State).
  assert (old = bytes) as -> by (pose proof (proj1 (proj2 State)); pose proof (visible_backing _ _ _ _ Visible); congruence).
  set (j := public_pool program b cfg tasks).
  assert (Base : forall p, j p b <> None) by (intro p; unfold j, public_pool; rewrite public_backing; discriminate).
  destruct (projected_interval _ _ _ _ _ _ _ _ _ _ _ Linked Exec Time Base State
    (public_projection _ _ _ _ _ _ _ Interval)) as (Frame & Done).
  pose proof (proj1 (running_pool _ _ _ _ _ _) (proj2 (proj2 (proj2 State)))) as Pool.
  pose proof (control_member j _ _ _ _ _ _ _ _ _ At Param Visible Import) as Member.
  destruct (pool_store _ _ _ _ _ base _ _ _ _ _ _ Pool (ex_intro _ (j pid) Member) Import Write Start Fit
    (fun f _ _ => Val.inject_int f v)) as (out & updated & Size & Sync & Edit & More).
  pose proof (imported_view_is_current _ _ _ Direct) as A. pose proof (imported_view_is_current _ _ _ Sync) as B.
  cbn [shared_block shared_bytes] in A, B. rewrite Size, <- Len in B. assert (out = next) as -> by congruence.
  exists next,updated. apply Done; [exact Map|exact Len|].
  eapply pool_frame_projects; [eapply updated_running_pool; exact More|now rewrite Len].
Qed.

Lemma close_store b bytes base synced bit :
  let z := 784 + TraceRecordProof.kind_code bit in
  import_shared (backing b bytes) base = Some synced -> 786 <= Z.of_nat (length bytes) ->
  exists after next, Mem.store Mbool synced b z (Vint Int.one) = Some after /\ length next = length bytes /\
    export_shared (backing b bytes) after = Some (backing b next) /\ import_shared (backing b next) base = Some after.
Proof.
  intros z Import Size. assert (Range : 784 <= z <= 785) by (unfold z, TraceRecordProof.kind_code; destruct bit; lia).
  assert (Writable : Mem.valid_access synced Mbool b z Writable).
  { split; [|apply Z.divide_1_l]. intros x R. cbn [size_chunk] in R.
    change (Mem.storebytes base b 0 bytes = Some synced) in Import.
    eapply Mem.perm_storebytes_1; [exact Import|]. apply (Mem.storebytes_range_perm _ _ _ _ _ Import). lia. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) Writable) as (after & Store).
  assert (Edit : mapped_edit b (Z.of_nat (length bytes)) (fun _ => True) synced after).
  { right. exists Mbool,z,(Vint Int.one). split; [lia|]. split; [cbn [size_chunk]; lia|exact (conj I Store)]. }
  destruct (mapped_edit_backing _ _ _ _ _ _ Import Edit) as (next & Post). exists after,next. now split.
Qed.
