From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import BufferCheckExecution ProcessCore ProcessSequential ProductionBufferAppend
  ProductionBufferCheck ProductionBufferGap ProductionBufferGet ProductionBufferRemove ProductionBufferScan
  ProductionConsumerBegin ProductionConsumerTask ProductionControl ProductionExecution ProductionGetCopy
  ProductionLockedView ProductionParent ProductionRoleHead ProductionSharedPath ProductionTaskImage
  ProductionTraceFields ProductionWorkerBound.
From SemFlow Require WorkerClight Buffer BufferPut ConfigActors Input ProcessProjectionLifecycle ProductionComposition
  ProductionDiagnostics ProgramLink WorkerSpawnResources.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation side a := (lane_bit (Input.kind (ConfigActors.actor_key a))).

Definition get_effect ge b n k x synced written after cap na nb live lane i :=
  let rest := remove_Znth i live in let ra := reduced na lane false in let rb := reduced nb lane true in
  Buffer.first_in_lane lane live i /\ copied_item synced x (Znth i live) written /\
  Buffer.buffer_ok cap ra rb rest /\ buffer_words after b cap ra rb /\ live_image after b rest /\
  Mem.unchanged_on (away_from b 4 780) written after /\ exists regs,
    mapped_path ge b n (queue_values rest) (get_copied k regs written) (Returnstate (Vint Int.one) k after).

(* The private copy changes the base used for subsequent imports. Keep
   the original synchronized image and the exact shared suffix for injection. *)
Theorem deadline_get_return points program call run t stop pid parent ep b base k x te a bytes synced cap na nb live P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t <= stop)%nat -> private_deadline run pid stop -> protected_view run pid t stop -> x <> b ->
  private_to b P -> ((memory_block Tsh 24 (ptr x) * P) * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (get_entry k x te b a) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) (m_dry base) = Some synced -> 784 <= Z.of_nat (length bytes) ->
  Buffer.buffer_ok cap na nb live -> buffer_words synced b cap na nb -> live_image synced b live ->
  0 < lane_count (side a) na nb ->
  exists u i written next after, (t < u <= stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    visible_mapping (at_state run u) (Some pid) = backing b next /\
    import_shared (backing b bytes) (m_dry written) = Some (m_dry written) /\
    import_shared (backing b next) (m_dry written) = Some after /\
    get_effect (globalenv program) b (Z.of_nat (length bytes)) (get_cont k x te) x synced (m_dry written) after
      cap na nb live (side a) i /\ Mem.valid_block (m_dry written) b /\
    ((local_task x (Znth i live) * P) * TT)%logic (m_phi written) /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Stable Apart Private Own At Map Import Size Ok Words Slots Pos.
  assert (Outside : private_to b (memory_block Tsh 24 (ptr x) * P)%logic).
  { intro bs. apply WorkerSpawnResources.sepcon_private; [|apply Private].
    apply WorkerSpawnResources.memory_block_private; [lia|intros view [= <-]; exact Apart]. }
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import (Outside bytes) Own)
    as (ready & <- & Frame). rewrite VST.msl.seplog.sepcon_assoc in Frame.
  pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Import) as Sync.
  set (cont := get_cont k x te). set (n := Z.of_nat (length bytes)) in *.
  destruct (mapped_scan program cont _ _ n (fun _ => False) _ x _ _ _ _ Linked Ok Words Slots Pos)
    as (i & regs & First & Regs & Scan).
  assert (Word : Buffer.lane_value (side a) = lane_word a) by (unfold lane_word; now destruct (Input.kind (ConfigActors.actor_key a))).
  unfold get_call in Scan. rewrite Word in Scan.
  pose proof (scan_view _ _ _ _ _ bytes Scan Sync) as Read.
  pose proof linked_copy_layout as Layout. rewrite Linked in Layout.
  assert (Limit : Zlength live <= 32).
  { pose proof (BufferPut.counts_sum _ _ _ _ Ok). destruct (proj1 Ok) as (Cap & Na & Nb & Sum). lia. }
  destruct (mapped_get_copy _ cont _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Apart
    ltac:(intros a0 [Env _]; exact (Env ltac:(intro Eq; discriminate Eq) WorkerClight._task x Buffer.t_task (PTree.gss _ _ _)))
    Regs (proj1 First) Limit Words Slots Sync Frame)
    as (written & Copy & Owned & Same & Image & Current & Write).
  assert (Perm : Mem.range_perm (m_dry written) b 0 784 Cur Writable).
  { change (Mem.storebytes (m_dry written) b 0 bytes = Some (m_dry written)) in Current.
    intros p R. apply (Mem.storebytes_range_perm _ _ _ _ _ Current). unfold n in Size. lia. }
  destruct (mapped_remove program cont _ _ _ n _ _ _ _ _ _ _ Linked I Regs Ok First Same Image Size Perm)
    as (after & Safe & Counts & Live & Keep & Path).
  destruct (mapped_path_view _ _ _ _ _ _ (m_dry written) bytes Path eq_refl Current) as (next & Len & Direct & Remove).
  set (last := (Returnstate (Vint Int.one) cont after, backing b next)).
  assert (Steps : Smallstep.star framed_view_step (globalenv program)
      (get_entry k x te b a (m_dry ready), backing b bytes) E0 last).
  { eapply Smallstep.star_trans with (t2 := E0); [exact Read| |reflexivity].
    eapply Smallstep.star_trans; [exact Write|exact Remove|reflexivity]. }
  destruct (progress_locked_call _ _ _ _ t (fun j => (j <= stop)%nat) _ _ _ _ _ _ _ _ last Linked Exec Healthy Time
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_guarded_view _ _ _ _ Stable) At Map Import
    ltac:(intro; now split) ltac:(intros m E; discriminate) Steps) as (u & U & Cut & Local & Found & Idle & Visible).
  exists u, i, written, next, after. split; [lia|]. refine (conj Local (conj Len (conj Visible (conj Current (conj Direct _))))).
  split; [exact (conj First (conj Copy (conj Safe (conj Counts (conj Live (conj Keep (ex_intro _ regs Path)))))))|].
  split; [eapply Mem.perm_valid_block; exact (Perm 0 ltac:(lia))|].
  split; [now rewrite VST.msl.seplog.sepcon_assoc|].
  exists next, next, after. exact (conj Found (conj Idle (conj Visible (conj eq_refl Direct)))).
Qed.

Theorem bounded_get_return points program call run t stop pid parent ep b base k x te a bytes synced cap na nb live P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid t stop -> x <> b ->
  private_to b P -> ((memory_block Tsh 24 (ptr x) * P) * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (get_entry k x te b a) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) (m_dry base) = Some synced -> 784 <= Z.of_nat (length bytes) ->
  Buffer.buffer_ok cap na nb live -> buffer_words synced b cap na nb -> live_image synced b live ->
  0 < lane_count (side a) na nb ->
  exists u i written next after, (t < u < stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    visible_mapping (at_state run u) (Some pid) = backing b next /\
    import_shared (backing b bytes) (m_dry written) = Some (m_dry written) /\
    import_shared (backing b next) (m_dry written) = Some after /\
    get_effect (globalenv program) b (Z.of_nat (length bytes)) (get_cont k x te) x synced (m_dry written) after
      cap na nb live (side a) i /\ Mem.valid_block (m_dry written) b /\
    ((local_task x (Znth i live) * P) * TT)%logic (m_phi written) /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Stable Apart Private Own At Map Import Size Ok Words Slots Pos.
  destruct (deadline_get_return points program call run t stop pid parent ep b base k x te a bytes synced cap na nb live P
    Linked Exec Healthy ltac:(lia) (or_introl End) Stable Apart Private Own At Map Import Size Ok Words Slots Pos)
    as (u & i & written & next & after & Bounds & Post).
  pose proof Post as Parts. destruct Parts as (_ & _ & _ & _ & _ & _ & _ & _ & Returned).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact Returned).
  exists u,i,written,next,after. split; [lia|exact Post].
Qed.
