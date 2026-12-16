From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps Memory.
From SemFlow Require Import ProcessCore ConfigOwned ConfigTask.
From SemFlow Require ConfigLibc ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Theorem scheduled_fork_copies_snapshot transition ge w pid child after pr original :
  schedule transition ge w pid (Forked child) after ->
  PTree.get pid (processes w) = Some pr -> life pr = Running original ->
  exists k m,
    import_shared (mapping w) (state_mem original) = Some m /\
    PTree.get pid (processes after) =
      Some (process (parent_pid pr) (errno_cell pr) (Running (Clight.Returnstate (pid_result child) k m))) /\
    PTree.get child (processes after) =
      Some (process (Some pid) (errno_cell pr) (Running (Clight.Returnstate (Vint Int.zero) k m))) /\
    mapping after = mapping w /\ adjustment after child = zero_adj.
Proof.
  intros Step Present Live.
  inversion Step as [w0 w1 self parent before synced event next region Current Running Import Reduce Export]; subst.
  assert (parent = pr) as -> by congruence.
  assert (before = original) as -> by congruence.
  inversion Reduce; subst.
  assert (m = synced) as <-.
  { match goal with Eq : _ = with_mem original synced |- _ =>
      apply (f_equal state_mem) in Eq;
      change (m = state_mem (with_mem original synced)) in Eq;
      destruct original; exact Eq
    end. }
  assert (Distinct : child <> pid) by congruence.
  cbn [reconcile after_fork mapping state_mem] in Export.
  pose proof (shared_snapshot_round_trip _ _ _ Import) as Exported.
  rewrite Exported in Export. injection Export as <-.
  exists k, m. split; [exact Import |].
  cbn [update_life replace_processes after_fork processes mapping].
  rewrite PTree.gss, PTree.gso by exact Distinct.
  rewrite PTree.gss. unfold adjustment. cbn. rewrite PTree.grs. auto.
Qed.

Definition private_id region id := match region with
  | None => True
  | Some shared => id_block id <> shared_block shared
  end.

Local Lemma import_preserves_private_string region m m' a bytes :
  import_shared region m = Some m' -> private_id region a ->
  ConfigLibc.dry_cstring m (id_pointer a) bytes -> ConfigLibc.dry_cstring m' (id_pointer a) bytes.
Proof.
  intros Import Private Read. destruct region as [view |]; [|now inversion Import; subst].
  unfold ConfigLibc.dry_cstring, id_pointer in *. destruct Read as (NoNul & Fits & Bytes).
  split; [exact NoNul |]. split; [exact Fits |].
  erewrite import_preserves_private_reads; [exact Bytes | exact Import | exact Private |].
  unfold ConfigLibc.cstring_size. pose proof (Zlength_nonneg bytes). lia.
Qed.

Local Lemma task_texts_in_memory jm entries R :
  (task_texts entries * R)%logic (m_phi jm) ->
  Forall (fun e => ConfigLibc.dry_cstring (m_dry jm) (id_pointer (entry_location e)) (key e)) entries.
Proof.
  intro Owned. apply Forall_forall. intros e Member.
  destruct (in_split _ _ Member) as (before & after & ->).
  eapply ConfigLibc.owned_cstring_load with (sh := Tsh) (R := (task_texts before * task_texts after * R)%logic).
  - apply readable_share_top.
  - eapply WritevMemory.use_derives; [|exact Owned].
    unfold task_texts. rewrite map_app, fold_right_sepcon_app.
    cbn [map fold_right_sepcon]. unfold entry_text. cancel.
Qed.

(* The parsed task strings start out readable in both address spaces.
   The shared mapping's refresh can only touch the shared block. *)
Theorem scheduled_fork_inherits_task_ids ge w pid child after pr original jm entries R :
  schedule clight_internal_step ge w pid (Forked child) after ->
  PTree.get pid (processes w) = Some pr -> life pr = Running original -> state_mem original = m_dry jm ->
  Forall (fun e => private_id (mapping w) (entry_location e)) entries ->
  (task_texts entries * R)%logic (m_phi jm) ->
  exists child_proc child_state,
    PTree.get child (processes after) = Some child_proc /\ parent_pid child_proc = Some pid /\
    life child_proc = Running child_state /\ adjustment after child = zero_adj /\
    Forall (fun e => ConfigLibc.dry_cstring (state_mem child_state) (id_pointer (entry_location e)) (key e)) entries.
Proof.
  intros Step Current Live Memory Private Owned.
  destruct (scheduled_fork_copies_snapshot _ _ _ _ _ _ _ _ Step Current Live)
    as (k & m & Import & _ & Child & _ & Adj).
  exists (process (Some pid) (errno_cell pr) (Running (Clight.Returnstate (Vint Int.zero) k m))),
    (Clight.Returnstate (Vint Int.zero) k m).
  split; [exact Child |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact Adj |].
  pose proof (task_texts_in_memory jm entries R Owned) as Readable. rewrite <- Memory in Readable.
  apply Forall_forall. intros e Member. cbn [state_mem].
  apply Forall_forall with (x := e) in Private, Readable; try assumption.
  eapply import_preserves_private_string; eassumption.
Qed.

Local Lemma string_block_valid m a xs : ConfigLibc.dry_cstring m (id_pointer a) xs ->
  Mem.valid_block m (id_block a).
Proof.
  intros (_ & _ & Load).
  pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Load) as Permitted.
  eapply Mem.perm_valid_block. apply (Permitted (Ptrofs.unsigned Ptrofs.zero)).
  unfold ConfigLibc.cstring_size. pose proof (Zlength_nonneg xs). lia.
Qed.

(* The MAP_SHARED block is fresh in the parent's memory. Parsed strings
   were already live before the mapping call, so its import cannot alias them. *)
Theorem scheduled_map_separates_task_ids transition ge w pid b n after pr original jm entries R :
  schedule transition ge w pid (Mapped b n) after ->
  PTree.get pid (processes w) = Some pr -> life pr = Running original -> state_mem original = m_dry jm ->
  (task_texts entries * R)%logic (m_phi jm) ->
  exists region, mapping after = Some region /\ shared_block region = b /\
    Forall (fun e => private_id (mapping after) (entry_location e)) entries.
Proof.
  intros Step Present Live Memory Owned.
  inversion Step as [w0 w1 self parent before synced event next region Current Running Import Reduce Export]; subst.
  assert (parent = pr) as -> by congruence.
  assert (before = original) as -> by congruence.
  inversion Reduce; subst.
  assert (m = synced) as <-.
  { match goal with Eq : _ = with_mem original synced |- _ =>
      apply (f_equal state_mem) in Eq;
      change (m = state_mem (with_mem original synced)) in Eq;
      destruct original; exact Eq
    end. }
  match goal with Empty : mapping w = None |- _ => unfold import_shared in Import; rewrite Empty in Import end.
  injection Import as Same. rewrite <- Same in *.
  cbn [reconcile state_mem replace_mapping mapping export_shared shared_block shared_bytes] in Export.
  match goal with Store : Mem.storebytes _ b 0 bytes = Some ready |- _ =>
    rewrite (Mem.loadbytes_storebytes_same _ _ _ _ _ Store) in Export
  end.
  cbn [option_map] in Export. injection Export as <-.
  exists (shared_view b bytes). split; [reflexivity |]. split; [reflexivity |].
  pose proof (task_texts_in_memory jm entries R Owned) as Readable.
  apply Forall_forall. intros e Member. cbn [private_id shared_block mapping update_life replace_processes].
  intro Alias.
  apply Forall_forall with (x := e) in Readable; [|exact Member].
  pose proof (string_block_valid _ _ _ Readable) as Valid.
  rewrite Alias, <- Memory in Valid.
  eapply Mem.fresh_block_alloc; eassumption.
Qed.
