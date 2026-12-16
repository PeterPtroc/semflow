From Coq Require Import List ZArith Lia.
From compcert Require Import AST Coqlib Maps Memory Memdata Values.
From VST.sepcomp Require Import mem_lemmas.
From SemFlow Require Import ProcessCore SharedProjection.

Local Open Scope Z_scope.

(* The locations a peer can name with a memory permission. Including Max
   permissions is needed for the inverse-permission field of Mem.inject. *)
Definition mapped_access (j : meminj) m b ofs : Prop :=
  exists src delta, j src = Some (b, delta) /\ Mem.perm m src (ofs - delta) Max Nonempty.

Lemma access_in_image j m b dst delta ofs k p :
  j b = Some (dst, delta) -> Mem.perm m b ofs k p -> mapped_access j m dst (ofs + delta).
Proof.
  intros At Perm. exists b, delta. split; [exact At |].
  replace (ofs + delta - delta) with ofs by lia.
  eapply Mem.perm_max. eapply Mem.perm_implies; [exact Perm | destruct p; constructor].
Qed.

Theorem inject_survives_target_frame j m common after :
  Mem.inject j m common -> Mem.unchanged_on (mapped_access j m) common after ->
  Mem.inject j m after.
Proof.
  intros Inj Frame. inversion Inj as [Images Unmapped Valid Disjoint Representable Inverse].
  constructor; try assumption.
  - destruct Images as [Perm Align Contents]. constructor; [|exact Align|].
    + intros b dst delta ofs k p At Have.
      eapply Mem.perm_unchanged_on; [exact Frame | eapply access_in_image; eassumption | eapply Perm; eassumption].
    + intros b ofs dst delta At Have.
      rewrite (Mem.unchanged_on_contents _ _ _ Frame dst (ofs + delta)).
      * eapply Contents; eassumption.
      * eapply access_in_image; eassumption.
      * eapply Perm; eassumption.
  - intros b dst delta At. eapply Mem.valid_block_unchanged_on; [exact Frame | eapply Valid; eassumption].
  - intros b ofs dst delta k p At Have.
    destruct (Mem.perm_dec m b ofs Max Nonempty) as [Reach|Outside]; [left | now right].
    destruct (Inverse b ofs dst delta k p At) as [Here | Outside]; [|exact Here | contradiction].
    eapply Mem.perm_unchanged_on_2; [exact Frame | eapply access_in_image; eassumption | eapply Valid; eassumption | exact Have].
Qed.

Definition in_backing (target : block) size b ofs := b = target /\ 0 <= ofs < size.

(* Permissions in the mapped interval are preserved for every peer. For
   the contents we compare the common memory with a peer's mapped refresh. *)
Theorem peer_import_projects_after_publish j b target old new bytes raw synced common after :
  j b = Some (target, 0) ->
  import_shared (Some (shared_view b old)) raw = Some synced ->
  Mem.inject j synced common -> length old = length new ->
  list_forall2 (memval_inject j) new bytes ->
  Mem.loadbytes after target 0 (Z.of_nat (length new)) = Some bytes ->
  Mem.unchanged_on (fun a z => mapped_access j synced a z /\
    ~ in_backing target (Z.of_nat (length new)) a z) common after ->
  (forall z k p, 0 <= z < Z.of_nat (length new) ->
    (Mem.perm common target z k p <-> Mem.perm after target z k p)) ->
  projected_view j (shared_view b new) target after raw.
Proof.
  intros At Imported Inj Size Bytes Read Frame Perms.
  destruct (import_new_backing b old new raw synced Size Imported) as (refreshed & Import & Refresh).
  destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Inj Refresh At Bytes)
    as (patched & Patch & Patched).
  rewrite Z.add_0_r in Patch.
  pose proof (list_forall2_length Bytes) as BytesSize.
  pose proof (Mem.storebytes_unchanged_on (fun a z => ~ in_backing target (Z.of_nat (length new)) a z)
    _ _ _ _ _ Patch) as PatchFrame.
  specialize (PatchFrame ltac:(intros z Range Outside; apply Outside; split; lia || reflexivity)).
  assert (forall a z, mapped_access j refreshed a z -> mapped_access j synced a z) as OldReach.
  { intros a z (src & delta & Image & Perm). exists src, delta. split; [exact Image |].
    eapply Mem.perm_storebytes_2; [exact Refresh | exact Perm]. }
  split; [exact At |]. exists refreshed. split; [exact Import |].
  eapply inject_survives_target_frame; [exact Patched |]. constructor.
  - rewrite (Mem.nextblock_storebytes _ _ _ _ _ Patch). eapply Mem.unchanged_on_nextblock; exact Frame.
  - intros a z k p Reach Valid.
    assert (Mem.valid_block common a) as Before.
    { unfold Mem.valid_block in *. now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Patch) in Valid. }
    transitivity (Mem.perm common a z k p).
    + split; [eapply Mem.perm_storebytes_2 | eapply Mem.perm_storebytes_1]; exact Patch.
    + destruct (peq a target) as [->|Other].
      * destruct (zlt z 0), (zlt z (Z.of_nat (length new))); try (apply Perms; lia).
        all: eapply Mem.unchanged_on_perm; [exact Frame | split; [now apply OldReach | unfold in_backing; lia] | exact Before].
      * eapply Mem.unchanged_on_perm; [exact Frame | split; [now apply OldReach | unfold in_backing; tauto] | exact Before].
  - intros a z Reach Readable.
    destruct (peq a target) as [->|Other].
    + destruct (zlt z 0), (zlt z (Z.of_nat (length new))); try solve
        [eapply matching_readback_cells; [exact Read | rewrite BytesSize; eapply Mem.loadbytes_storebytes_same; exact Patch | lia]].
      all: assert (~ in_backing target (Z.of_nat (length new)) target z) as Outside by (unfold in_backing; lia);
        rewrite (Mem.unchanged_on_contents _ _ _ Frame _ _ (conj (OldReach _ _ Reach) Outside)),
          (Mem.unchanged_on_contents _ _ _ PatchFrame _ _ Outside) by (eapply Mem.perm_storebytes_2; eassumption);
        reflexivity.
    + assert (~ in_backing target (Z.of_nat (length new)) a z) as Outside by (unfold in_backing; tauto).
      rewrite (Mem.unchanged_on_contents _ _ _ Frame _ _ (conj (OldReach _ _ Reach) Outside)),
        (Mem.unchanged_on_contents _ _ _ PatchFrame _ _ Outside) by (eapply Mem.perm_storebytes_2; eassumption).
      reflexivity.
Qed.

(* Refreshing already-current bytes may materialize default cells in the
   PMap. CompCert extension, rather than record equality, is sufficient. *)
Theorem reimport_readback_extends b bytes m refreshed :
  Mem.loadbytes m b 0 (Z.of_nat (length bytes)) = Some bytes ->
  import_shared (Some (shared_view b bytes)) m = Some refreshed ->
  Mem.extends refreshed m.
Proof.
  cbn [import_shared shared_block shared_bytes]. intros Read Patch.
  pose proof (Mem.storebytes_unchanged_on (fun a z => ~ in_backing b (Z.of_nat (length bytes)) a z)
    _ _ _ _ _ Patch) as Frame.
  specialize (Frame ltac:(intros z Range Outside; apply Outside; split; lia || reflexivity)).
  constructor.
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Patch).
  - constructor.
    + intros a dst delta z k p Eq Perm. unfold inject_id in Eq. injection Eq as <- <-.
      rewrite Z.add_0_r. eapply Mem.perm_storebytes_2; eassumption.
    + intros a dst delta ch z p Eq _. unfold inject_id in Eq. injection Eq as <- <-.
      apply Z.divide_0_r.
    + intros a z dst delta Eq Perm. unfold inject_id in Eq. injection Eq as <- <-. rewrite Z.add_0_r.
      assert (ZMap.get z (PMap.get a (Mem.mem_contents refreshed)) =
        ZMap.get z (PMap.get a (Mem.mem_contents m))) as Same.
      { destruct (peq a b) as [->|Other].
        - destruct (zlt z 0), (zlt z (Z.of_nat (length bytes))); try solve
            [eapply matching_readback_cells; [eapply Mem.loadbytes_storebytes_same; exact Patch | exact Read | lia]].
          all: eapply Mem.unchanged_on_contents; [exact Frame | unfold in_backing; lia | eapply Mem.perm_storebytes_2; eassumption].
        - eapply Mem.unchanged_on_contents; [exact Frame | unfold in_backing; tauto | eapply Mem.perm_storebytes_2; eassumption]. }
      rewrite Same. apply memval_inject_id_refl.
  - intros a z k p Perm. left. eapply Mem.perm_storebytes_1; eassumption.
Qed.
