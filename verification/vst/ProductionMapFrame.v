From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_lemmas compcert_rmaps res_predicates.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import InitialMemoryFrame ProductionMemoryFrame ProductionStartupFrame ProductionMainOutput.
From SemFlow Require WritevMemory.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.

(* The caller can change Run and errno between initialization and destruction.
   Rebuild the private slice with the current bytes, keeping the parser's ghost heap. *)
Definition outside_run rb ep b z := (b = rb -> ~ (0 <= z < 16)) /\ outside_errno_bytes ep b z.

Theorem refresh_run_frame jm original rb eb eo out (R : mpred) :
  ((errno_bytes eb eo * dry_slice original Tsh (rb,0) 16) * R)%logic (m_phi jm) ->
  Mem.unchanged_on (outside_run rb (Vptr eb eo)) (m_dry jm) out ->
  Mem.mem_access out = Mem.mem_access (m_dry jm) ->
  exists after, m_dry after = out /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (R * (dry_slice out Tsh (rb,0) 16 * TT))%logic (m_phi after).
Proof.
  intros (owned & frame & Joined & (cell & slot & Parts & Bytes & Slice) & Resources) Same Access.
  set (P := outside_run rb (Vptr eb eo)).
  assert (Range : forall b z, {P b z} + {adr_range (rb,0) 16 (b,z) \/ adr_range (eb,Ptrofs.unsigned eo) 4 (b,z)}).
  { intros b z. destruct (adr_range_dec (rb,0) 16 (b,z)) as [Here|Away]; [now right; left|].
    destruct (adr_range_dec (eb,Ptrofs.unsigned eo) 4 (b,z)) as [Here|Other]; [now right; right|].
    left. split; [intros -> Inside; apply Away; now split|].
    intros ofs Ptr Inside. injection Ptr as <- <-. apply Other. now split. }
  assert (Dec : forall b z, {P b z} + {~ P b z}).
  { intros b z. destruct (Range b z) as [Safe|Inside]; [now left|right].
    unfold adr_range in Inside. cbn [fst snd] in Inside. intros [Away Err].
    destruct Inside as [[-> Bound]|[-> Bound]]; [exact (Away eq_refl Bound)|exact (Err eo eq_refl Bound)]. }
  assert (Write : forall b pos, ~ P b pos -> writable (b,pos) owned).
  { intros b pos Changed. destruct (Range b pos) as [Safe|[Here|Here]]; [contradiction| |].
    - eapply writable_join; [exists cell; exact (join_comm Parts)|].
      specialize (Slice (b, pos)). unfold jam in Slice. simpl in Slice.
      rewrite if_true in Slice by exact Here.
      destruct Slice as [rd Cell]. unfold writable. simpl. rewrite Cell. split; [exact WritevMemory.writable_errno_share|exact I].
    - eapply writable_join; [exists slot; exact Parts|].
      destruct Here as [Equal Bounds]. cbn [fst snd] in *. subst b.
      pose proof (VALspec_range_bytes_writable _ _ _ _ writable_Ews Bytes (pos - Ptrofs.unsigned eo)
        ltac:(cbn; lia)) as At. unfold adr_add in At. cbn [fst snd] in At.
      now replace (Ptrofs.unsigned eo + (pos - Ptrofs.unsigned eo)) with pos in At by lia. }
  destruct (unchanged_preserves_private_frame P Dec _ _ _ _ Same ltac:(intros; now rewrite Access) Joined Write)
    as (after & rest & Dry & _ & Ghost & Together & _ & _ & Updated).
  assert (Run : owns_slice out rest Tsh (rb,0) 16).
  { intros [b pos] Inside. rewrite Updated by (intros [Away _]; exact (Away (eq_sym (proj1 Inside)) (proj2 Inside))).
    specialize (Slice (b,pos)). unfold jam in Slice. simpl in Slice. rewrite if_true in Slice by exact Inside.
    destruct Slice as (rd & At). pose proof (resource_at_join _ _ _ (b,pos) (join_comm Parts)) as J. rewrite At in J.
    unfold inflate_store. rewrite resource_at_make_rmap. inv J;
      match goal with J : join Tsh _ ?sh |- _ => exists sh; split; [eexists; exact J|] end;
      (unfold value_resource; destruct (readable_share_dec _); [f_equal; apply proof_irr|contradiction]). }
  destruct (split_dry_slice _ _ _ _ _ readable_share_top Run) as (act & tail & JA & DA & _).
  exists after. refine (conj Dry (conj Ghost _)).
  exists frame, rest. split; [exact (join_comm Together)|]. split; [exact Resources|].
  exists act,tail. exact (conj JA (conj DA I)).
Qed.
