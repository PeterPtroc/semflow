From Coq Require Import Lia.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem juicy_mem_lemmas semax_call.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigOwned.
From SemFlow Require WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.

(* The application heap records the block and the size returned by libc.
   Deallocation accepts only the base of a live allocation or NULL. *)
Inductive libc_free : list IdAllocation -> mem -> val -> list IdAllocation -> mem -> Prop :=
| FreeNull ids m : libc_free ids m nullval ids m
| FreeLive left a right m m' :
    0 < id_size a ->
    Mem.free m (id_block a) 0 (id_size a) = Some m' ->
    libc_free (left ++ a :: right) m (id_pointer a) (left ++ right) m'.

Definition free_external : Clight.fundef := External EF_free [tptr tvoid] tvoid cc_default.
Definition free_request ptr k m := Clight.Callstate free_external [ptr] k m.

Theorem free_external_generated : PTree.get _free (prog_defmap ConfigClight.prog) = Some (Gfun free_external).
Proof. vm_compute. reflexivity. Qed.

Inductive free_call : list IdAllocation -> Clight.state -> list IdAllocation -> Clight.state -> Prop :=
| ExecFree ids ids' k m m' ptr :
    libc_free ids m ptr ids' m' ->
    free_call ids (free_request ptr k m)
      ids' (Clight.Returnstate Vundef k m').

Local Transparent mpred Nveric Sveric memory_block.

Lemma allocation_at_range a : 0 < id_size a ->
  allocation_at a |-- res_predicates.VALspec_range (id_size a) Tsh (id_block a, 0).
Proof.
  intro Size. unfold allocation_at, id_pointer, memory_block, mapsto_memory_block.memory_block.
  rewrite Ptrofs.unsigned_zero, SeparationLogic.derives_eq. intros phi (Fits & Owned).
  change (0 + id_size a < Ptrofs.modulus) in Fits.
  rewrite mapsto_memory_block.memory_block'_eq in Owned by (rewrite ?Z2Nat.id; lia).
  unfold mapsto_memory_block.memory_block'_alt in Owned.
  rewrite Z2Nat.id in Owned by lia. rewrite Coqlib2.if_true in Owned by apply readable_share_top.
  exact Owned.
Qed.

(* Derive the dry permission from VST's full share, then keep the framed
   resources after calling Mem.free. Updating the external-state token for
   the heap table is a separate obligation of the system-wide oracle. *)
Theorem free_call_preserves_frame jm a ids R k :
  0 < id_size a ->
  (allocation_at a * R)%logic (m_phi jm) ->
  exists m' (Released : Mem.free (m_dry jm) (id_block a) 0 (id_size a) = Some m'),
    free_call (a :: ids)
      (free_request (id_pointer a) k (m_dry jm))
      ids (Clight.Returnstate Vundef k m') /\
    R (m_phi (free_juicy_mem jm m' (id_block a) 0 (id_size a) Released)).
Proof.
  intros Size Own. apply allocation_at_range in Size as Range.
  assert ((res_predicates.VALspec_range (id_size a) Tsh (id_block a, 0) * R)%logic (m_phi jm)) as Framed.
  { eapply WritevMemory.use_derives; [apply sepcon_derives; [exact Range | apply derives_refl] | exact Own]. }
  destruct Framed as (part & frame & Joined & Owned & Frame).
  destruct (VALspec_range_free _ _ _ _ Owned ltac:(exists frame; exact Joined)) as (m' & Released).
  exists m', Released. split.
  - constructor. exact (FreeLive [] a ids _ _ Size Released).
  - eapply pred_upclosed; [|exact Frame]. eapply (@juicy_free_lemma' jm (id_block a) 0 (id_size a) m' part frame R Released).
    + replace (id_size a - 0) with (id_size a) by lia. now exists part, frame.
    + now replace (id_size a - 0) with (id_size a) by lia.
    + exact Joined.
Qed.

Theorem free_call_other_block ids before ids' after pr peer ofs n :
  libc_free ids before pr ids' after ->
  (forall a, In a ids -> pr = id_pointer a -> id_block a <> peer) ->
  Mem.loadbytes after peer ofs n = Mem.loadbytes before peer ofs n.
Proof.
  intros Release Other. inversion Release; subst; [reflexivity |].
  eapply Mem.loadbytes_free; [eassumption | left]. symmetry. apply Other; [| reflexivity].
  apply in_or_app. right. now left.
Qed.
