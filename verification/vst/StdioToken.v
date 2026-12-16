From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.

From VST.veric Require Import ghosts compcert_rmaps juicy_mem juicy_extspec semax_lemmas.

Local Transparent mpred Nveric Sveric.

(* Slot zero is reserved for VST's has_ext. An exclusive token at a
   different slot can record a live stream and its contents/state. *)
Definition stdio_at {A : Type} (slot : nat) (handle : val) (state : A) : mpred :=
  excl (S slot) (handle, state).

Theorem stdio_update_preserves_frame {A} jm slot handle (old new : A) R :
  (stdio_at slot handle old * R)%logic (m_phi jm) ->
  exists jm', jm_update jm jm' /\ (stdio_at slot handle new * R)%logic (m_phi jm').
Proof.
  intro Owned.
  assert (Update : own.bupd (stdio_at slot handle new * R)%logic (m_phi jm)).
  { eapply derives_trans with (Q := (own.bupd (stdio_at slot handle new) * R)%logic).
    - apply sepcon_derives; [apply exclusive_update | apply derives_refl].
    - apply own.bupd_frame_r.
    - exact Owned. }
  destruct (bupd_jm_bupd jm _ _ Update (own.joins_approx_core (m_phi jm)))
    as (jm' & Updated & Post & _).
  exists jm'. auto.
Qed.
