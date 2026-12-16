From Coq Require Import Lia.
From VST.floyd Require Import proofauto field_at_wand.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Memdata.
From SemFlow Require ScalarStore WritevMemory.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

(* Focus on the selected cell using Floyd's array-with-hole frame, apply the
   existing scalar store, and close the hole with the new cell value. *)
Theorem store_owned_array_cell {cs : compspecs} jm t ch n (xs : list (reptype t)) p i
    (new : reptype t) (v_old v_new : val) R :
  0 <= i < n -> access_mode t = By_value ch -> type_is_volatile t = false ->
  JMeq v_old (Znth i xs) -> JMeq v_new new -> tc_val t v_new ->
  decode_val ch (encode_val ch v_new) = v_new ->
  (data_at Tsh (tarray t n) xs p * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev ch (m_dry jm) (field_address (tarray t n) [ArraySubsc i] p) v_new = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    (data_at Tsh (tarray t n) (upd_Znth i xs new) p * R)%logic (m_phi after).
Proof.
  intros Index Mode Nonvolatile Old New Typed RoundTrip Owned.
  set (dst := field_address (tarray t n) [ArraySubsc i] p).
  set (hole := SingletonHole.array_with_hole Tsh t i n xs p).
  assert (Focused : (data_at Tsh t (Znth i xs) dst * (hole * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    rewrite <- VST.msl.seplog.sepcon_assoc. apply sepcon_derives;
      [now apply SingletonHole.array_with_hole_intro | apply VST.msl.seplog.derives_refl]. }
  destruct (ScalarStore.scalar_store jm t ch (Znth i xs) new dst (hole * R)%logic v_old v_new
    Mode Nonvolatile Old New Typed RoundTrip Focused) as (after & Store & Ghost & Updated).
  exists after. split; [exact Store | split; [exact Ghost |]].
  eapply WritevMemory.use_derives; [|exact Updated].
  rewrite <- VST.msl.seplog.sepcon_assoc. apply sepcon_derives;
    [apply SingletonHole.array_with_hole_elim | apply VST.msl.seplog.derives_refl].
Qed.
