From VST.floyd Require Import proofauto nested_loadstore loadstore_field_at.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Memdata.
From SemFlow Require ScalarStore WritevMemory.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

(* Focus a field for the concrete store and restore the enclosing data_at
   with the updated reptype. The ordinary caller frame is separate from
   the wand supplied by Floyd's nested-field ramification lemma. *)
Theorem store_owned_scalar_field {cs : compspecs} jm t path ch (contents : reptype t)
    (new : reptype (nested_field_type t path)) (v p : val) R :
  field_compatible t path p -> access_mode (nested_field_type t path) = By_value ch ->
  type_is_volatile (nested_field_type t path) = false ->
  JMeq new v -> tc_val (nested_field_type t path) v -> decode_val ch (encode_val ch v) = v ->
  app_pred (data_at Tsh t contents p * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev ch (m_dry jm) (field_address t path p) v = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t (upd_reptype t path contents new) p * R)%logic (m_phi after).
Proof.
  intros Compatible Mode Nonvolatile New Typed RoundTrip Owned.
  destruct (nested_field_ramif_store Tsh t nil path contents new v p
    ltac:(now rewrite app_nil_r) New) as (field_value & FieldValue & Focus).
  revert Focus FieldValue. revert field_value. rewrite app_nil_r. intros field_value Focus FieldValue.
  fold data_at in Focus.
  set (restore := (field_at Tsh t path field_value p -* data_at Tsh t (upd_reptype t path contents new) p)%logic) in *.
  rewrite field_at__data_at_ in Focus.
  assert (app_pred (data_at_ Tsh (nested_field_type t path) (field_address t path p) * (restore * R))%logic
    (m_phi jm)) as Focused.
  { eapply WritevMemory.use_derives; [|exact Owned]. rewrite <- sepcon_assoc.
    apply sepcon_derives; [exact Focus | apply VST.msl.seplog.derives_refl]. }
  assert (type_is_by_value (nested_field_type t path) = true) as Scalar.
  { eapply access_mode_by_value'; exact Mode. }
  destruct (ScalarStore.scalar_store jm _ ch _ field_value _ _ Vundef v Mode Nonvolatile
      (JMeq_sym (by_value_default_val _ Scalar)) (JMeq_sym FieldValue) Typed RoundTrip Focused)
    as (after & Store & Ghost & Updated).
  exists after. split; [exact Store | split; [exact Ghost |]].
  eapply WritevMemory.use_derives; [|exact Updated].
  rewrite <- sepcon_assoc, <- field_at_data_at. apply sepcon_derives; [|apply VST.msl.seplog.derives_refl].
  apply modus_ponens_wand.
Qed.
