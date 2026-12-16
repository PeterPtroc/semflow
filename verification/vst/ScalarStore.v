From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_lemmas semax_straight.
From VST.veric Require juicy_base.
From compcert Require Import Memdata.
From SemFlow Require WritevMemory.

Local Import juicy_base.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Lemma load_owned_scalar {cs : compspecs} jm t ch p v R (contents : reptype t) :
  access_mode t = By_value ch -> type_is_volatile t = false ->
  type_is_by_value t = true -> JMeq v contents -> v <> Vundef ->
  (data_at Tsh t contents p * R)%logic (m_phi jm) -> Mem.loadv ch (m_dry jm) p = Some v.
Proof.
  intros Mode Nonvolatile ByValue Eq Defined Own.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  pose proof (proj1 Fit) as IsPtr. destruct p as [| | | | |b ofs]; try contradiction.
  cbn [Mem.loadv]. apply (WritevMemory.readable_mapsto_load jm Tsh t);
    try assumption; [apply readable_share_top |].
  eapply WritevMemory.from_frame; [|exact Own].
  rewrite (mapsto_data_at' Tsh t v contents (Vptr b ofs) ByValue Nonvolatile Fit Eq).
  apply VST.msl.seplog.derives_refl.
Qed.

(* Realize an external call's scalar write in juicy memory, allowing an
   uninitialized old value. The call must own the full destination cell. *)
Lemma scalar_store {cs : compspecs} jm t ch old new p R (v_old v_new : val) :
  access_mode t = By_value ch -> type_is_volatile t = false ->
  JMeq v_old old -> JMeq v_new new -> tc_val t v_new ->
  decode_val ch (encode_val ch v_new) = v_new ->
  (data_at Tsh t old p * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev ch (m_dry jm) p v_new = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh t new p * R)%logic (m_phi after).
Proof.
  intros Mode Nonvolatile Old New TypeOK RoundTrip Own.
  assert (Scalar : type_is_by_value t = true) by (destruct t; simpl in Mode |- *; try discriminate; reflexivity).
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  pose proof (proj1 Fit) as IsPtr.
  destruct p as [| | | | |b ofs]; try contradiction.
  rewrite <- (@mapsto_data_at' cs Tsh t v_old old (Vptr b ofs) Scalar Nonvolatile Fit Old) in Own.
  destruct Own as (cell & frame & Joined & Cell & Frame).
  unfold mapsto in Cell. rewrite Mode, Nonvolatile in Cell.
  destruct (readable_share_dec Tsh) as [Read|NoRead]; [|contradiction NoRead; apply readable_share_top].
  assert (Stored : exists v, res_predicates.address_mapsto ch v Tsh (b, Ptrofs.unsigned ofs) cell).
  { destruct Cell as [[? Carries] | [_ [w Carries]]]; eauto. }
  destruct Stored as (v & Carries).
  assert ((res_predicates.address_mapsto ch v Tsh (b, Ptrofs.unsigned ofs) *
           exactly frame)%logic (m_phi jm)) as Framed.
  { exists cell, frame. split; [exact Joined |]. split; [exact Carries |].
    exists frame. split; [constructor 2 | reflexivity]. }
  destruct (address_mapsto_can_store jm ch v Tsh WritevMemory.writable_errno_share b ofs
    v_new frame Framed RoundTrip) as (m' & Store & After).
  exists (store_juicy_mem jm m' ch b (Ptrofs.unsigned ofs) v_new Store).
  split; [exact Store |]. split.
  { simpl m_phi. unfold inflate_store. apply ghost_of_make_rmap. }
  rewrite <- (@mapsto_data_at' cs Tsh t v_new new (Vptr b ofs) Scalar Nonvolatile Fit New).
  destruct After as (cell' & frame' & Joined' & Cell' & y & Age & Ext).
  exists cell', frame'. split; [exact Joined' |]. split.
  - unfold mapsto. rewrite Mode, Nonvolatile. destruct (readable_share_dec Tsh); [|contradiction].
    left. split; [exact TypeOK | exact Cell'].
  - eapply pred_upclosed; [exact Ext |]. eapply pred_nec_hereditary; eauto.
Qed.
