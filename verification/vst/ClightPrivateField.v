From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Memdata.
From SemFlow Require Import ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ProcessPrivateStore ScalarFieldStore.

Local Open Scope logic.

(* Realize a Floyd field update as a scheduled assignment. A stack block
   stays private, so exporting this assignment cannot change the mapping. *)
Theorem private_field_assignment {cs : compspecs} ge f k ve te jm view b ofs address t path chunk
    (contents : reptype t) (new : reptype (nested_field_type t path)) lhs rhs raw value frame :
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  field_compatible t path (Vptr b ofs) -> field_address t path (Vptr b ofs) = Vptr b address ->
  typeof lhs = nested_field_type t path -> access_mode (typeof lhs) = By_value chunk ->
  type_is_volatile (typeof lhs) = false ->
  @Clight.eval_lvalue ge ve te (m_dry jm) lhs b address Full ->
  @Clight.eval_expr ge ve te (m_dry jm) rhs raw ->
  Cop.sem_cast raw (typeof rhs) (typeof lhs) (m_dry jm) = Some value ->
  JMeq new value -> tc_val (typeof lhs) value -> decode_val chunk (encode_val chunk value) = value ->
  app_pred (data_at Tsh t contents (Vptr b ofs) * frame)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step ge (State f (Sassign lhs rhs) k ve te (m_dry jm), Some view) E0
      (State f Sskip k ve te (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t (upd_reptype t path contents new) (Vptr b ofs) * frame)%logic (m_phi after).
Proof.
  intros Private Synced Compatible Address LhsType Mode Nonvolatile Lvalue Rvalue Cast Repr Typed Encoding Owned.
  rewrite LhsType in Mode, Nonvolatile, Typed.
  destruct (ScalarFieldStore.store_owned_scalar_field jm t path chunk contents new value (Vptr b ofs) frame
    Compatible Mode Nonvolatile Repr Typed Encoding Owned) as (after & Store & Ghost & Updated).
  rewrite Address in Store. cbn [Mem.storev] in Store.
  assert (Current : import_shared (Some view) (m_dry after) = Some (m_dry after)).
  { eapply ProcessPrivateStore.private_store_keeps_import; eassumption. }
  exists after. split; [|exact (conj Current (conj Ghost Updated))].
  apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Synced | |].
  - eapply ClightLocal.step_assign with (loc := b) (ofs := address) (bf := Full) (v2 := raw) (v := value);
      [exact Lvalue | exact Rvalue | exact Cast |].
    rewrite LhsType. eapply assign_loc_value with (chunk := chunk); [exact Mode | exact Store].
  - exact (shared_snapshot_round_trip _ _ _ Current).
Qed.
