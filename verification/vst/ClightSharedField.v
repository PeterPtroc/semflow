From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Memdata.
From SemFlow Require Import ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ScalarFieldStore SharedStoreView.

Local Open Scope logic.

(* Realize the Floyd field update in the process view and publish the
   resulting bytes. The field and its frame use the same juicy memory. *)
Theorem shared_field_assignment {cs : compspecs} ge f k ve te jm view b ofs address t path chunk
    (contents : reptype t) (new : reptype (nested_field_type t path)) lhs rhs raw value frame :
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  field_compatible t path (Vptr b ofs) -> field_address t path (Vptr b ofs) = Vptr b address ->
  typeof lhs = nested_field_type t path -> access_mode (typeof lhs) = By_value chunk ->
  type_is_volatile (typeof lhs) = false ->
  @Clight.eval_lvalue ge ve te (m_dry jm) lhs b address Full ->
  @Clight.eval_expr ge ve te (m_dry jm) rhs raw ->
  Cop.sem_cast raw (typeof rhs) (typeof lhs) (m_dry jm) = Some value ->
  JMeq new value -> tc_val (typeof lhs) value -> decode_val chunk (encode_val chunk value) = value ->
  app_pred (data_at Tsh t contents (Vptr b ofs) * frame)%logic (m_phi jm) ->
  exists after next,
    ordinary_view_step ge (State f (Sassign lhs rhs) k ve te (m_dry jm), Some view) E0
      (State f Sskip k ve te (m_dry after), Some next) /\
    Mem.store chunk (m_dry jm) b (Ptrofs.unsigned address) value = Some (m_dry after) /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t (upd_reptype t path contents new) (Vptr b ofs) * frame)%logic (m_phi after).
Proof.
  intros Synced Compatible Address LhsType Mode Nonvolatile Lvalue Rvalue Cast Repr Typed Encoding Owned.
  rewrite LhsType in Mode, Nonvolatile, Typed.
  destruct (ScalarFieldStore.store_owned_scalar_field jm t path chunk contents new value (Vptr b ofs) frame
    Compatible Mode Nonvolatile Repr Typed Encoding Owned) as (after & Store & Ghost & Updated).
  rewrite Address in Store. cbn [Mem.storev] in Store.
  destruct (SharedStoreView.scalar_store_synchronizes_view view (m_dry jm) (m_dry jm) (m_dry after)
    chunk b (Ptrofs.unsigned address) value Synced Store) as (next & Export & Current & Mapped & Size).
  exists after, next. split; [|exact (conj Store (conj Current (conj Mapped (conj Size (conj Ghost Updated)))))].
  apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Synced | |exact Export].
  eapply ClightLocal.step_assign with (loc := b) (ofs := address) (bf := Full) (v2 := raw) (v := value);
    [exact Lvalue | exact Rvalue | exact Cast |].
  rewrite LhsType. eapply assign_loc_value with (chunk := chunk); [exact Mode | exact Store].
Qed.
