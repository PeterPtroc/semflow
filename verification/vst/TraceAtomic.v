From Coq Require Import Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceRecordProof.
From SemFlow Require ProcessLinuxFile ProcessPublication ScalarStore SharedStoreView TraceLockComposition WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.

Definition trace_count_offset := Ptrofs.repr 788.
Definition trace_acquire_call sg args ret cc b k m :=
  syscall "__atomic_load_4"%string sg args ret cc [Vptr b trace_count_offset; int_arg 2] k m.
Definition trace_release_call sg args ret cc b index k m :=
  syscall "__atomic_store_4"%string sg args ret cc
    [Vptr b trace_count_offset; vint index; int_arg 3] k m.

Local Lemma count_field_address jm b index F :
  app_pred (trace_count (Vptr b Ptrofs.zero) index * F)%logic (m_phi jm) ->
  field_compatible t_shared count_path (Vptr b Ptrofs.zero) /\
  count_address (Vptr b Ptrofs.zero) = Vptr b trace_count_offset.
Proof.
  intro Owned. unfold trace_count in Owned.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_shared count_path
    (vint index) (Vptr b Ptrofs.zero)) Owned) as Facts.
  destruct Facts as (part & rest & _ & [Compatible _] & _). split; [exact Compatible |].
  unfold count_address. rewrite field_compatible_field_address by exact Compatible. reflexivity.
Qed.

Local Lemma owned_count_scalar jm b i F :
  app_pred (trace_count (Vptr b Ptrofs.zero) i * F)%logic (m_phi jm) ->
  app_pred (data_at Tsh tuint (vint i) (Vptr b trace_count_offset) * F)%logic (m_phi jm).
Proof.
  intro Owned. destruct (count_field_address jm b i F Owned) as (Compatible & Address).
  unfold trace_count in Owned. rewrite field_at_data_at in Owned. unfold count_address in Address.
  rewrite Address in Owned. exact Owned.
Qed.

(* Realize the Floyd acquire-load contract using the same read as the
   selected process in the scheduler. The shared snapshot stays current. *)
Theorem scheduled_trace_count_acquire w now sleeps out self p sg args ret cc b k archived jm view index F after :
  PTree.get self (processes w) = Some p ->
  life p = Running (trace_acquire_call sg args ret cc b k archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  app_pred (trace_count (Vptr b Ptrofs.zero) index * F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after ->
  after = file_host (timed_host (update_life w self p (Running (Returnstate (vint index) k (m_dry jm)))) now sleeps) out.
Proof.
  intros Found At Map Imported Own Step.
  pose proof (ScalarStore.load_owned_scalar jm tuint Mint32 (Vptr b trace_count_offset) (vint index) F
    (vint index) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) (owned_count_scalar _ _ _ _ Own)) as Value.
  inversion Step as [start next out' event Timed |]; subst. inversion Timed; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (program & Linked & Schedule) end.
  inversion Schedule as [world reduced pid proc original synced event flow region Lookup Running Import Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = trace_acquire_call sg args ret cc b k archived) as -> by congruence.
  cbn [state_mem trace_acquire_call syscall] in Import. rewrite Map, Imported in Import. assert (synced = m_dry jm) by congruence. subst synced.
  cbn [trace_acquire_call syscall with_mem] in Reduce.
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  match goal with Read : Mem.loadv _ _ _ = Some (Vint ?word) |- _ => assert (Vint word = vint index) as Same by congruence end.
  rewrite Same in Export |- *. cbn [reconcile state_mem] in Export.
  rewrite Map, (shared_snapshot_round_trip _ _ _ Imported) in Export.
  assert (region = mapping reduced) as -> by congruence. now destruct reduced.
Qed.

(* The adapter requires ownership of the complete record before publishing
   its index. The VST store updates only trace_count and keeps the slot and
   any caller frame. The scheduler writes back these very same bytes. *)
Theorem scheduled_trace_count_publish w now sleeps out self p sg args ret cc b k archived jm view index
    actor id pid ev result kind na nb F after :
  let ptr := Vptr b Ptrofs.zero in
  let slot := record_slot ptr index actor id pid ev result kind na nb in
  PTree.get self (processes w) = Some p ->
  life p = Running (trace_release_call sg args ret cc b (index + 1) k archived) ->
  mapping w = Some view -> shared_block view = b ->
  792 <= Z.of_nat (List.length (shared_bytes view)) ->
  0 <= index < trace_cap -> import_shared (Some view) archived = Some (m_dry jm) ->
  app_pred (trace_count ptr index * (slot * F))%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after ->
  exists final new_view,
    after = file_host (timed_host (update_life (replace_mapping w new_view) self p
      (Running (Returnstate Vundef k (m_dry final)))) now sleeps) out /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ List.length (shared_bytes new_view) = List.length (shared_bytes view) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (trace_count ptr (index + 1) * (slot * F))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (index + 1)).
Proof.
  cbn zeta. intros Found At Map Shared Bounds Index Imported Own Step.
  set (keep := (record_slot (Vptr b Ptrofs.zero) index actor id pid ev result kind na nb * F)%logic) in *.
  destruct (count_field_address jm b index keep Own) as (Compatible & Address).
  pose proof (owned_count_scalar jm b index keep Own) as Scalar.
  destruct (ScalarStore.scalar_store jm tuint Mint32 (vint index) (vint (index+1)) (Vptr b trace_count_offset) keep
    (vint index) (vint (index+1)) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (decode_encode_val_general (Vint (Int.repr (index+1))) Mint32 Mint32) Scalar) as (final & Store & Ghost & Updated).
  cbn [Mem.storev] in Store.
  destruct (SharedStoreView.scalar_store_synchronizes_view view archived (m_dry jm) (m_dry final) Mint32 b
    (Ptrofs.unsigned trace_count_offset) (vint (index+1)) Imported Store) as (new_view & WriteBack & Current & SameBlock & Length).
  pose proof (TraceLockComposition.file_process_step _ _ _ _ Step) as Fragment.
  assert (Publication : ProcessPublication.at_release_store w self b trace_count_offset (Int.repr (index+1))).
  { exists p, sg, args, ret, cc, k, archived. exact (conj Found At). }
  assert (Visible : forall reader synced,
    import_shared (mapping (TraceLockComposition.process_host after)) reader = Some synced ->
    Mem.load Mint32 synced b 788 = Some (vint (index + 1))).
  { intros reader synced Import.
    exact (ProcessPublication.production_release_visible _ w self b trace_count_offset (Int.repr (index+1))
      CStep (TraceLockComposition.process_host after) view reader synced Fragment Publication Map Shared Bounds Import). }
  inversion Step as [start next out' event Timed |]; subst. inversion Timed; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (program & Linked & Schedule) end.
  inversion Schedule as [world reduced pid' proc original synced event flow region Lookup Running Import Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  rewrite At in Running. injection Running as Same. subst original.
  cbn [state_mem trace_release_call syscall] in Import. rewrite Map, Imported in Import. assert (synced = m_dry jm) by congruence. subst synced.
  cbn [trace_release_call syscall with_mem] in Reduce.
  destruct (ProcessPublication.reduction_release_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reduce)
    as (_ & -> & dry & Stored & ->).
  unfold vint in Store. rewrite Store in Stored. injection Stored as Dry. subst dry.
  cbn [reconcile state_mem] in Export. rewrite Map, WriteBack in Export.
  assert (region = Some new_view) as -> by congruence.
  exists final, new_view. split; [reflexivity |]. split; [exact Current |].
  split; [congruence |]. split; [exact Length |]. split; [exact Ghost |]. split.
  - unfold trace_count. rewrite field_at_data_at. unfold count_address in Address. now rewrite Address.
  - intros reader synced Loaded. exact (Visible reader synced Loaded).
Qed.
