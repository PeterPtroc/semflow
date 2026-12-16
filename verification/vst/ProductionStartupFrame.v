From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto freezer.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_lemmas compcert_rmaps res_predicates.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight InitialMemoryFrame ProductionMemoryFrame.
From SemFlow Require ConfigInit ConfigNumber ConfigWords Input MainInput MainClose MainReapFinish MainSharedInit MainWait
  ProductionMainInitialize ProductionMainMap ProductionMainOutput ProductionMainRead ProductionMainReject
  ProductionMainSignal ProductionReaderStart ProductionSignalSetup ProgramLink WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.

Local Lemma take_two {A : Type} (x y : A) l :
  In x l -> In y l -> x <> y -> exists tail, Permutation l (x :: y :: tail).
Proof.
  intros First Next Different. apply in_split in First as (pre & post & ->).
  pose proof (Permutation_sym (Permutation_middle pre post x)) as Move.
  apply (Permutation_in _ Move) in Next. destruct Next as [Same|Next]; [contradiction|].
  apply in_split in Next as (left & right & Split). exists (left ++ right).
  eapply Permutation_trans; [exact Move|]. apply perm_skip. rewrite Split. apply Permutation_sym, Permutation_middle.
Qed.

Theorem caller_startup_slices program le original action rb flag info :
  ProgramLink.linked = Some program ->
  PTree.get _action le = Some (action, ProductionSignalSetup.action_type) ->
  PTree.get _run le = Some (rb, MainClose.t_run) ->
  PTree.get _all_reaped le = Some (flag, tbool) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  exists R, ProductionReaderStart.main_caller_storage (globalenv program) le original =
    (dry_slice original Tsh (action, 0) 152 * (dry_slice original Tsh (rb, 0) 16 *
      (dry_slice original Tsh (flag, 0) 1 * (dry_slice original Tsh (info, 0) 128 * R))))%logic.
Proof.
  intros Linked Action Run Flag Info.
  destruct (ProductionMainOutput.linked_open_output_entry _ Linked) as (_ & _ & InfoSize).
  destruct (ProductionMainSignal.linked_main_signal_sites _ Linked) as (_ & _ & _ & _ & ActionSize & _).
  destruct (ProductionMainReject.linked_main_cleanup_sizes _ Linked) as (_ & RunSize & FlagSize).
  destruct (take_two (_action, (action, ProductionSignalSetup.action_type)) (_run, (rb, MainClose.t_run))
    (ProductionReaderStart.caller_bindings le)
    ltac:(apply ProductionReaderStart.caller_bindings_spec; split; [exact Action|discriminate])
    ltac:(apply ProductionReaderStart.caller_bindings_spec; split; [exact Run|discriminate]) ltac:(discriminate))
    as (tail & Move).
  assert (Member : In (_all_reaped, (flag, tbool)) tail).
  { assert (InAll : In (_all_reaped, (flag, tbool)) (ProductionReaderStart.caller_bindings le))
      by (apply ProductionReaderStart.caller_bindings_spec; split; [exact Flag|discriminate]).
    apply (Permutation_in _ Move) in InAll. destruct InAll as [Bad|[Bad|Here]]; [discriminate Bad|discriminate Bad|exact Here]. }
  apply in_split in Member as (l & r & ->).
  pose proof (Permutation_trans Move (perm_skip _ (perm_skip _ (Permutation_sym (Permutation_middle l r (_all_reaped, (flag, tbool))))))) as All.
  assert (Member : In (_input_info, (info, MainInput.t_stat)) (l ++ r)).
  { assert (InAll : In (_input_info, (info, MainInput.t_stat)) (ProductionReaderStart.caller_bindings le))
      by (apply ProductionReaderStart.caller_bindings_spec; split; [exact Info|discriminate]).
    apply (Permutation_in _ All) in InAll. destruct InAll as [Bad|[Bad|[Bad|Here]]]; try discriminate Bad. exact Here. }
  apply in_split in Member as (a & b & Split). rewrite Split in All.
  pose proof (Permutation_trans All (perm_skip _ (perm_skip _ (perm_skip _ (Permutation_sym
    (Permutation_middle a b (_input_info, (info, MainInput.t_stat)))))))) as Full.
  unfold ProductionReaderStart.main_caller_storage, ProductionReaderStart.main_caller_slices.
  rewrite (fold_right_sepcon_permutation _ _ (Permutation_map (slice_predicate original)
    (Permutation_map (ProductionReaderStart.caller_binding_slice (globalenv program)) Full))).
  rewrite <- ActionSize, <- RunSize, <- FlagSize, <- InfoSize. eexists. reflexivity.
Qed.

#[local] Existing Instance MainWait.CompSpecs.
Lemma caller_flag_cell original flag w :
  Mem.load Mbool original flag 0 = Some (Vint Int.zero) -> dry_slice original Tsh (flag, 0) 1 w ->
  MainReapFinish.reaped_flag flag false w.
Proof.
  intros Load Bytes. change (data_at Tsh tbool (Vint Int.zero) (Vptr flag Ptrofs.zero) w).
  assert (Fit : field_compatible tbool [] (Vptr flag Ptrofs.zero)).
  { unfold field_compatible, align_compatible, size_compatible. repeat split; try exact I; try reflexivity;
      try (apply la_env_cs_sound; reflexivity); vm_compute; auto. }
  rewrite <- (mapsto_data_at' Tsh tbool (Vint Int.zero) (Vint Int.zero) _ eq_refl eq_refl Fit (JMeq_refl _)).
  eapply dry_slice_scalar; [reflexivity|reflexivity|apply readable_share_top| |exact Load|exact Bytes].
  now left.
Qed.

Local Lemma startup_range action eb eo b pos :
  {ProductionMainMap.startup_untouched action (Vptr eb eo) b pos} +
  {adr_range (action, 0) 152 (b, pos) \/ adr_range (eb, Ptrofs.unsigned eo) 4 (b, pos)}.
Proof.
  destruct (adr_range_dec (action, 0) 152 (b, pos)) as [Here|Away]; [now right; left|].
  destruct (adr_range_dec (eb, Ptrofs.unsigned eo) 4 (b, pos)) as [Here|Other]; [now right; right|].
  left. split.
  - intros -> Inside. apply Away. now split.
  - intros ofs Ptr Inside. injection Ptr as <- <-. apply Other. now split.
Qed.

Local Lemma startup_written action eb eo b pos :
  adr_range (action, 0) 152 (b, pos) \/ adr_range (eb, Ptrofs.unsigned eo) 4 (b, pos) ->
  ~ ProductionMainMap.startup_untouched action (Vptr eb eo) b pos.
Proof.
  unfold adr_range. cbn [fst snd]. intros [[Same Range]|[Same Range]] [Outside Err]; subst b.
  - exact (Outside eq_refl Range).
  - exact (Err eo eq_refl Range).
Qed.

Definition errno_bytes eb eo : mpred := VALspec_range 4 Ews (eb, Ptrofs.unsigned eo).

Lemma errno_bytes_access jm eb eo R :
  (align_chunk Mint32 | Ptrofs.unsigned eo) -> (errno_bytes eb eo * R)%logic (m_phi jm) ->
  Mem.valid_access (m_dry jm) Mint32 eb (Ptrofs.unsigned eo) Writable.
Proof.
  intros Align (cell & rest & Joined & Bytes & _). split; [|exact Align].
  intros pos Range. apply writable_perm. eapply writable_join; [exists rest; exact Joined|].
  change (Ptrofs.unsigned eo <= pos < Ptrofs.unsigned eo + 4) in Range.
  pose proof (VALspec_range_bytes_writable _ _ _ _ writable_Ews Bytes (pos - Ptrofs.unsigned eo)
    ltac:(cbn; lia)) as At. unfold adr_add in At. cbn [fst snd] in At.
  now replace (Ptrofs.unsigned eo + (pos - Ptrofs.unsigned eo)) with pos in At by lia.
Qed.

Theorem startup_preserves_resources parsed ready action ep errno original (R : mpred) :
  (forall ofs, ep <> Vptr action ofs) ->
  Mem.unchanged_on (ProductionMainMap.startup_untouched action ep) (m_dry parsed) ready ->
  (forall b ofs k, PMap.get b (Mem.mem_access ready) ofs k = PMap.get b (Mem.mem_access (m_dry parsed)) ofs k) ->
  ((ConfigNumber.errno_at ep errno * dry_slice original Tsh (action, 0) 152) * R)%logic (m_phi parsed) ->
  exists jm eb eo, m_dry jm = ready /\ level jm = level parsed /\ ghost_of (m_phi jm) = ghost_of (m_phi parsed) /\
    ep = Vptr eb eo /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\ (R * (errno_bytes eb eo * (memory_block Tsh 152 (Vptr action Ptrofs.zero) * TT)))%logic (m_phi jm).
Proof.
  intros Apart Same Access (owned & frame & Joined & (cell & slot & Parts & Err & Slice) & Resources).
  unfold ConfigNumber.errno_at in Err. assert (Ptr : isptr ep).
  { rewrite mapsto_isptr in Err. exact (proj1 Err). }
  destruct ep as [| | | | |eb eo]; try contradiction.
  rewrite WritevMemory.errno_mapsto_address in Err by (apply VST.veric.shares.writable_readable, writable_Ews).
  assert (Dec : forall b pos, {ProductionMainMap.startup_untouched action (Vptr eb eo) b pos} +
    {~ ProductionMainMap.startup_untouched action (Vptr eb eo) b pos}).
  { intros b pos. destruct (startup_range action eb eo b pos); [now left|right; now apply startup_written]. }
  assert (Write : forall b pos, ~ ProductionMainMap.startup_untouched action (Vptr eb eo) b pos -> writable (b,pos) owned).
  { intros b pos Changed. destruct (startup_range action eb eo b pos) as [Safe|[Here|Here]]; [contradiction| |].
    - eapply writable_join; [exists cell; exact (join_comm Parts)|].
      specialize (Slice (b, pos)). unfold jam in Slice. simpl in Slice.
      destruct (adr_range_dec (action, 0) 152 (b, pos)); [|contradiction].
      destruct Slice as [rd Cell]. unfold writable. simpl. rewrite Cell. split; [exact WritevMemory.writable_errno_share|exact I].
    - eapply writable_join; [exists slot; exact Parts|].
      pose proof (address_mapsto_VALspec_range Mint32 (Vint errno) Ews (eb, Ptrofs.unsigned eo) cell Err) as Bytes.
      destruct Here as [Equal Range]. cbn [fst snd] in *. subst b.
      pose proof (VALspec_range_bytes_writable _ _ _ _ writable_Ews Bytes (pos - Ptrofs.unsigned eo)
        ltac:(cbn; lia)) as At. unfold adr_add in At. cbn [fst snd] in At.
      now replace (Ptrofs.unsigned eo + (pos - Ptrofs.unsigned eo)) with pos in At by lia. }
  destruct (unchanged_preserves_private_frame _ Dec _ _ _ _ Same Access Joined Write)
    as (jm & rest & Dry & Level & Ghost & Together & _ & _ & Updated).
  assert (Own : owns_slice ready rest Ews (eb, Ptrofs.unsigned eo) 4).
  { intros [b pos] Inside. rewrite Updated by (apply startup_written; now right).
    pose proof (address_mapsto_VALspec_range Mint32 (Vint errno) Ews (eb, Ptrofs.unsigned eo) cell Err) as Bytes.
    specialize (Bytes (b,pos)). unfold jam in Bytes. simpl in Bytes.
    rewrite if_true in Bytes by exact Inside. destruct Bytes as (v & rd & At).
    pose proof (resource_at_join _ _ _ (b,pos) Parts) as Join. rewrite At in Join.
    unfold inflate_store. rewrite resource_at_make_rmap. inv Join;
      match goal with J : join Ews _ ?sh |- _ => exists sh; split; [eexists; exact J|] end;
      (unfold value_resource; destruct (readable_share_dec _); [f_equal; apply proof_irr|contradiction]). }
  destruct (split_dry_slice _ _ _ _ _ (VST.veric.shares.writable_readable writable_Ews) Own)
    as (part & other & Join & Data & _ & Outside).
  assert (Action : owns_slice ready other Tsh (action,0) 152).
  { intros [b pos] Inside. rewrite Outside.
    2: { intros [Eq _]. destruct Inside as [AtSlot _]. cbn in Eq, AtSlot. subst. exact (Apart eo eq_refl). }
    rewrite Updated by (apply startup_written; now left).
    specialize (Slice (b,pos)). unfold jam in Slice. simpl in Slice. rewrite if_true in Slice by exact Inside.
    destruct Slice as (rd & At). pose proof (resource_at_join _ _ _ (b,pos) (join_comm Parts)) as J. rewrite At in J.
    unfold inflate_store. rewrite resource_at_make_rmap. inv J;
      match goal with J : join Tsh _ ?sh |- _ => exists sh; split; [eexists; exact J|] end;
      (unfold value_resource; destruct (readable_share_dec _); [f_equal; apply proof_irr|contradiction]). }
  destruct (split_dry_slice _ _ _ _ _ readable_share_top Action) as (act & tail & JA & DA & _).
  destruct Err as (bl & (_ & _ & Align) & _).
  exists jm, eb, eo. refine (conj Dry (conj Level (conj Ghost (conj eq_refl (conj Align _))))).
  exists frame, rest. split; [exact (join_comm Together)|]. split; [exact Resources|].
  exists part, other. split; [exact Join|]. split.
  2: { exists act, tail. split; [exact JA|]. split; [|exact I].
    eapply dry_slice_memory_block; [apply readable_share_top|lia|vm_compute; reflexivity|exact DA]. }
  intro loc. specialize (Data loc).
  unfold jam in *. simpl in Data |- *. destruct (adr_range_dec (eb,Ptrofs.unsigned eo) 4 loc);
    [exists (contents_at ready loc)|]; exact Data.
Qed.

#[local] Instance config_to_main : change_composite_env ConfigWords.CompSpecs MainWait.CompSpecs.
Proof. make_cs_preserve ConfigWords.CompSpecs MainWait.CompSpecs. Defined.

Theorem parsed_capacity_for_main p cap :
  ConfigInit.capacity_field p (Vint (Int.repr cap)) = MainSharedInit.capacity_at cap p.
Proof.
  exact (f_equal (fun cell : val -> mpred => cell p)
    (@field_at_change_composite ConfigWords.CompSpecs MainWait.CompSpecs config_to_main
      Tsh MainClose.t_config [StructField _capacity] (Vint (Int.repr cap)) (Vint (Int.repr cap)) (JMeq_refl _) eq_refl)).
Qed.

Theorem parsed_counts_for_main p conf :
  ConfigInit.counts_field (ConfigInit.configuration_counts conf) p = MainClose.counts_at Tsh p
    (Input.pa_count conf) (Input.pb_count conf) (Input.ca_count conf) (Input.cb_count conf).
Proof.
  pose (v := map MainClose.vint (ConfigInit.configuration_counts conf)).
  exact (f_equal (fun cell : val -> mpred => cell p)
    (@field_at_change_composite ConfigWords.CompSpecs MainWait.CompSpecs config_to_main
      Tsh MainClose.t_config [StructField _group_count] v v (JMeq_refl _) eq_refl)).
Qed.
