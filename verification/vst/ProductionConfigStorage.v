From Coq Require Import Lia List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigClight ConfigActors ConfigInit ConfigOwned ConfigTask InitialMemoryFrame.
From SemFlow Require ConfigReadState ConfigWords.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Local Lemma config_field_compatible b path :
  legal_nested_field t_config path -> field_compatible t_config path (Vptr b Ptrofs.zero).
Proof.
  intro Legal. unfold field_compatible, align_compatible, size_compatible.
  split; [exact I|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply la_env_cs_sound; reflexivity|exact Legal].
Qed.

Local Ltac solve_config_field :=
  apply config_field_compatible; apply compute_legal_nested_field_spec';
  simpl_compute_legal_nested_field; constructor.

Local Lemma scalar_field_from_slice t path m b base value ch
    (rep : reptype (nested_field_type t path)) w :
  let ptr := Vptr b (Ptrofs.repr base) in
  let ofs := base + nested_field_offset t path in
  field_compatible t path ptr -> 0 <= ofs <= Ptrofs.max_unsigned ->
  access_mode (nested_field_type t path) = By_value ch ->
  type_is_volatile (nested_field_type t path) = false ->
  tc_val (nested_field_type t path) value -> JMeq rep value ->
  Mem.load ch m b ofs = Some value -> dry_slice m Tsh (b, ofs) (size_chunk ch) w ->
  field_at Tsh t path rep ptr w.
Proof.
  cbn zeta. intros Compatible Bounds Mode Plain Typed Rep Load Own.
  pose proof (field_compatible_nested_field _ _ _ Compatible) as Field.
  assert (ByValue : type_is_by_value (nested_field_type t path) = true)
    by (destruct (nested_field_type t path); reflexivity || discriminate Mode).
  rewrite field_at_data_at, field_compatible_field_address by exact Compatible.
  rewrite <- (mapsto_data_at' _ _ value rep _ ByValue Plain Field (JMeq_sym Rep)).
  change (mapsto Tsh (nested_field_type t path)
    (Vptr b (Ptrofs.add (Ptrofs.repr base) (Ptrofs.repr (nested_field_offset t path)))) value w).
  rewrite ptrofs_add_repr.
  eapply dry_slice_scalar with (m := m); [exact Mode|exact Plain|apply readable_share_top|exact Typed| |];
    rewrite Ptrofs.unsigned_repr by exact Bounds.
  - exact Load.
  - exact Own.
Qed.

Local Lemma field_address_ptr t path b ofs :
  field_compatible t path (Vptr b (Ptrofs.repr ofs)) ->
  field_address t path (Vptr b (Ptrofs.repr ofs)) =
  Vptr b (Ptrofs.repr (ofs + nested_field_offset t path)).
Proof.
  intro Fit. rewrite field_compatible_field_address by exact Fit.
  unfold offset_val. now rewrite ptrofs_add_repr.
Qed.

Local Lemma vacant_actor_compatible b i :
  0 <= i < 32 -> field_compatible t_config (one_actor i) (Vptr b Ptrofs.zero).
Proof.
  intro Bounds. apply config_field_compatible.
  apply compute_legal_nested_field_spec'. simpl_compute_legal_nested_field.
  constructor; [exact Bounds|constructor].
Qed.

Local Lemma vacant_actor_address b i :
  0 <= i < 32 ->
  actor_address (Vptr b Ptrofs.zero) i = Vptr b (Ptrofs.repr (40 + 20 * i)).
Proof.
  intro Bounds. unfold actor_address. change Ptrofs.zero with (Ptrofs.repr 0).
  rewrite field_address_ptr by now apply vacant_actor_compatible.
  change (Vptr b (Ptrofs.repr (0 + (40 + 20 * i))) = Vptr b (Ptrofs.repr (40 + 20 * i))).
  now rewrite Z.add_0_l.
Qed.

Local Lemma actor_fields_compatible b i path :
  0 <= i < 32 -> legal_nested_field t_actor path ->
  field_compatible t_actor path (Vptr b (Ptrofs.repr (40 + 20 * i))).
Proof.
  intros Bounds Legal.
  pose proof (vacant_actor_compatible b i Bounds) as Actor.
  pose proof (field_compatible_nested_field _ _ _ Actor) as Fit.
  pose proof (vacant_actor_address b i Bounds) as Address.
  unfold actor_address in Address. rewrite field_compatible_field_address in Address by exact Actor.
  rewrite Address in Fit.
  change (field_compatible t_actor [] (Vptr b (Ptrofs.repr (40 + 20 * i)))) in Fit.
  unfold field_compatible in *. tauto.
Qed.

Local Ltac split_slice left right owned :=
  lazymatch type of owned with
  | context[dry_slice ?m ?sh (?b, ?ofs) ?size] =>
      let Split := fresh "Split" in
      pose proof (dry_slice_split m sh b ofs left right ltac:(lia) ltac:(lia)) as Split;
      replace (left + right) with size in Split by lia;
      rewrite Split in owned; clear Split
  end.

Local Ltac slice_memory :=
  eapply dry_slice_memory_block; [apply readable_share_top|lia| |];
    rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia);
    [change Ptrofs.modulus with 18446744073709551616; lia | eassumption].

Local Lemma vacant_actor_from_slice m b i w :
  0 <= i < 32 ->
  Mem.load Mint32 m b (52 + 20 * i) = Some (vord 0) ->
  Mem.load Mint32 m b (56 + 20 * i) = Some (vord 0) ->
  dry_slice m Tsh (b, 40 + 20 * i) 20 w ->
  data_at Tsh t_actor vacant_actor (actor_address (Vptr b Ptrofs.zero) i) w.
Proof.
  intros Index Start Work Owned. rewrite vacant_actor_address by exact Index.
  set (p := Vptr b (Ptrofs.repr (40 + 20 * i))).
  unfold_data_at (data_at Tsh t_actor vacant_actor p). cbn [vacant_actor fst snd].
  split_slice 4 16 Owned. destruct Owned as (n & r1 & J1 & Name & More).
  split_slice 4 12 More. destruct More as (t & r2 & J2 & Kind & More).
  split_slice 1 11 More. destruct More as (r & r3 & J3 & Role & More).
  split_slice 3 8 More. destruct More as (pad & r4 & J4 & Padding & More).
  split_slice 4 4 More. destruct More as (start & work & J5 & Starting & Working).
  assert (NameFit : field_compatible t_actor [StructField _name] p)
    by (apply actor_fields_compatible; [exact Index|compute; auto]).
  assert (TypeFit : field_compatible t_actor [StructField _type] p)
    by (apply actor_fields_compatible; [exact Index|compute; auto]).
  assert (RoleFit : field_compatible t_actor [StructField _produces] p)
    by (apply actor_fields_compatible; [exact Index|compute; auto]).
  assert (StartFit : field_compatible t_actor [StructField _start_ms] p)
    by (apply actor_fields_compatible; [exact Index|compute; tauto]).
  assert (WorkFit : field_compatible t_actor [StructField _work_ms] p)
    by (apply actor_fields_compatible; [exact Index|compute; tauto]).
  exists n, r1. refine (conj J1 (conj _ _)).
  - change (field_at_ Tsh t_actor [StructField _name] p n).
    unfold p.
    rewrite field_at__memory_block, field_address_ptr by exact NameFit.
    change (memory_block Tsh 4 (Vptr b (Ptrofs.repr (40 + 20 * i + 0))) n).
    rewrite Z.add_0_r. slice_memory.
  - exists t, r2. refine (conj J2 (conj _ _)).
    + change (field_at_ Tsh t_actor [StructField _type] p t).
      unfold p.
      rewrite field_at__memory_block, field_address_ptr by exact TypeFit.
      change (memory_block Tsh 4 (Vptr b (Ptrofs.repr (40 + 20 * i + 4))) t). slice_memory.
    + (* The generated struct expansion shares the original byte order. *)
      destruct (join_assoc (join_comm J4) (join_comm J3)) as (before & Joined & Combined).
      exists before, r4. split; [exact (join_comm Combined)|]. split.
      * exists r, pad. split; [exact (join_comm Joined)|]. split.
        --
          change (field_at_ Tsh t_actor [StructField _produces] p r).
          unfold p.
          rewrite field_at__memory_block, field_address_ptr by exact RoleFit.
          change (memory_block Tsh 1 (Vptr b (Ptrofs.repr (40 + 20 * i + 8))) r).
          replace (40 + 20 * i + 8) with ((40 + 20 * i + 4) + 4) by lia. slice_memory.
        -- change (memory_block Tsh 3 (offset_val 9 p) pad).
           unfold p, offset_val. rewrite ptrofs_add_repr.
           change (memory_block Tsh 3 (Vptr b (Ptrofs.repr (40 + 20 * i + 9))) pad).
           replace (40 + 20 * i + 9) with (((40 + 20 * i + 4) + 4) + 1) by lia. slice_memory.
      * exists start, work. refine (conj J5 (conj _ _)).
        -- unfold p. eapply scalar_field_from_slice with (m := m) (ch := Mint32) (value := vord 0); try reflexivity.
           ++ exact StartFit.
           ++ change (0 <= (40 + 20 * i) + 12 <= 18446744073709551615). lia.
           ++ apply JMeq_refl.
           ++ change (Mem.load Mint32 m b ((40 + 20 * i) + 12) = Some (vord 0)).
              now replace (40 + 20 * i + 12) with (52 + 20 * i) by lia.
           ++ change (dry_slice m Tsh (b, 40 + 20 * i + 12) 4 start).
              replace (40 + 20 * i + 12) with ((((40 + 20 * i + 4) + 4) + 1) + 3) by lia.
              exact Starting.
        -- unfold p. eapply scalar_field_from_slice with (m := m) (ch := Mint32) (value := vord 0); try reflexivity.
           ++ exact WorkFit.
           ++ change (0 <= (40 + 20 * i) + 16 <= 18446744073709551615). lia.
           ++ apply JMeq_refl.
           ++ change (Mem.load Mint32 m b ((40 + 20 * i) + 16) = Some (vord 0)).
              now replace (40 + 20 * i + 16) with (56 + 20 * i) by lia.
           ++ change (dry_slice m Tsh (b, 40 + 20 * i + 16) 4 work).
              replace (40 + 20 * i + 16) with (((((40 + 20 * i + 4) + 4) + 1) + 3) + 4) by lia.
              exact Working.
Qed.

Definition config_zero_loads m b :=
  Mem.load Mint32 m b 0 = Some (vord 0) /\
  Mem.load Mint64 m b 24 = Some (size_word 0) /\
  Mem.load Mint64 m b 32 = Some (size_word 0) /\
  forall i, 0 <= i < 32 ->
    Mem.load Mint32 m b (52 + 20 * i) = Some (vord 0) /\
    Mem.load Mint32 m b (56 + 20 * i) = Some (vord 0).

Local Lemma vacant_array_from_slice m b n i w :
  (i + n = 32)%nat ->
  (forall j, 0 <= j < 32 ->
    Mem.load Mint32 m b (52 + 20 * j) = Some (vord 0) /\
    Mem.load Mint32 m b (56 + 20 * j) = Some (vord 0)) ->
  dry_slice m Tsh (b, 40 + 20 * Z.of_nat i) (20 * Z.of_nat n) w ->
  vacant_actors (Z.of_nat i) (Vptr b Ptrofs.zero) w.
Proof.
  revert i w. induction n as [|n IH]; intros i w End Loads Owned.
  - assert (Equal : i = 32%nat) by lia. subst i.
    change (dry_slice m Tsh (b, 680) 0 w) in Owned. rewrite dry_slice_empty in Owned.
    change (vacant_actors 32 (Vptr b Ptrofs.zero) w).
    unfold vacant_actors. rewrite Z.sub_diag. change (Zrepeat vacant_actor 0) with (@nil (reptype t_actor)).
    rewrite (@array_at_len_0 ConfigWords.CompSpecs Tsh t_config actors_path 32).
    split; [|exact Owned]. rewrite field_compatible0_cons.
    change (0 <= 32 <= 32 /\ field_compatible t_config actors_path (Vptr b Ptrofs.zero)).
    split; [lia|solve_config_field].
  - assert (Index : 0 <= Z.of_nat i < 32) by lia.
    rewrite vacant_head by exact Index.
    split_slice 20 (20 * Z.of_nat n) Owned.
    destruct Owned as (first & rest & Joined & Head & Tail).
    exists first, rest. split; [exact Joined|]. split.
    + destruct (Loads _ Index) as (Start & Work). eapply vacant_actor_from_slice; eassumption.
    + replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
      eapply IH; [lia|exact Loads|].
      replace (40 + 20 * Z.of_nat (S i)) with (40 + 20 * Z.of_nat i + 20) by lia. exact Tail.
Qed.

Definition initial_config_cells cfg :=
  fold_right_sepcon (ConfigReadState.config_cells cfg (vord 0) [] [] []).

Definition initial_config_padding b := memory_block Tsh 4 (Vptr b (Ptrofs.repr 20)).

Local Lemma array_partition_forgets_values t fields n cut left right b
    (whole : reptype (nested_field_type t fields)) :
  0 <= cut <= n ->
  (@field_at ConfigWords.CompSpecs Tsh t fields whole (Vptr b Ptrofs.zero) =
    array_at Tsh t fields 0 n (Zrepeat (default_val _) n)
      (Vptr b Ptrofs.zero)) ->
  (array_at Tsh t fields 0 cut left (Vptr b Ptrofs.zero) *
    array_at Tsh t fields cut n right (Vptr b Ptrofs.zero) |--
    field_at Tsh t fields whole (Vptr b Ptrofs.zero))%logic.
Proof.
  intros Bounds Whole. rewrite Whole.
  rewrite (split2_array_at Tsh t fields 0 cut n) by (rewrite ?Zlength_Zrepeat; lia).
  rewrite !Zlength_Zrepeat by lia. rewrite !sublist_Zrepeat by lia.
  rewrite !Z.sub_0_r.
  apply VST.msl.seplog.sepcon_derives.
  - pose proof (array_at_array_at_ Tsh t fields 0 cut left (Vptr b Ptrofs.zero)) as Forget.
    unfold array_at_ in Forget. rewrite Z.sub_0_r in Forget.
    exact Forget.
  - exact (array_at_array_at_ Tsh t fields cut n right (Vptr b Ptrofs.zero)).
Qed.

Local Lemma actors_forget_values actors b :
  0 <= Zlength actors <= 32 ->
  (actor_array actors (Vptr b Ptrofs.zero) * vacant_actors (Zlength actors) (Vptr b Ptrofs.zero) |--
    field_at_ Tsh t_config actors_path (Vptr b Ptrofs.zero))%logic.
Proof.
  intro Bounds. unfold actor_array, vacant_actors, field_at_.
  eapply array_partition_forgets_values; [exact Bounds|].
  eapply field_at_Tarray with (t0 := t_actor) (a := noattr); try reflexivity.
  - apply compute_legal_nested_field_spec'. simpl_compute_legal_nested_field. constructor.
  - lia.
  - apply JMeq_refl.
Qed.

Local Lemma tasks_forget_values tasks b :
  0 <= Zlength tasks <= 100 ->
  (table_used tasks (Vptr b Ptrofs.zero) * table_unused tasks (Vptr b Ptrofs.zero) |--
    field_at_ Tsh t_config tasks_path (Vptr b Ptrofs.zero))%logic.
Proof.
  intro Bounds. unfold table_used, task_array, table_unused, field_at_.
  rewrite Zlength_map. eapply array_partition_forgets_values; [exact Bounds|].
  eapply field_at_Tarray with (t0 := t_task) (a := noattr); try reflexivity.
  - apply compute_legal_nested_field_spec'. simpl_compute_legal_nested_field. constructor.
  - lia.
  - apply JMeq_refl.
Qed.

Local Lemma owned_array_bound t path elem n attr hi values p w :
  nested_field_type t path = Tarray elem n attr ->
  array_at Tsh t path 0 hi values p w -> 0 <= hi <= n.
Proof.
  intros Array Own. pose proof (array_at_local_facts Tsh t path 0 hi values p) as Facts.
  rewrite SeparationLogic.derives_eq in Facts. specialize (Facts _ Own).
  destruct Facts as (_ & End & _).
  pose proof (proj1 (field_compatible0_cons _ _ _ _) End) as Bounds.
  rewrite Array in Bounds. exact (proj1 Bounds).
Qed.

Theorem config_fields_own_stack b cap counts actors tasks (R : mpred) :
  let cfg := Vptr b Ptrofs.zero in
  ((actor_array actors cfg * vacant_actors (Zlength actors) cfg) *
    ((table_used tasks cfg * table_unused tasks cfg) *
      (capacity_field cfg cap * (counts_field counts cfg * (initial_config_padding b *
        (actor_count (Zlength actors) cfg * (task_count Tsh (Zlength tasks) cfg * R)))))) |--
    memory_block Tsh 3080 cfg * R)%logic.
Proof.
  cbn zeta. set (cfg := Vptr b Ptrofs.zero).
  set (field := fun path => field_at_ Tsh t_config [StructField path] cfg).
  assert (Stack : (field _capacity * (field _group_count * (initial_config_padding b *
      (field _actor_count * (field _task_count * (field _actors * field _tasks))))))%logic =
    memory_block Tsh 3080 cfg).
  { unfold field, initial_config_padding.
    repeat rewrite field_at__memory_block.
    unfold cfg. change Ptrofs.zero with (Ptrofs.repr 0).
    repeat rewrite field_address_ptr by solve_config_field.
    change ((memory_block Tsh 4 cfg * (memory_block Tsh 16 (Vptr b (Ptrofs.repr 4)) *
      (memory_block Tsh 4 (Vptr b (Ptrofs.repr 20)) * (memory_block Tsh 8 (Vptr b (Ptrofs.repr 24)) *
       (memory_block Tsh 8 (Vptr b (Ptrofs.repr 32)) * (memory_block Tsh 640 (Vptr b (Ptrofs.repr 40)) *
        memory_block Tsh 2400 (Vptr b (Ptrofs.repr 680))))))))%logic = memory_block Tsh 3080 cfg).
    unfold cfg. symmetry.
    let divide ofs n m :=
      etransitivity; [apply (memory_block_split Tsh b ofs n m);
        change Ptrofs.modulus with 18446744073709551616; lia | f_equal]
    in
    divide 0 4 3076; divide 4 16 3060; divide 20 4 3056; divide 24 8 3048;
    divide 32 8 3040; divide 40 640 2400. }
  assert (ActorFrame : (actor_array actors cfg * vacant_actors (Zlength actors) cfg |--
    field _actors)%logic).
  { rewrite SeparationLogic.derives_eq. intros w Own.
    destruct Own as (used & unset & Join & Used & Unset).
    pose proof (owned_array_bound t_config actors_path t_actor 32 noattr _ _ _ _ eq_refl Used) as Bounds.
    pose proof (actors_forget_values actors b Bounds) as Forget.
    rewrite SeparationLogic.derives_eq in Forget. apply Forget.
    exists used, unset. exact (conj Join (conj Used Unset)). }
  assert (TaskFrame : (table_used tasks cfg * table_unused tasks cfg |-- field _tasks)%logic).
  { rewrite SeparationLogic.derives_eq. intros w Own.
    destruct Own as (used & unset & Join & Used & Unset).
    pose proof Used as Array. unfold table_used, task_array in Array. rewrite Zlength_map in Array.
    pose proof (owned_array_bound t_config tasks_path t_task 100 noattr _ _ _ _ eq_refl Array) as Bounds.
    pose proof (tasks_forget_values tasks b Bounds) as Forget.
    rewrite SeparationLogic.derives_eq in Forget. apply Forget.
    exists used, unset. exact (conj Join (conj Used Unset)). }
  rewrite <- Stack.
  eapply VST.msl.seplog.derives_trans.
  { apply VST.msl.seplog.sepcon_derives; [exact ActorFrame|].
    apply VST.msl.seplog.sepcon_derives; [exact TaskFrame|apply VST.msl.seplog.derives_refl]. }
  unfold field, capacity_field, counts_field, actor_count, task_count.
  cancel; apply field_at_field_at_.
Qed.

Local Close Scope logic_derives.

Theorem initialized_config_from_slice m b :
  config_zero_loads m b ->
  dry_slice m Tsh (b, 0) 3080 |--
    initial_config_cells (Vptr b Ptrofs.zero) * initial_config_padding b.
Proof.
  intros (Capacity & Actors & Tasks & Delays) w Owned. set (cfg := Vptr b Ptrofs.zero).
  split_slice 4 3076 Owned. destruct Owned as (cap & r1 & J1 & Cap & More).
  split_slice 16 3060 More. destruct More as (cnt & r2 & J2 & Counts & More).
  split_slice 4 3056 More. destruct More as (pad & r3 & J3 & Pad & More).
  split_slice 8 3048 More. destruct More as (actor & r4 & J4 & ActorCount & More).
  split_slice 8 3040 More. destruct More as (task & r5 & J5 & TaskCount & More).
  split_slice 640 2400 More. destruct More as (actors & tasks & J6 & Vacant & TasksSpace).
  assert (Available : (capacity_field cfg (vord 0) * (counts_field [] cfg * (initial_config_padding b *
    (actor_count 0 cfg * (task_count Tsh 0 cfg * (vacant_actors 0 cfg * table_unused [] cfg))))))%logic w).
  { exists cap, r1. split; [exact J1|]. split.
    - unfold capacity_field, cfg. change Ptrofs.zero with (Ptrofs.repr 0).
      eapply scalar_field_from_slice with (m := m) (ch := Mint32) (value := vord 0); try reflexivity.
      + solve_config_field.
      + change (0 <= 0 <= 18446744073709551615). lia.
      + apply JMeq_refl.
      + exact Capacity.
      + exact Cap.
    - exists cnt, r2. split; [exact J2|]. split.
      + change (field_at_ Tsh t_config [StructField _group_count] cfg cnt).
        unfold cfg. change Ptrofs.zero with (Ptrofs.repr 0).
        rewrite field_at__memory_block, field_address_ptr by solve_config_field.
        change (memory_block Tsh 16 (Vptr b (Ptrofs.repr 4)) cnt). slice_memory.
      + exists pad, r3. split; [exact J3|]. split.
        * unfold initial_config_padding. slice_memory.
        * exists actor, r4. split; [exact J4|]. split.
          -- unfold actor_count, cfg. change Ptrofs.zero with (Ptrofs.repr 0).
             eapply scalar_field_from_slice with (m := m) (ch := Mint64) (value := size_word 0); try reflexivity.
             ++ solve_config_field.
             ++ change (0 <= 24 <= 18446744073709551615). lia.
             ++ apply JMeq_refl.
             ++ exact Actors.
             ++ exact ActorCount.
          -- exists task, r5. split; [exact J5|]. split.
             ++ unfold task_count, cfg. change Ptrofs.zero with (Ptrofs.repr 0).
                eapply scalar_field_from_slice with (m := m) (ch := Mint64) (value := size_word 0); try reflexivity.
                ** solve_config_field.
                ** change (0 <= 32 <= 18446744073709551615). lia.
                ** apply JMeq_refl.
                ** exact Tasks.
                ** exact TaskCount.
             ++ exists actors, tasks. split; [exact J6|]. split.
                ** exact (vacant_array_from_slice m b 32 0 actors eq_refl Delays Vacant).
                ** unfold table_unused, array_at_, cfg. change (Zlength (@nil TaskEntry)) with 0.
                   rewrite array_at_data_at by lia.
                   assert (TaskFit : field_compatible t_config tasks_path (Vptr b Ptrofs.zero))
                     by solve_config_field.
                   rewrite !field_compatible0_cons. simpl nested_field_type.
                   split; [split|].
                   --- change (0 <= 0 <= 100 /\ field_compatible t_config tasks_path (Vptr b Ptrofs.zero)).
                       split; [lia|exact TaskFit].
                   --- change (0 <= 100 <= 100 /\ field_compatible t_config tasks_path (Vptr b Ptrofs.zero)).
                       split; [lia|exact TaskFit].
                   --- change (data_at_ Tsh (tarray t_task 100) (Vptr b (Ptrofs.repr 680)) tasks).
                       rewrite <- memory_block_data_at_.
                       +++ change (memory_block Tsh 2400 (Vptr b (Ptrofs.repr 680)) tasks). slice_memory.
                       +++ unfold field_compatible, size_compatible, align_compatible.
                           repeat split; try reflexivity; try exact I;
                             try (apply la_env_cs_sound; reflexivity). }
  lazymatch type of Available with
  | app_pred ?cells _ =>
      cut (VST.msl.seplog.derives cells (initial_config_cells cfg * initial_config_padding b)%logic)
  end.
  { intro Pack. rewrite SeparationLogic.derives_eq in Pack. exact (Pack w Available). }
  unfold initial_config_cells, ConfigReadState.config_cells, actor_table, actor_array, task_table,
    table_used, task_array, task_texts.
  cbn [Zlength map fold_right_sepcon]. change (Zlength (@nil ActorCell)) with 0.
  change (Zlength (@nil TaskEntry)) with 0.
  rewrite (@array_at_len_0 ConfigWords.CompSpecs Tsh t_config actors_path 0),
    (@array_at_len_0 ConfigWords.CompSpecs Tsh t_config tasks_path 0).
  normalize.
  apply VST.msl.seplog.andp_right; [|cancel].
  apply VST.msl.seplog.prop_right. unfold cfg. split; rewrite field_compatible0_cons.
  - change (0 <= 0 <= 32 /\ field_compatible t_config actors_path (Vptr b Ptrofs.zero)).
    split; [lia|solve_config_field].
  - change (0 <= 0 <= 100 /\ field_compatible t_config tasks_path (Vptr b Ptrofs.zero)).
    split; [lia|solve_config_field].
Qed.
