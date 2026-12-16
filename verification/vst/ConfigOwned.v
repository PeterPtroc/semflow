From Coq Require Import Lia Sorting.Permutation Logic.FunctionalExtensionality.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_extspec.
From SemFlow Require Import ConfigClight ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition t_config := Tstruct _Config noattr.
Definition t_task := Tstruct _Task noattr.
Definition tasks_path := [StructField _tasks].
Definition one_task i := ArraySubsc i :: tasks_path.

Record IdAllocation := id_allocation { id_block : block; id_size : Z }.
Definition id_pointer x := Vptr (id_block x) Ptrofs.zero.
Definition allocation_at x := memory_block Tsh (id_size x) (id_pointer x).
(* Memory ownership tracks the live blocks. Listing them in a different
   order never changes the oracle or performs a C operation. *)
Definition heap_members (ids : list IdAllocation) (a : IdAllocation) := In a ids.
Definition heap_ids ids := has_ext (heap_members ids).

Theorem heap_ids_permutation ids ids' : Permutation ids ids' -> heap_ids ids = heap_ids ids'.
Proof.
  intro Reorder. unfold heap_ids. f_equal. apply functional_extensionality. intro a.
  unfold heap_members. apply Axioms.prop_ext. split; intro Live;
    eapply Permutation_in; [exact Reorder | exact Live | apply Permutation_sym; exact Reorder | exact Live].
Qed.

Record TaskFields := task_fields {
  id_storage : IdAllocation;
  task_type : val;
  task_value : val;
  task_producer : val
}.
#[local] Instance task_default : Inhabitant TaskFields :=
  task_fields (id_allocation 1%positive 1) Vundef Vundef Vundef.
Definition task_repr t : reptype t_task :=
  (id_pointer (id_storage t), (task_type t, (task_value t, task_producer t))).
Definition task_array sh (tasks : list TaskFields) p :=
  array_at sh t_config tasks_path 0 (Zlength tasks) (map task_repr tasks) p.
Definition size_word n := Vlong (Int64.repr n).
Definition task_count sh n p := field_at sh t_config [StructField _task_count] (size_word n) p.
Definition task_addr p i := field_address t_config (one_task i) p.
Definition pending tasks i := map id_storage (sublist i (Zlength tasks) tasks).
Definition owned ids := fold_right_sepcon (map allocation_at ids).

(* The parsed prefix owns exactly the IDs yet to be disposed of. The free
   contract releases the current allocation, whose block and length come
   from the live heap interpretation. No bound on ID length is needed here. *)
Definition free_id_spec := DECLARE _free
  WITH a : IdAllocation, rest : list IdAllocation
  PRE [ tptr tvoid ] PROP (0 < id_size a) PARAMS (id_pointer a)
    SEP (allocation_at a; heap_ids (a :: rest))
  POST [ tvoid ] PROP () RETURN () SEP (heap_ids rest).
Definition destroy_spec := DECLARE _config_destroy
  WITH cfg : val, sh : share, tasks : list TaskFields
  PRE [ tptr t_config ]
    PROP (readable_share sh; 0 <= Zlength tasks <= 100; Forall (fun t => 0 < id_size (id_storage t)) tasks)
    PARAMS (cfg) SEP (task_count sh (Zlength tasks) cfg; task_array sh tasks cfg;
                       heap_ids (map id_storage tasks); owned (map id_storage tasks))
  POST [ tvoid ] PROP () RETURN ()
    SEP (task_count sh (Zlength tasks) cfg; task_array sh tasks cfg; heap_ids []).
Definition Gprog : funspecs := ltac:(with_library prog [free_id_spec; destroy_spec]).

Lemma expose_task sh tasks p i : 0 <= i < Zlength tasks ->
  task_array sh tasks p =
  (array_at sh t_config tasks_path 0 i (sublist 0 i (map task_repr tasks)) p *
   data_at sh t_task (task_repr (Znth i tasks)) (task_addr p i) *
   array_at sh t_config tasks_path (i + 1) (Zlength tasks)
     (sublist (i + 1) (Zlength tasks) (map task_repr tasks)) p)%logic.
Proof.
  intro Range. unfold task_array.
  rewrite (@split3_array_at ConfigWords.CompSpecs sh t_config tasks_path 0 i (Zlength tasks)
     (map task_repr tasks) (task_repr (Znth i tasks)) p).
  - unfold task_addr, one_task. rewrite field_at_data_at, !Z.sub_0_r. reflexivity.
  - lia.
  - rewrite Zlength_map; lia.
  - rewrite Z.sub_0_r. now rewrite Znth_map by lia.
Qed.

Lemma task_addr_eval p i : 0 <= i < 100 -> field_compatible t_config (one_task i) p ->
  force_val (sem_binary_operation' Oadd (tarray t_task 100) tulong
    (eval_field t_config _tasks p) (size_word i)) = task_addr p i.
Proof.
  intros Index Fit. unfold task_addr. rewrite field_compatible_field_address by exact Fit.
  destruct Fit as [Ptr _]. destruct p as [| | | | |b ofs]; try contradiction.
  change (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 680))
                  (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_int64 (Int64.repr i)))) =
          offset_val (680 + 24 * i) (Vptr b ofs)).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
  rewrite ptrofs_mul_repr. exact (offset_offset_val (Vptr b ofs) 680 (24 * i)).
Qed.

Lemma pending_head tasks i : 0 <= i < Zlength tasks ->
  pending tasks i = id_storage (Znth i tasks) :: pending tasks (i + 1).
Proof.
  intro Range. unfold pending.
  rewrite (sublist_split i (i + 1) (Zlength tasks) tasks) at 1 by lia.
  rewrite sublist_len_1 by lia. reflexivity.
Qed.

Definition destroy_loop cfg sh tasks :=
  EX i : Z, PROP (0 <= i <= Zlength tasks)
  LOCAL (temp _config cfg; temp _i (size_word i))
  SEP (task_count sh (Zlength tasks) cfg; task_array sh tasks cfg;
       heap_ids (pending tasks i); owned (pending tasks i)).
Definition destroy_exit cfg sh tasks :=
  PROP () LOCAL () SEP (task_count sh (Zlength tasks) cfg; task_array sh tasks cfg; heap_ids []).

Theorem body_config_destroy : semax_body Vprog Gprog f_config_destroy destroy_spec.
Proof.
  start_function. forward.
  forward_loop (destroy_loop cfg sh tasks) break: (destroy_exit cfg sh tasks).
  - unfold destroy_loop, pending. Exists 0. rewrite sublist_same by lia. entailer!.
  - unfold destroy_loop. Intros i. unfold task_count. forward. fold (task_count sh (Zlength tasks) cfg).
    forward_if.
    + assert (0 <= i < Zlength tasks) as Range by (unfold size_word in *; rep_lia).
      rewrite (expose_task sh tasks cfg i Range).
      assert_PROP (field_compatible t_config (one_task i) cfg) as Fit.
      { replace (data_at sh t_task (task_repr (Znth i tasks)) (task_addr cfg i))
          with (field_at sh t_config (one_task i) (task_repr (Znth i tasks)) cfg)
          by (rewrite field_at_data_at; reflexivity).
        entailer!. }
      pose proof (proj1 Fit) as IsCfg. destruct cfg as [| | | | |cfg_block cfg_ofs]; try contradiction.
      pose proof (task_addr_eval (Vptr cfg_block cfg_ofs) i ltac:(lia) Fit) as Address.
      unfold_data_at (data_at sh t_task (task_repr (Znth i tasks)) (task_addr (Vptr cfg_block cfg_ofs) i)).
      repeat progress flatten_sepcon_in_SEP.
      assert_PROP (field_compatible t_task [StructField _id] (task_addr (Vptr cfg_block cfg_ofs) i)) as IdFit by entailer!.
      set (id_addr := field_address t_task [StructField _id] (task_addr (Vptr cfg_block cfg_ofs) i)).
      (* The generic load tactic cannot normalize this nested array expression.
         Supply its computed lvalue to the same VST load rule explicitly. *)
      repeat rewrite <- seq_assoc. forward0.
      * ensure_normal_ret_assert. hoist_later_in_pre.
        eapply semax_PTree_field_load_with_hint with
           (t_root := t_task) (p := task_addr (Vptr cfg_block cfg_ofs) i)
           (gfs := [StructField _id]) (p_from_e := id_addr)
           (v_val := id_pointer (id_storage (Znth i tasks))).
        -- reflexivity.
        -- reflexivity.
        -- reflexivity.
        -- reflexivity.
        -- change (Some (eval_field t_task _id
                (force_val (sem_binary_operation' Oadd (tarray t_task 100) tulong
                  (eval_field t_config _tasks (Vptr cfg_block cfg_ofs)) (size_word i)))) = Some id_addr).
           unfold id_addr. rewrite Address, field_compatible_field_address by exact IdFit. reflexivity.
        -- reflexivity.
        -- reflexivity.
        -- search_field_at_in_SEP.
        -- exact SH.
        -- apply JMeq_refl.
        -- entailer!.
        -- entailer!.
      * replace (remove_localdef_temp _t'1
            [temp _t'2 (size_word (Zlength tasks)); temp _config (Vptr cfg_block cfg_ofs); temp _i (size_word i)])
          with [temp _t'2 (size_word (Zlength tasks)); temp _config (Vptr cfg_block cfg_ofs); temp _i (size_word i)]
          by reflexivity.
        rewrite (pending_head tasks i Range). cbn [owned map fold_right_sepcon].
        repeat progress flatten_sepcon_in_SEP.
        forward_call (id_storage (Znth i tasks), pending tasks (i + 1)).
        { change ((fun t => 0 < id_size (id_storage t)) (Znth i tasks)).
          apply Forall_Znth; assumption. }
        forward. unfold destroy_loop.
        Exists (i + 1). rewrite (expose_task sh tasks (Vptr cfg_block cfg_ofs) i Range).
        unfold_data_at (data_at sh t_task (task_repr (Znth i tasks)) (task_addr (Vptr cfg_block cfg_ofs) i)).
        unfold size_word. rewrite add64_repr. entailer!.
    + assert (i = Zlength tasks) as -> by (unfold size_word in *; rep_lia).
      forward. unfold destroy_exit, pending. rewrite sublist_nil by lia. cbn [map owned fold_right_sepcon].
      entailer!.
  - unfold destroy_exit. forward.
Qed.
