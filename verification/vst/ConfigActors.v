From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned.
From SemFlow Require ConfigTask Input Protocol.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Record ActorCell := actor_cell { actor_key : Input.ActorKey; actor_delay : Input.Delay }.
#[export] Instance actor_cell_default : Inhabitant ActorCell :=
  actor_cell (Input.actor_key Input.Produces Protocol.A 1) (Input.delay 0 0).

Definition valid_actor a := 1 <= Input.ordinal (actor_key a) <= 8.
Definition actor_name_bytes a := ConfigWords.bytes (Input.actor_name (actor_key a)).
Definition update_delay a start work := actor_cell (actor_key a) (Input.delay start work).
Definition t_actor := Tstruct _Actor noattr.
Definition actor_rep a : reptype t_actor :=
  (map Vubyte (actor_name_bytes a ++ [Byte.zero]),
   (ConfigTask.vord (ConfigTask.lane_index (Input.kind (actor_key a))),
   (Val.of_bool (match Input.role (actor_key a) with Input.Produces => true | Input.Consumes => false end),
   (ConfigTask.vord (Input.startup_ms (actor_delay a)), ConfigTask.vord (Input.work_ms (actor_delay a)))))).

Definition actors_path := [StructField _actors].
Definition one_actor i := ArraySubsc i :: actors_path.
Definition actor_address cfg i := field_address t_config (one_actor i) cfg.
Definition actor_count count cfg := field_at Tsh t_config [StructField _actor_count] (size_word count) cfg.
Definition actor_array actors cfg :=
  array_at Tsh t_config actors_path 0 (Zlength actors) (map actor_rep actors) cfg.
Definition actor_table actors cfg := (actor_count (Zlength actors) cfg * actor_array actors cfg)%logic.
Definition name_path := [StructField _name].
Definition name_pointer p := field_address t_actor name_path p.

Lemma actor_name_size a : Zlength (actor_name_bytes a) = 3.
Proof. destruct a as [[r k i] d]; destruct r, k; rewrite Zlength_correct; reflexivity. Qed.

Lemma actor_name_no_nul a : valid_actor a -> ~ In Byte.zero (actor_name_bytes a).
Proof.
  destruct a as [[r k i] d]. unfold valid_actor. cbn [actor_key Input.ordinal]. intro Bounds.
  assert (i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) as Cases by lia.
  destruct Cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    destruct r, k; vm_compute; intuition discriminate.
Qed.

Lemma actor_name_as_cstring a p : valid_actor a ->
  field_at Tsh t_actor name_path (map Vubyte (actor_name_bytes a ++ [Byte.zero])) p =
  cstring Tsh (actor_name_bytes a) (name_pointer p).
Proof.
  intro Valid. unfold name_pointer. rewrite field_at_data_at.
  unfold cstring. rewrite actor_name_size, data_at_tarray_tschar_tuchar.
  apply pred_ext.
  - apply andp_right; [apply prop_right; now apply actor_name_no_nul | apply derives_refl].
  - apply andp_left2, derives_refl.
Qed.

Lemma eval_actor_name p : field_compatible t_actor name_path p ->
  eval_field t_actor _name p = name_pointer p.
Proof.
  intro Fit. unfold name_pointer. rewrite field_compatible_field_address by exact Fit.
  destruct Fit as [Ptr _]. destruct p; try contradiction. reflexivity.
Qed.

Lemma actor_address_eval p i : 0 <= i < 32 -> field_compatible t_config (one_actor i) p ->
  force_val (sem_binary_operation' Oadd (tarray t_actor 32) tulong
    (eval_field t_config _actors p) (size_word i)) = actor_address p i.
Proof.
  intros Index Fit. unfold actor_address. rewrite field_compatible_field_address by exact Fit.
  destruct Fit as [Ptr _]. destruct p as [| | | | |b ofs]; try contradiction.
  change (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 40))
                  (Ptrofs.mul (Ptrofs.repr 20) (Ptrofs.of_int64 (Int64.repr i)))) =
          offset_val (40 + 20 * i) (Vptr b ofs)).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
  rewrite ptrofs_mul_repr. exact (offset_offset_val (Vptr b ofs) 40 (20 * i)).
Qed.

Lemma expose_actor actors cfg i : 0 <= i < Zlength actors ->
  actor_array actors cfg =
  (array_at Tsh t_config actors_path 0 i (sublist 0 i (map actor_rep actors)) cfg *
   data_at Tsh t_actor (actor_rep (Znth i actors)) (actor_address cfg i) *
   array_at Tsh t_config actors_path (i + 1) (Zlength actors)
     (sublist (i + 1) (Zlength actors) (map actor_rep actors)) cfg)%logic.
Proof.
  intro Range. unfold actor_array.
  rewrite (split3_array_at Tsh t_config actors_path 0 i (Zlength actors)
    (map actor_rep actors) (actor_rep (Znth i actors)) cfg).
  - unfold actor_address, one_actor. rewrite field_at_data_at, !Z.sub_0_r. reflexivity.
  - lia.
  - rewrite Z.sub_0_r, Zlength_map. reflexivity.
  - rewrite Z.sub_0_r. now rewrite Znth_map by lia.
Qed.

Lemma replace_actor_cell actors cfg i current : 0 <= i < Zlength actors ->
  actor_array (upd_Znth i actors current) cfg =
  (array_at Tsh t_config actors_path 0 i (sublist 0 i (map actor_rep actors)) cfg *
   data_at Tsh t_actor (actor_rep current) (actor_address cfg i) *
   array_at Tsh t_config actors_path (i + 1) (Zlength actors)
     (sublist (i + 1) (Zlength actors) (map actor_rep actors)) cfg)%logic.
Proof.
  intro Range. rewrite (expose_actor (upd_Znth i actors current) cfg i)
    by (rewrite Zlength_upd_Znth; lia).
  rewrite Zlength_upd_Znth, Znth_upd_Znth_same by lia.
  rewrite !sublist_map. rewrite sublist_upd_Znth_l, sublist_upd_Znth_r by lia. reflexivity.
Qed.
