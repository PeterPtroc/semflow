From VST.floyd Require Import proofauto.
From SemFlow Require Import BufferClight Buffer.
#[local] Existing Instance item_default.

Lemma counts_sum k na nb live : buffer_ok k na nb live -> Zlength live = na + nb.
Proof.
  intros (_ & -> & -> & _).
  unfold occupancy, lane_items.
  induction live as [|j rest IH]; [reflexivity |].
  destruct j as [jid [] num prod]; cbn [filter item_b Bool.eqb] in *; rewrite !Zlength_cons; lia.
Qed.

Lemma lane_items_append b live j :
  lane_items b (live ++ [j]) = lane_items b live ++ (if Bool.eqb b (item_b j) then [j] else []).
Proof. unfold lane_items; rewrite filter_app; simpl; reflexivity. Qed.

Lemma ok_append k na nb live j :
  buffer_ok k na nb live -> isptr (item_id j) -> na + nb < k ->
  (if item_b j then nb else na) < k - 1 ->
  buffer_ok k (na + count_delta (item_b j) false) (nb + count_delta (item_b j) true) (live ++ [j]).
Proof.
  intros ([Hk [Ha [Hb Htotal]]] & Hna & Hnb & Hp) Hj Htotal' Hlane.
  unfold buffer_ok, occupancy in *; rewrite !lane_items_append.
  destruct (item_b j); cbn [count_delta Bool.eqb]; rewrite !Zlength_app;
    rewrite ?Zlength_nil, ?Zlength_cons, ?Zlength_nil;
    repeat split; try lia; apply Forall_app; split; auto.
Qed.

Definition gslots := [StructField _slots].
Definition slotaddr (p : val) (i : Z) := field_address t_buffer (ArraySubsc i :: gslots) p.

Lemma buffer_split sh k na nb slots p :
  data_at sh t_buffer (fields k na nb slots) p =
  (field_at sh t_buffer [StructField _capacity] (Vint (Int.repr k)) p *
  field_at sh t_buffer [StructField _count] [Vint (Int.repr na); Vint (Int.repr nb)] p *
  array_at sh t_buffer gslots 0 32 slots p *
  spacer sh 12 16 p)%logic.
Proof.
  unfold_data_at (data_at sh t_buffer _ p).
  cbn [fields fst snd].
  erewrite (@field_at_Tarray CompSpecs sh t_buffer [StructField _slots] t_task 32 noattr slots slots p).
  - unfold gslots. rewrite !sepcon_assoc.
    rewrite (sepcon_comm (spacer sh 12 16 p)); reflexivity.
  - vm_compute; auto.
  - reflexivity.
  - lia.
  - apply JMeq_refl.
Qed.
Lemma slot_split sh (slots : slots_type) p i :
  0 <= i < 32 -> Zlength slots = 32 ->
  array_at sh t_buffer gslots 0 32 slots p =
  (array_at sh t_buffer gslots 0 i (sublist 0 i slots) p *
   data_at sh t_task (Znth i slots) (slotaddr p i) *
   array_at sh t_buffer gslots (i + 1) 32 (sublist (i + 1) 32 slots) p)%logic.
Proof.
  intros Hi Hlen.
  assert (JMeq (Znth i slots) (Znth (i - 0) slots)) as Hvalue.
  { now rewrite Z.sub_0_r. }
  rewrite (@split3_array_at CompSpecs sh t_buffer gslots 0 i 32 slots (Znth i slots) p Hi Hlen Hvalue).
  rewrite !Z.sub_0_r.
  rewrite (@field_at_data_at CompSpecs sh t_buffer (ArraySubsc i :: gslots) (Znth i slots) p).
  reflexivity.
Qed.

Lemma slot_update sh (slots : slots_type) p i (x : slot_type) :
  0 <= i < 32 -> Zlength slots = 32 ->
  array_at sh t_buffer gslots 0 32 (@upd_Znth slot_type i slots x) p =
  (array_at sh t_buffer gslots 0 i (sublist 0 i slots) p *
   data_at sh t_task x (slotaddr p i) *
   array_at sh t_buffer gslots (i + 1) 32 (sublist (i + 1) 32 slots) p)%logic.
Proof.
  intros Hi Hlen.
  assert (0 <= i < @Zlength slot_type slots) as Hi' by (rewrite Hlen; exact Hi).
  pose proof (@upd_Znth_Zlength slot_type i slots x Hi') as Hlength.
  etransitivity.
  { exact (slot_split sh (@upd_Znth slot_type i slots x) p i Hi (eq_trans Hlength Hlen)). }
  rewrite upd_Znth_same, sublist_upd_Znth_l, sublist_upd_Znth_r by lia.
  reflexivity.
Qed.

Lemma put_slots live spare j :
  Zlength (slot_repr live spare) = 32 -> Zlength live < 32 ->
  upd_Znth (Zlength live) (slot_repr live spare) (repr_item j) =
  slot_repr (live ++ [j]) (sublist 1 (Zlength spare) spare).
Proof.
  intros H Hlen.
  unfold slot_repr in *; rewrite Zlength_app, Zlength_map in H.
  destruct spare as [|head tail]; [rewrite Zlength_nil in H; lia |].
  rewrite upd_Znth_app2, Zlength_map by (rewrite Zlength_map; lia).
  rewrite Z.sub_diag, upd_Znth0, map_app.
  rewrite Zlength_cons, sublist_S_cons by lia.
  replace (Z.succ (Zlength tail) - 1) with (Zlength tail) by lia.
  rewrite sublist_same, <- app_assoc by lia. reflexivity.
Qed.

Ltac passes post :=
  forward_if post;
  [ forward; entailer!
  | assert_PROP False by (entailer!; rep_lia); contradiction
  | ].

Ltac put_asserts sh sj sid p src k na nb slots jid b number owner ch :=
  let j := constr:(mk_item jid b number owner) in
  let post := constr:(PROP () LOCAL (temp _buffer p; temp _task src)
            SEP (data_at sh t_buffer (fields k na nb slots) p;
                 data_at sj t_task (repr_item j) src;
                 data_at sid tuchar (Vint (Int.repr ch)) jid)) in
  forward; passes post; forward; passes post;
  forward; forward;
  [entailer!; unfold tc_val; simpl; rep_lia | ];
  forward;
  let digit := constr:(PROP () LOCAL (temp _buffer p; temp _task src; temp _first (Vint (Int.repr ch)))
            SEP (data_at sh t_buffer (fields k na nb slots) p;
                 data_at sj t_task (repr_item j) src;
                 data_at sid tuchar (Vint (Int.repr ch)) jid)) in
  passes digit; passes post.

Lemma slot_compatible p i : 0 <= i < 32 -> field_compatible t_buffer [] p ->
  field_compatible t_buffer (ArraySubsc i :: gslots) p.
Proof.
  intros Hi Hp.
  unfold gslots.
  rewrite (@field_compatible_cons CompSpecs t_buffer (ArraySubsc i) [StructField _slots] p).
  split; [exact Hi |].
  rewrite (@field_compatible_cons CompSpecs t_buffer (StructField _slots) [] p).
  split; [vm_compute; auto | exact Hp].
Qed.

Ltac put_copy sh sj sid p src k na nb slots jid b number owner ch Hlen :=
  let j := constr:(mk_item jid b number owner) in
  let total := constr:(na + nb) in
  let post := constr:(PROP () LOCAL (temp _buffer p; temp _task src; temp _total (Vint (Int.repr total)))
            SEP (data_at sh t_buffer (fields k na nb slots) p;
                 data_at sj t_task (repr_item j) src;
                 data_at sid tuchar (Vint (Int.repr ch)) jid)) in
  forward_call (sh, p, k, na, nb, slots);
  [ unfold legal_counts; lia | ];
  forward; passes post;
  forward; cbv beta iota delta [repr_item item_id item_b item_value item_owner lane_value lane_index];
  do 2 forward; passes post;
  let Hindex := fresh "Hindex" in
  let Hbase := fresh "Hbase" in
  let Hcompat := fresh "Hcompat" in
  assert (0 <= total < 32) as Hindex by lia;
  assert_PROP (field_compatible t_buffer [] p) as Hbase by entailer!;
  pose proof (slot_compatible p total Hindex Hbase) as Hcompat;
  rewrite (buffer_split sh k na nb slots p), (slot_split sh slots p total Hindex Hlen);
  repeat progress flatten_sepcon_in_SEP;
  forward_call (sh, sj, slotaddr p total, src, j, Znth total slots);
  [entailer!; unfold slotaddr; rewrite field_compatible_field_address by assumption; reflexivity | ];
  gather_SEP 0 2 3 4 5 6;
  replace_SEP 0 (data_at sh t_buffer (fields k na nb (upd_Znth total slots (repr_item j))) p)
    by (rewrite (buffer_split sh k na nb _ p), (slot_update sh slots p total (repr_item j) Hindex Hlen); entailer!).


Ltac put_finish sh p k na nb live spare slots jid b number owner Hlength Hpost :=
  let j := constr:(mk_item jid b number owner) in
  let na' := eval cbv beta iota in (if b then na else na + 1) in
  let nb' := eval cbv beta iota in (if b then nb + 1 else nb) in
  do 2 forward;
  cbv beta iota delta [repr_item item_id item_b item_value item_owner lane_value lane_index];
  do 2 forward;
  rewrite add_repr;
  let equation := fresh "Hslots" in
  assert (upd_Znth (na + nb) slots (repr_item j) =
          slot_repr (live ++ [j]) (sublist 1 (Zlength spare) spare)) as equation
    by (unfold slots; replace (na + nb) with (Zlength live) by lia;
        apply put_slots; [exact Hlength | lia]);
  let contents := constr:(slot_repr (live ++ [j]) (sublist 1 (Zlength spare) spare)) in
  change (upd_Znth (na + nb) slots _) with (upd_Znth (na + nb) slots (repr_item j));
  rewrite equation;
  forward_call (sh, p, k, na', nb', contents);
  [pose proof (proj1 Hpost); cbn [count_delta Bool.eqb] in *; unfold legal_counts in *; lia | ];
  entailer!; cbn [count_delta Bool.eqb]; apply derives_refl.

Theorem body_buffer_put : semax_body Vprog Gprog f_buffer_put put_spec.
Proof.
  start_function.
  pose proof (ok_append k na nb live j H H3 H1 H2) as Hpost.
  pose proof (counts_sum k na nb live H) as Hoccupied.
  destruct H as (Hcounts & Hna & Hnb & Hid).
  destruct Hcounts as (Hk & Ha & Hb & Hsum).
  set (slots := slot_repr live spare) in *.
  forward_call (sh, p, k, na, nb, slots).
  { unfold legal_counts; lia. }
  destruct j as [jid b number owner].
  destruct b; cbn [item_id item_b] in *.
  - put_asserts sh sj sid p src k na nb slots jid true number owner ch.
    put_copy sh sj sid p src k na nb slots jid true number owner ch H0.
    put_finish sh p k na nb live spare slots jid true number owner H0 Hpost.
  - put_asserts sh sj sid p src k na nb slots jid false number owner ch.
    put_copy sh sj sid p src k na nb slots jid false number owner ch H0.
    put_finish sh p k na nb live spare slots jid false number owner H0 Hpost.
Qed.
