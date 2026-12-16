From VST.floyd Require Import proofauto.
From SemFlow Require Import BufferClight Buffer BufferPut BufferLists.
#[local] Existing Instance item_default.

Lemma Znth_defaults_agree {A} (d e : Inhabitant A) (l : list A) i :
  0 <= i < Zlength l -> @Znth A d i l = @Znth A e i l.
Proof.
  intros Hi. unfold Znth; rewrite !if_false by lia.
  apply nth_indep. rewrite Zlength_correct in Hi; lia.
Qed.

Ltac rewrite_live_index i slots live :=
  cbv beta iota delta [fields];
  match goal with
  | |- context [@Znth ?T ?inh ?j ?l] =>
    unify i j; unify slots l;
    let h := fresh "Hslot" in
    assert (@Znth T inh i slots = repr_item (Znth i live)) as h
      by (transitivity (Znth i slots);
          [apply Znth_defaults_agree; change (0 <= i < @Zlength slot_type slots); lia |
           apply live_Znth; lia]);
    rewrite h; clear h
  end.

Lemma int_zero_not_one : Int.repr 0 <> Int.repr 1.
Proof. intro H; vm_compute in H; discriminate H. Qed.

Lemma slot_suffix_split sh (slots : slots_type) p n :
  0 <= n < 32 -> Zlength slots = 32 ->
  array_at sh t_buffer gslots n 32 (sublist n 32 slots) p =
  (array_at sh t_buffer gslots n n [] p *
   data_at sh t_task (Znth n slots) (slotaddr p n) *
   array_at sh t_buffer gslots (n + 1) 32 (sublist (n + 1) 32 slots) p)%logic.
Proof.
  intros Hn Hlen.
  assert (Zlength (sublist n 32 slots) = 32 - n) as Hs by (apply Zlength_sublist; lia).
  assert (JMeq (Znth n slots) (Znth (n - n) (sublist n 32 slots))) as Hv.
  { rewrite Znth_sublist by lia. now replace (n - n + n) with n by lia. }
  rewrite (@split3_array_at CompSpecs sh t_buffer gslots n n 32 (sublist n 32 slots)
             (Znth n slots) p ltac:(lia) Hs Hv).
  rewrite Z.sub_diag, sublist_nil by lia.
  rewrite sublist_sublist by lia.
  replace (n + 1 - n + n) with (n + 1) by lia.
  replace (32 - n + n) with 32 by lia.
  rewrite (@field_at_data_at CompSpecs sh t_buffer (ArraySubsc n :: gslots) (Znth n slots) p).
  reflexivity.
Qed.

Definition scan_inv sh dstsh p dst b k na nb live slots old i :=
  PROP (0 <= i <= na + nb;
        forall n, 0 <= n < i -> item_b (Znth n live) <> b)
  LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
         temp _total (Vint (Int.repr (na + nb))); temp _index (Vint (Int.repr i)))
  SEP (data_at sh t_buffer (fields k na nb slots) p; data_at dstsh t_task old dst).

Definition scan_continue sh dstsh p dst b k na nb live slots old i :=
  PROP (0 <= i < na + nb;
        forall n, 0 <= n < i + 1 -> item_b (Znth n live) <> b)
  LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
         temp _total (Vint (Int.repr (na + nb))); temp _index (Vint (Int.repr i)))
  SEP (data_at sh t_buffer (fields k na nb slots) p; data_at dstsh t_task old dst).

Definition found_inv sh dstsh p dst b k na nb live slots old i :=
  PROP (first_in_lane b live i)
  LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
         temp _total (Vint (Int.repr (na + nb))); temp _index (Vint (Int.repr i)))
  SEP (data_at sh t_buffer (fields k na nb slots) p; data_at dstsh t_task old dst).

(* While the array moves, the shared count of the selected lane is 32,
   outside legal_counts. The private temporary holds the count to publish
   after the final copy. The loop bound uses the original total. *)
Definition shift_inv sh dstsh p dst b k na nb live slots i next :=
  PROP (i + 1 <= next <= na + nb)
  LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
         temp _remaining (Vint (Int.repr ((if b then nb else na) - 1)));
         temp _total (Vint (Int.repr (na + nb))); temp _next (Vint (Int.repr next)))
  SEP (data_at sh t_buffer (fields k (if b then na else 32) (if b then 32 else nb)
                                   (shifted slots i (next - 1))) p;
       data_at dstsh t_task (repr_item (Znth i live)) dst).

Definition shift_continue sh dstsh p dst b k na nb live slots i next :=
  PROP (i + 1 <= next < na + nb)
  LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
         temp _remaining (Vint (Int.repr ((if b then nb else na) - 1)));
         temp _total (Vint (Int.repr (na + nb))); temp _next (Vint (Int.repr next)))
  SEP (data_at sh t_buffer (fields k (if b then na else 32) (if b then 32 else nb)
                                   (shifted slots i next)) p;
       data_at dstsh t_task (repr_item (Znth i live)) dst).

Ltac get_start sh dstsh p dst b k na nb slots old :=
  let post := constr:(PROP () LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b))
             SEP (data_at sh t_buffer (fields k na nb slots) p; data_at dstsh t_task old dst)) in
  passes post;
  cbv beta iota delta [lane_value lane_index];
  forward;
  forward_if;
  [ forward; Exists false; entailer!; try cancel
  | ];
  forward_call (sh, p, k, na, nb, slots);
  [ unfold legal_counts; lia | ];
  forward.

(* Copy out the first match. The buffer representation itself is unchanged. *)
Ltac get_copy_out sh dstsh p dst b k na nb live slots old i Hlen Hid Hbase :=
  let Hi := fresh "Hi" in
  let Haddr := fresh "Haddr" in
  let Hitem := fresh "Hitem" in
  assert (0 <= i < 32) as Hi by lia;
  assert (isptr (item_id (Znth i live))) as Hitem
    by (apply Forall_Znth with (i := i) in Hid; auto; lia);
  let post := constr:(PROP ()
    LOCAL (temp _buffer p; temp _task dst; temp _type (lane_value b);
           temp _total (Vint (Int.repr (na + nb))); temp _index (Vint (Int.repr i)))
    SEP (data_at sh t_buffer (fields k na nb slots) p; data_at dstsh t_task old dst)) in
  (* first_in_lane and counts_sum exclude the _exit guard. *)
  forward_if post;
  [ assert_PROP False by (entailer!; rep_lia); contradiction
  | forward; entailer!
  | ];
  assert_PROP (field_compatible t_buffer [] p) as Hbase by entailer!;
  pose proof (slot_compatible p i Hi Hbase) as Haddr;
  rewrite (buffer_split sh k na nb slots p), (slot_split sh slots p i Hi Hlen);
  rewrite_live_index i slots live;
  repeat progress flatten_sepcon_in_SEP;
  forward_call (dstsh, sh, dst, slotaddr p i, Znth i live, old);
  [entailer!; unfold slotaddr; rewrite field_compatible_field_address by assumption; reflexivity | ];
  gather_SEP 1 2 3 4 5 6;
  replace_SEP 0 (data_at sh t_buffer (fields k na nb slots) p)
    by (rewrite (buffer_split sh k na nb slots p), (slot_split sh slots p i Hi Hlen);
        rewrite_live_index i slots live; entailer!).

Ltac get_mark k b na nb slots ma mb :=
  let lane := eval cbv beta iota delta [lane_index] in (lane_index b) in
  cbv beta iota delta [lane_value lane_index];
  do 2 forward;
  rewrite sub_repr;
  forward;
  change (fst (fields k na nb slots),
      (upd_Znth lane [Vint (Int.repr na); Vint (Int.repr nb)] (Vint (Int.repr 32)), slots))
    with (fields k ma mb slots).

(* Split the array into disjoint adjacent cells, preserving the unshifted suffix. *)
Ltac get_shift_copy sh p k na nb live slots i next Hid Hbase :=
  let cur := fresh "cur" in
  let Hcur := fresh "Hcur" in
  let Hdst := fresh "Hdst" in
  let Hsrc := fresh "Hsrc" in
  let Hc_dst := fresh "Hc_dst" in
  let Hc_src := fresh "Hc_src" in
  let Hnext := fresh "Hnext" in
  let Hunchanged := fresh "Hunchanged" in
  let Hvalue := fresh "Hvalue" in
  let Hshift := fresh "Hshift" in
  set (cur := shifted slots i (next - 1));
  assert (Zlength cur = 32) as Hcur by (unfold cur; rewrite shifted_length; lia);
  assert (0 <= next - 1 < 32) as Hdst by lia;
  assert (0 <= next < 32) as Hsrc by lia;
  pose proof (slot_compatible p (next - 1) Hdst Hbase) as Hc_dst;
  pose proof (slot_compatible p next Hsrc Hbase) as Hc_src;
  assert (isptr (item_id (Znth next live))) as Hnext
    by (apply Forall_Znth with (i := next) in Hid; auto; lia);
  assert (Znth next cur = Znth next slots) as Hunchanged
    by (unfold cur; rewrite shifted_index by lia;
        rewrite (proj2 (Z.ltb_ge next (next - 1))), Bool.andb_false_r by lia; reflexivity);
  assert (Znth next cur = repr_item (Znth next live)) as Hvalue
    by (rewrite Hunchanged; apply live_Znth; lia);
  rewrite (buffer_split sh k na nb cur p), (slot_split sh cur p (next - 1) Hdst Hcur);
  replace (next - 1 + 1) with next by lia;
  rewrite (slot_suffix_split sh cur p next Hsrc Hcur), Hvalue;
  repeat progress flatten_sepcon_in_SEP;
  forward_call (sh, sh, slotaddr p (next - 1), slotaddr p next, Znth next live, Znth (next - 1) cur);
  [entailer!; unfold slotaddr; rewrite !field_compatible_field_address by assumption; reflexivity | ];
  gather_SEP 0 1 2 3 4 5 6 7;
  replace_SEP 0 (data_at sh t_buffer
      (fields k na nb (upd_Znth (next - 1) cur (repr_item (Znth next live)))) p)
    by (rewrite (buffer_split sh k na nb _ p), (slot_update sh cur p (next - 1) _ Hdst Hcur);
        replace (next - 1 + 1) with next by lia;
        rewrite (slot_suffix_split sh cur p next Hsrc Hcur), Hvalue; entailer!);
  pose proof (shifted_update slots i (next - 1) ltac:(lia) ltac:(lia)) as Hshift;
  replace (next - 1 + 1) with next in Hshift by lia;
  rewrite <- Hvalue, Hunchanged; unfold cur; rewrite Hshift.

Ltac get_finish sh p b k na nb ma mb live spare slots i Hok Hfirst :=
  let lane := eval cbv beta iota delta [lane_index] in (lane_index b) in
  let na' := eval cbv beta iota in (if b then na else na - 1) in
  let nb' := eval cbv beta iota in (if b then nb - 1 else nb) in
  let newcount := eval cbv beta iota in (if b then nb' else na') in
  let tail_slots := fresh "tail_slots" in
  let remaining_slots := fresh "remaining_slots" in
  let Hpost := fresh "Hpost" in
  let Hrem := fresh "Hrem" in
  replace (na + nb - 1) with (Zlength live - 1) by lia;
  unfold slots at 1;
  rewrite shifted_final by (assumption || lia);
  cbv beta iota delta [lane_value lane_index];
  forward;
  set (tail_slots := sublist (Zlength live - 1) 32 (slot_repr live spare));
  set (remaining_slots := slot_repr (remove_Znth i live) tail_slots);
  change (fst (fields k ma mb remaining_slots),
      (upd_Znth lane [Vint (Int.repr ma); Vint (Int.repr mb)] (Vint (Int.repr newcount)), remaining_slots))
    with (fields k na' nb' remaining_slots);
  pose proof (ok_remove b k na nb live i Hok Hfirst) as Hpost;
  cbn [count_delta Bool.eqb] in Hpost; rewrite Z.sub_0_r in Hpost;
  forward_call (sh, p, k, na', nb', remaining_slots);
  [exact (proj1 Hpost) | ];
  forward; Exists true; Exists i tail_slots;
  assert (Zlength remaining_slots = 32) as Hrem
    by (unfold remaining_slots, tail_slots; rewrite <- shifted_final by (assumption || lia);
        change (Zlength (shifted slots i (Zlength live - 1)) = 32);
        rewrite shifted_length by lia; assumption);
  entailer!; cbn [count_delta Bool.eqb] in *; rewrite ?Z.sub_0_r in *; auto; apply derives_refl.

Ltac prove_get sh dstsh p dst b k na nb live spare slots old Hok Hlen Hid :=
  get_start sh dstsh p dst b k na nb slots old;
  let w := fresh "w" in
  let Hw := fresh "Hw" in
  let Hwb := fresh "Hwb" in
  pose proof (lane_item_index b live ltac:(congruence)) as [w [Hw Hwb]];
  forward_loop (EX i : Z, scan_inv sh dstsh p dst b k na nb live slots old i)
    continue: (EX i : Z, scan_continue sh dstsh p dst b k na nb live slots old i)
    break: (EX i : Z, found_inv sh dstsh p dst b k na nb live slots old i);
  [ unfold scan_inv; Exists 0; entailer!
  | let i := fresh "i" in
    Intros i; unfold scan_inv; Intros;
    assert (i < na + nb)
      by (destruct (Z_lt_ge_dec w i) as [|]; [| lia]; exfalso;
          match goal with Hprefix : forall n : Z, 0 <= n < i -> _ |- _ =>
            apply (Hprefix w ltac:(lia) Hwb) end);
    let post := eval unfold scan_inv in (scan_inv sh dstsh p dst b k na nb live slots old i) in
    passes post;
    forward;
    [rewrite_live_index i slots live; entailer!; destruct (item_b (Znth i live)); reflexivity | ];
    rewrite_live_index i slots live;
    forward_if;
    [ forward; unfold found_inv; Exists i; entailer!;
      unfold first_in_lane; repeat split; try lia; try assumption;
      cbv beta iota delta [repr_item lane_value] in *;
      destruct (item_b (Znth i live)); cbv beta iota delta [lane_index] in *;
      solve [congruence | exfalso; apply int_zero_not_one; congruence]
    | forward; unfold scan_continue; Exists i; entailer!;
      let n := fresh "n" in
      let Hn := fresh "Hn" in
      intros n Hn; destruct (Z_lt_ge_dec n i);
      [ match goal with Hprefix : forall n : Z, 0 <= n < i -> _ |- _ =>
          apply Hprefix; lia end
      | replace n with i by lia; cbv beta iota delta [repr_item lane_value] in *;
        destruct (item_b (Znth i live)); cbv beta iota delta [lane_index] in *; congruence ] ]
  | let i := fresh "i" in
    Intros i; unfold scan_continue; Intros; forward; unfold scan_inv; Exists (i + 1); entailer!
  | let i := fresh "i" in
    Intros i; unfold found_inv; Intros;
    let Hi := fresh "Hi" in
    let Hbase := fresh "Hbase" in
    assert (0 <= i < Zlength live) as Hi by (unfold first_in_lane in *; lia);
    get_copy_out sh dstsh p dst b k na nb live slots old i Hlen Hid Hbase;
    let ma := eval cbv beta iota in (if b then na else 32) in
    let mb := eval cbv beta iota in (if b then 32 else nb) in
    get_mark k b na nb slots ma mb;
    forward_loop (EX next : Z, shift_inv sh dstsh p dst b k na nb live slots i next)
      continue: (EX next : Z, shift_continue sh dstsh p dst b k na nb live slots i next)
      break: (shift_inv sh dstsh p dst b k na nb live slots i (na + nb));
    [ forward; unfold shift_inv; Exists (i + 1);
      replace (i + 1 - 1) with i by lia; rewrite shifted_initial by lia; entailer!
    | let next := fresh "next" in
      Intros next; unfold shift_inv; Intros; forward_if;
      [ get_shift_copy sh p k ma mb live slots i next Hid Hbase;
        unfold shift_continue; Exists next; entailer!
      | assert (next = na + nb) as -> by lia; forward; unfold shift_inv; entailer! ]
    | let next := fresh "next" in
      Intros next; unfold shift_continue; Intros; forward;
      unfold shift_inv; Exists (next + 1); replace (next + 1 - 1) with next by lia; entailer!
    | unfold shift_inv; Intros;
      match goal with Hfirst : first_in_lane b live i |- _ =>
        get_finish sh p b k na nb ma mb live spare slots i Hok Hfirst end ] ].

Theorem body_buffer_get : semax_body Vprog Gprog f_buffer_get get_spec.
Proof.
  start_function.
  pose proof H as Hok.
  pose proof (counts_sum k na nb live H) as Hoccupied.
  destruct H as (Hcounts & Hna & Hnb & Hid).
  destruct Hcounts as (Hk & Ha & Hb & Hsum).
  set (slots := slot_repr live spare) in *.
  forward_call (sh, p, k, na, nb, slots).
  { unfold legal_counts; lia. }
  destruct b.
  - prove_get sh dstsh p dst true k na nb live spare slots old Hok H0 Hid.
  - prove_get sh dstsh p dst false k na nb live spare slots old Hok H0 Hid.
Qed.
