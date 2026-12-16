From VST.floyd Require Import proofauto.
From SemFlow Require Import Buffer.
#[local] Existing Instance item_default.

Lemma live_Znth live spare i : 0 <= i < Zlength live ->
  Znth i (slot_repr live spare) = repr_item (Znth i live).
Proof. intros Hi; unfold slot_repr; rewrite Znth_app1, Znth_map; auto; rewrite Zlength_map; lia. Qed.

Lemma lane_item_index b live : occupancy b live <> 0 ->
  exists i, 0 <= i < Zlength live /\ item_b (Znth i live) = b.
Proof.
  unfold occupancy, lane_items.
  destruct (filter _ live) as [|j rest] eqn:Hfilter; [easy |].
  intros _. assert (In j (filter (fun j => eqb b (item_b j)) live)) as H.
  { rewrite Hfilter; left; reflexivity. }
  apply filter_In in H as [Hin Hb]. apply In_Znth_iff in Hin as [i [Hi <-]].
  exists i; split; auto. symmetry; now apply Bool.eqb_true_iff.
Qed.

Lemma filter_all_false {A} (f : A -> bool) (l : list A) :
  (forall j, In j l -> f j = false) -> filter f l = [].
Proof.
  induction l as [|j rest IH]; simpl; auto.
  intros H; rewrite H by auto. apply IH; auto.
Qed.

Lemma sublist_remove_split {A} `{Inhabitant A} (l : list A) i :
  0 <= i < Zlength l ->
  l = sublist 0 i l ++ Znth i l :: sublist (i + 1) (Zlength l) l.
Proof.
  intros Hi. rewrite <- sublist_next by lia.
  rewrite (sublist_rejoin 0 i (Zlength l) l) by lia. now rewrite sublist_same by lia.
Qed.

(* Removing the first matching item consumes precisely the abstract lane head.
   Filtering for the other lane gives the original lane unchanged. *)
Theorem get_lane_projection b live i : first_in_lane b live i ->
  lane_items b live = Znth i live :: lane_items b (remove_Znth i live) /\
  lane_items (negb b) live = lane_items (negb b) (remove_Znth i live).
Proof.
  intros (Hi & Hlane & Hprefix).
  set (prefix := sublist 0 i live).
  set (suffix := sublist (i + 1) (Zlength live) live).
  set (j := Znth i live) in *.
  assert (lane_items b prefix = []) as Hempty.
  {
    unfold lane_items; apply filter_all_false. intros x Hx.
    apply In_Znth_iff in Hx as [n [Hn <-]].
    unfold prefix in *; rewrite Zlength_sublist in Hn by lia.
    rewrite Znth_sublist by lia; rewrite Z.add_0_r.
    destruct (eqb b (item_b (Znth n live))) eqn:He; auto.
    exfalso; apply (Hprefix n); [lia | exact (eq_sym (proj1 (Bool.eqb_true_iff _ _) He))].
  }
  unfold remove_Znth; fold prefix suffix.
  pose proof (sublist_remove_split live i Hi) as Esplit.
  fold prefix suffix j in Esplit.
  split.
  - rewrite Esplit at 1. unfold lane_items at 1.
    rewrite filter_app. fold (lane_items b prefix). rewrite Hempty; simpl.
    rewrite Hlane, Bool.eqb_reflx. unfold lane_items; rewrite filter_app.
    fold (lane_items b prefix); now rewrite Hempty.
  - rewrite Esplit at 1. unfold lane_items; rewrite !filter_app. simpl.
    rewrite Hlane. now destruct b.
Qed.

Lemma ok_remove b k na nb live i : buffer_ok k na nb live -> first_in_lane b live i ->
  buffer_ok k (na - count_delta b false) (nb - count_delta b true) (remove_Znth i live).
Proof.
  intros ([Hk [Ha [Hb Hsum]]] & Hna & Hnb & Hid) Hfirst.
  pose proof (get_lane_projection b live i Hfirst) as [Hselected Hother].
  assert (forall c, 0 <= occupancy c (remove_Znth i live)) as Hnonneg
    by (intros; apply Zlength_nonneg).
  pose proof (Hnonneg true). pose proof (Hnonneg false).
  unfold buffer_ok, occupancy, legal_counts.
  destruct b; cbn [count_delta Bool.eqb negb] in *; unfold occupancy in *.
  - rewrite Hother in Hna. rewrite Hselected, Zlength_cons in Hnb.
    repeat split; try lia; unfold remove_Znth; apply Forall_app;
      split; apply Forall_sublist; assumption.
  - rewrite Hselected, Zlength_cons in Hna. rewrite Hother in Hnb.
    repeat split; try lia; unfold remove_Znth; apply Forall_app;
      split; apply Forall_sublist; assumption.
Qed.

(* Slots in [first,next) have already been shifted one place to the left. *)
Definition shifted {A} (slots : list A) (first next : Z) :=
  sublist 0 first slots ++ sublist (first + 1) (next + 1) slots ++ sublist next (Zlength slots) slots.

Lemma shifted_initial {A} (slots : list A) i :
  0 <= i <= Zlength slots -> shifted slots i i = slots.
Proof.
  intros Hi. unfold shifted. rewrite sublist_nil by lia. simpl.
  rewrite sublist_rejoin by lia. now rewrite sublist_same by lia.
Qed.

Lemma shifted_length {A} (slots : list A) i j :
  0 <= i <= j -> j < Zlength slots -> Zlength (shifted slots i j) = Zlength slots.
Proof. intros; unfold shifted; rewrite !Zlength_app, !Zlength_sublist; lia. Qed.

Lemma shifted_index {A} `{Inhabitant A} (slots : list A) i j n :
  0 <= i <= j -> j < Zlength slots -> 0 <= n < Zlength slots ->
  Znth n (shifted slots i j) = Znth (if andb (i <=? n) (n <? j) then n + 1 else n) slots.
Proof.
  intros Hij Hj Hn. unfold shifted.
  destruct (Z.lt_ge_cases n i) as [Hleft | Hright].
  - rewrite (proj2 (Z.leb_gt i n)) by lia. simpl.
    rewrite Znth_app1, Znth_sublist by (try rewrite Zlength_sublist; lia).
    now rewrite Z.add_0_r.
  - rewrite (proj2 (Z.leb_le i n)) by lia. simpl.
    rewrite Znth_app2, Zlength_sublist by (try rewrite Zlength_sublist; lia).
    replace (i - 0) with i by lia.
    destruct (Z.lt_ge_cases n j) as [Hmid | Hlast].
    + rewrite (proj2 (Z.ltb_lt n j)) by lia.
      rewrite Znth_app1, Znth_sublist by (try rewrite Zlength_sublist; lia).
      f_equal; lia.
    + rewrite (proj2 (Z.ltb_ge n j)) by lia.
      rewrite Znth_app2, Zlength_sublist by (try rewrite Zlength_sublist; lia).
      rewrite Znth_sublist by lia. f_equal; lia.
Qed.

Lemma shifted_update {A} `{Inhabitant A} (slots : list A) i j :
  0 <= i <= j -> j + 1 < Zlength slots ->
  upd_Znth j (shifted slots i j) (Znth (j + 1) slots) = shifted slots i (j + 1).
Proof.
  intros Hij Hj. apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite shifted_length; lia).
    rewrite !shifted_length by lia; reflexivity.
  - intros n Hn. rewrite upd_Znth_Zlength, shifted_length in Hn by (try rewrite shifted_length; lia).
    destruct (Z.eq_dec n j) as [-> | Hne].
    + rewrite upd_Znth_same, shifted_index by (try rewrite shifted_length; lia).
      rewrite (proj2 (Z.leb_le i j)) by lia. rewrite (proj2 (Z.ltb_lt j (j + 1))) by lia.
      reflexivity.
    + rewrite upd_Znth_diff, !shifted_index by (try rewrite shifted_length; lia).
      destruct (i <=? n) eqn:Hin; simpl; auto.
      destruct (n <? j) eqn:Hb, (n <? j + 1) eqn:Hb'; auto;
        repeat match goal with
        | Hlt : (_ <? _) = true |- _ => apply Z.ltb_lt in Hlt
        | Hge : (_ <? _) = false |- _ => apply Z.ltb_ge in Hge
        end; lia.
Qed.

Lemma shifted_final live spare i :
  0 <= i < Zlength live -> Zlength (slot_repr live spare) = 32 ->
  shifted (slot_repr live spare) i (Zlength live - 1) =
  slot_repr (remove_Znth i live) (sublist (Zlength live - 1) 32 (slot_repr live spare)).
Proof.
  intros Hi Hlen. unfold shifted. rewrite Hlen.
  replace (Zlength live - 1 + 1) with (Zlength live) by lia.
  unfold slot_repr at 1 2 4, remove_Znth.
  rewrite (@sublist_app1 slot_type 0 i (map repr_item live) spare),
          (@sublist_app1 slot_type (i + 1) (Zlength live) (map repr_item live) spare)
    by (try rewrite Zlength_map; lia).
  rewrite !sublist_map, map_app, app_assoc. reflexivity.
Qed.
