From Coq Require Import List ZArith Lia Bool Sorting.Permutation.
From SemFlow Require Import Protocol Input Safety Progress Fair.
Import ListNotations.
Local Open Scope Z_scope.

(* 从输入任务表到各生产者计划。先证明一个通用结论，按键筛选并依次拼接
   各组，只要键列表没有重复且覆盖所有输入项，结果就是原列表的一个排列。
   filter 还会保持同一组内的先后次序。 *)
Section Partition.
Context {Item Key : Type} (key : Item -> Key) (eqb : Key -> Key -> bool).
Hypothesis key_eq : forall x y, eqb x y = true <-> x = y.
Definition distribute keys xs := concat (map (fun k => filter (fun x => eqb (key x) k) xs) keys).

Lemma distribute_bucket k keys xs :
  distribute (k :: keys) xs = filter (fun x => eqb (key x) k) xs ++ distribute keys xs.
Proof. reflexivity. Qed.

Lemma distribute_not_in keys x xs : ~ In (key x) keys -> distribute keys (x :: xs) = distribute keys xs.
Proof.
  intro H; induction keys as [|k tail IH]; [reflexivity |].
  rewrite !distribute_bucket. cbn [filter].
  destruct (eqb (key x) k) eqn:E.
  - apply key_eq in E; subst; exfalso; apply H; now left.
  - rewrite IH; [reflexivity | intro HIn; apply H; now right].
Qed.

(* 把一项 x 加到输入开头。若首组就匹配，其他组不会再接收 x。
   若首组不匹配，越过该组，递归地在后续组中找到它的位置。 *)
Lemma distribute_cons keys x xs : NoDup keys -> In (key x) keys ->
  Permutation (x :: distribute keys xs) (distribute keys (x :: xs)).
Proof.
  intros N IN. induction N as [|k keys Other N IH]; [contradiction |].
  destruct IN as [Eq|IN].
  - subst k. rewrite !distribute_bucket; cbn [filter].
    rewrite (proj2 (key_eq (key x) (key x)) eq_refl).
    rewrite (distribute_not_in _ _ xs Other). reflexivity.
  - assert (E: eqb (key x) k = false).
    { destruct (eqb (key x) k) eqn:R; [|reflexivity]. apply key_eq in R; subst; contradiction. }
    rewrite !distribute_bucket; cbn [filter]. rewrite E.
    eapply Permutation_trans; [apply Permutation_middle |].
    apply Permutation_app_head. now apply IH.
Qed.

Lemma distribution_complete keys xs : NoDup keys -> Forall (fun x => In (key x) keys) xs ->
  Permutation xs (distribute keys xs).
Proof.
  intros D F; induction F as [|x tail X F IH].
  - clear D; unfold distribute; induction keys; simpl; auto.
  - eapply Permutation_trans; [apply perm_skip; exact IH | now apply distribute_cons].
Qed.
End Partition.

(* 具体到 SemFlow，键由类别和组内编号共同组成。PA1 与 PB1 的编号
   都是 1，但属于不同的组，因此不会拿到同一份任务。 *)
Definition task_key j := (task_kind j, producer j).
Definition matching k l := same_kind (fst k) (fst l) && Z.eqb (snd k) (snd l).
Lemma matching_eq k l : matching k l = true <-> k = l.
Proof.
  destruct k as [[] i], l as [[] j]; cbn [matching fst snd same_kind andb];
    try (rewrite Z.eqb_eq; split; congruence); split; congruence.
Qed.
Definition keys conf t := map (fun n => (t, Z.of_nat n)) (seq 1 (Z.to_nat (group_size conf Produces t))).
Lemma keys_injective (t : Kind) (xs : list nat) : NoDup xs -> NoDup (map (fun n => (t, Z.of_nat n)) xs).
Proof.
  intro H; induction H as [|x xs N D IH]; constructor; try assumption.
  intro IN; apply in_map_iff in IN as [y [E IN]]. apply N.
  assert (x = y) by (injection E as E; lia). now subst.
Qed.
(* 各组由连续且不重复的编号生成，跨组则由 A、B 两个构造子区分。 *)
Lemma producer_keys_unique conf : NoDup (keys conf A ++ keys conf B).
Proof.
  assert (AKeys : NoDup (keys conf A)) by (apply keys_injective, seq_NoDup).
  assert (BKeys : NoDup (keys conf B)) by (apply keys_injective, seq_NoDup).
  unfold keys in *. remember (seq 1 (Z.to_nat (group_size conf Produces A))) as a.
  remember (seq 1 (Z.to_nat (group_size conf Produces B))) as b.
  clear Heqa Heqb. induction a as [|n a IH]; [exact BKeys |].
  cbn [map app] in *. inversion AKeys as [|? ? NotA Tail]; constructor.
  - rewrite in_app_iff; intros [X|Y]; [contradiction |].
    apply in_map_iff in Y as [? [E _]]; discriminate.
  - auto.
Qed.
(* Input.v 已验证生产者编号范围，因此每个合法任务都能找到对应的键。 *)
Lemma configured_key_present conf words rs : data_records conf words rs ->
  Forall (fun j => In (task_key j) (keys conf A ++ keys conf B)) (tasks rs).
Proof.
  intros D; pose proof (configured_task_results _ _ _ D) as T.
  rewrite Forall_forall in *. intros j J; specialize (T j J).
  destruct T as [_ [_ Bnd]]. unfold task_key, keys; rewrite in_app_iff.
  assert (T' : In (task_kind j, producer j)
    (map (fun n => (task_kind j, Z.of_nat n)) (seq 1 (Z.to_nat (group_size conf Produces (task_kind j)))))).
  { apply in_map_iff; exists (Z.to_nat (producer j)); split.
    - f_equal; apply Z2Nat.id; lia.
    - apply in_seq; lia. }
  now destruct (task_kind j); auto.
Qed.
(* 将键唯一和键覆盖代入通用结论。例如按 PA1、PB1 拼接会把样例的
   [7, 3, 5] 变为 [7, 5, 3]，三份任务仍然各出现一次。 *)
Theorem producer_plans_cover_input bytes conf rs : valid_input bytes conf rs ->
  Permutation (tasks rs) (concat (plans_for conf A rs) ++ concat (plans_for conf B rs)).
Proof.
  intros [_ D]. assert (H : exists words, data_records conf words rs) by (inversion D; eauto).
  destruct H as [words R].
  pose proof (distribution_complete task_key matching matching_eq _ _ (producer_keys_unique conf)
    (configured_key_present _ _ _ R)) as C.
  unfold distribute, keys, plans_for, tasks_for, matching, task_key in *.
  rewrite map_app, concat_app, !map_map in C. exact C.
Qed.

(* 把输入规格接到协议定理上。容量、无死锁和最终完成共用这些下界。 *)
Lemma protocol_requirements {bytes conf rs} (valid : valid_input bytes conf rs) :
  2 <= capacity conf /\ (0 < Z.to_nat (ca_count conf))%nat /\
  (0 < Z.to_nat (cb_count conf))%nat.
Proof.
  destruct (valid_input_bounds _ _ _ valid) as (K & _ & _ & CA & CB & _).
  repeat split; lia.
Qed.

Definition queue_size (l : @Lane Task) := Z.of_nat (length (queue l)).
Definition completed_tasks (s : @State Task) := done (lane_a s) ++ done (lane_b s).

(* 预约但尚未放入的格子也占用许可。capacity_safety 已证明实际队长
   不超过占用量，这里把它的结论按总容量、分类额度的顺序整理好。 *)
Lemma input_queue_limits {bytes conf rs s} (valid : valid_input bytes conf rs)
    (reached : Reachable (input_initial conf rs) s) :
  let na := queue_size (lane_a s) in
  let nb := queue_size (lane_b s) in
  let K := capacity conf in
  na + nb <= K /\ (na <= K - 1 /\ nb <= K - 1).
Proof.
  pose proof (proj1 (protocol_requirements valid)) as minimum.
  destruct (resource_invariant _ _ _ _ _ _ minimum reached) as [balance nonneg].
  destruct (capacity_safety _ _ balance nonneg) as [[_ a] [[_ b] total]].
  exact (conj total (conj a b)).
Qed.

(* 输入任务 → 各生产者的计划 → 当前清单。两次排列都保留每份任务的
   出现次数，因而输入 ID 的唯一性也能传到当前清单。 *)
Lemma input_inventory {bytes conf rs s} (valid : valid_input bytes conf rs)
    (reached : Reachable (input_initial conf rs) s) :
  Permutation (tasks rs) (global_inventory s) /\
  NoDup (map task_id (global_inventory s)).
Proof.
  pose proof (producer_plans_cover_input _ _ _ valid) as assigned.
  pose proof (task_conservation _ _ _ _ _ _ reached) as preserved.
  pose proof (Permutation_trans assigned preserved) as same_tasks.
  split.
  - exact same_tasks.
  - apply (Permutation_NoDup (Permutation_map task_id same_tasks)).
    destruct (valid_input_bounds _ _ _ valid) as (_ & _ & _ & _ & _ & _ & ids).
    exact ids.
Qed.

Lemma input_progress {bytes conf rs s} (valid : valid_input bytes conf rs)
    (reached : Reachable (input_initial conf rs) s) :
  terminal s \/ enabled s.
Proof.
  destruct (protocol_requirements valid) as (K & CA & CB).
  exact (reachable_progress _ _ _ _ _ _ reached K CA CB).
Qed.

(* Fair.v 给出终态及其与生产计划的排列关系，再追溯到原始输入。 *)
Theorem valid_input_abstract_completes bytes conf rs run :
  valid_input bytes conf rs -> execution (input_initial conf rs) run -> weak_progress run ->
  exists n, terminal (run n) /\ Permutation (tasks rs) (completed_tasks (run n)).
Proof.
  intros Valid Ex Fair.
  destruct (protocol_requirements Valid) as (K & CA & CB).
  unfold input_initial in Ex.
  destruct (abstract_normal_completion _ _ _ _ _ run K CA CB Ex Fair) as [n [F P]].
  exists n. split; [exact F |].
  exact (Permutation_trans (producer_plans_cover_input _ _ _ Valid) P).
Qed.
