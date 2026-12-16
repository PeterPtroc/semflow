From Coq Require Import List ZArith Lia Sorting.Permutation.
From SemFlow Require Import Protocol.
Import ListNotations.
Local Open Scope Z_scope.

Section Safety.
Context {Job : Type}.

(* 生产者申请到空位时，任务 j 暂时从 todo 中分离，但还没进队列。
   此时 remaining 必须把 j 算回去，等 PutCommit 后才由 queue 接手。 *)
Definition remaining (p : @Producer Job) : list Job :=
  match p with
  | PWait _ todo | PStored _ todo => todo
  | PReserved _ j todo => j :: todo
  | PExited _ | PReaped _ => []
  end.
Definition submitted (p : @Producer Job) : list Job :=
  rev (match p with
       | PWait ds _ | PStored ds _ | PReserved ds _ _ | PExited ds | PReaped ds => ds
       end).
(* 反转历史得到按提交顺序排列的前缀，再接待生产后缀，即可还原原计划。 *)
Definition plan p := submitted p ++ remaining p.
(* GetCommit 已把任务移出队列。从 CTaken 到 CWork 都由消费者持有，
   直到 Done 才转入完成记录。 *)
Definition held (c : @Consumer Job) : list Job :=
  match c with CTaken j | CWork j => [j] | _ => [] end.
(* flat_map 把各进程的任务清单接在一起。puts 和 gets 是操作历史，
   同一个任务可能在两份历史里都出现，因此清点任务时只算它当前所在的位置。 *)
Definition inventory l := flat_map remaining (ps l) ++ queue l ++ flat_map held (cs l) ++ done l.
Definition global_inventory s := inventory (lane_a s) ++ inventory (lane_b s).
Definition fifo (l : @Lane Job) : Prop := puts l = gets l ++ queue l.
Definition burns (l : @Lane Job) := tally c_burned (cs l).
(* 开始关闭意味着生产者已全部回收。只要有消费者用过退出许可，
   就能推出关闭已发布且本类队列已空，此后也不会有新的放入。 *)
Definition closure_safe l :=
  (closure l <> Open -> Forall reaped_p (ps l)) /\
  (0 < burns l -> closure l = Published /\ queue l = []).
(* 取走的任务要么还在处理，要么已完成。不同消费者可以乱序完成，
   所以这里用排列关系，而上面的 fifo 要求两个列表逐项相等。 *)
Definition consumption_history l := Permutation (gets l) (flat_map held (cs l) ++ done l).
Definition finished_lane (l : @Lane Job) :=
  closure l = Published /\ Forall reaped_p (ps l) /\ Forall reaped_c (cs l).
Definition terminal (s : @State Job) := finished_lane (lane_a s) /\ finished_lane (lane_b s).

Lemma local_actor_counts (x y : @Lane Job) a : LocalStep x a y ->
  length (ps x) = length (ps y) /\ length (cs x) = length (cs y).
Proof. intro H; destruct H; cbn [ps cs]; repeat rewrite length_app; reflexivity || auto. Qed.

Theorem local_producer_order (x y : @Lane Job) a : LocalStep x a y ->
  map plan (ps x) = map plan (ps y).
Proof.
  intro H; destruct H; cbn [ps]; try reflexivity;
    repeat rewrite map_app; cbn [map]; apply f_equal; f_equal;
    unfold plan; cbn [submitted remaining rev]; repeat rewrite <- app_assoc; reflexivity.
Qed.

Lemma permutation_push j (pre mid tail : list Job) :
  Permutation (j :: pre ++ mid ++ tail) (pre ++ mid ++ j :: tail).
Proof. repeat rewrite app_assoc. apply Permutation_middle. Qed.
Lemma permutation_push3 j (pre mid endpre tail : list Job) :
  Permutation (j :: pre ++ mid ++ endpre ++ tail) (pre ++ mid ++ endpre ++ j :: tail).
Proof. repeat rewrite app_assoc. apply Permutation_middle. Qed.

(* 对 LocalStep 分类。多数动作只改变进程阶段，展开清单后两边完全相同。
   剩下三种动作分别将一份任务从生产者移到队尾、从队首移交消费者、
   从消费者移到完成记录。只须证明移动前后互为排列。 *)
Theorem local_task_conservation (x y : @Lane Job) a : LocalStep x a y ->
  Permutation (inventory x) (inventory y).
Proof.
  intro H; destruct H; unfold inventory; cbn [ps cs queue done];
    repeat rewrite flat_map_app; cbn [flat_map remaining held];
    repeat rewrite <- app_assoc; cbn [app]; try reflexivity;
    repeat apply Permutation_app_head.
  - apply permutation_push3.
  - apply permutation_push.
  - apply Permutation_middle.
Qed.

(* 放入时给 puts 和 queue 同时追加 j。取出时把 queue 的首项移到 gets
   末尾，gets ++ queue 保持原样。两种情况都只需列表拼接的结合律。 *)
Theorem local_fifo (x y : @Lane Job) a : LocalStep x a y -> fifo x -> fifo y.
Proof.
  intros H F; destruct H; exact F || (unfold fifo in *; cbn [puts gets queue] in *);
    rewrite F; now rewrite <- app_assoc.
Qed.

Lemma local_get_history (x y : @Lane Job) a : LocalStep x a y ->
  consumption_history x -> consumption_history y.
Proof.
  intros H C; destruct H; exact C || (unfold consumption_history in *;
    cbn [gets cs done] in *; repeat rewrite flat_map_app in *;
    cbn [flat_map held] in *; repeat rewrite <- app_assoc in *; cbn [app] in *); try exact C.
  - eapply Permutation_trans; [apply Permutation_app_tail; exact C |].
    repeat rewrite <- app_assoc. apply Permutation_app_head. symmetry.
    rewrite app_assoc.
    pose proof (Permutation_middle (flat_map held r ++ d) [] j) as P.
    now rewrite app_nil_r in P.
  - eapply Permutation_trans; [exact C |]. apply Permutation_app_head. apply Permutation_middle.
Qed.

Theorem local_closure_safety (x y : @Lane Job) a : LocalStep x a y ->
  closure_safe x -> closure_safe y.
Proof.
  intros H [P E]; destruct H; split; cbn [ps cs closure queue] in *; try exact P;
    unfold burns in *; cbn [cs] in *; repeat rewrite tally_app in *;
    cbn [tally c_burned] in *; try exact E.
  (* 一旦开始关闭，生产者已全部处于 PReaped。于是再放入、退出或回收
     生产者的分支都与此前提矛盾。 *)
  all: try solve [intros F; specialize (P F); apply Forall_app in P as [_ P]; inversion P; contradiction].
  all: try solve [intros F; contradiction].
  all: try solve [intros Hburn; specialize (E ltac:(lia)); intuition discriminate].
  all: try solve [intros Hburn; specialize (E ltac:(lia)); intuition eauto].
  all: try solve [intros; eassumption].
  all: try solve [intros; split; reflexivity].
  - intros Hburn. destruct (E Hburn) as [F _].
    specialize (P ltac:(congruence)); apply Forall_app in P as [_ P]; inversion P; contradiction.
  - intros _. apply P; discriminate.
  - intros _. apply P; discriminate.
Qed.

Theorem closure_invariant k pa pb ca cb s :
  Reachable (initial k pa pb ca cb) s ->
  closure_safe (lane_a s) /\ closure_safe (lane_b s).
Proof.
  intro H; induction H as [|s t a s' H R S].
  - split; unfold closure_safe, initial, initial_lane; cbn [lane_a lane_b closure]; split;
      try contradiction; unfold burns; cbn [cs]; rewrite tally_repeat_zero by reflexivity; lia.
  - destruct R as [RA RB]. destruct S as [s t a l L G N]; destruct t; cbn in *;
      split; try assumption; eapply local_closure_safety; eassumption.
Qed.

Lemma initial_remaining plans : flat_map remaining (map (PWait []) plans) = concat plans.
Proof. induction plans; simpl; congruence. Qed.
Lemma initial_held n : flat_map held (repeat CWait n) = [].
Proof. induction n; simpl; auto. Qed.
Lemma initial_inventory (plans : list (list Job)) n : inventory (initial_lane plans n) = concat plans.
Proof. unfold inventory, initial_lane; cbn [ps cs queue done]; rewrite initial_remaining, initial_held; apply app_nil_r. Qed.

(* 从初态的两组生产计划出发，沿可达路径逐步应用局部守恒。
   一步只改变一类，另一类的清单作为相同的前缀或后缀保留。 *)
Theorem task_conservation k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s ->
  Permutation (concat pa ++ concat pb) (global_inventory s).
Proof.
  intro H; induction H as [|s t a s' H R S].
  - unfold global_inventory; cbn [initial lane_a lane_b]; now rewrite !initial_inventory.
  - eapply Permutation_trans; [exact R |].
    destruct S as [s t a l L G N]; unfold global_inventory; destruct t; cbn [select replace_lane lane_a lane_b] in *.
    + apply Permutation_app_tail. eapply local_task_conservation; eassumption.
    + apply Permutation_app_head. eapply local_task_conservation; eassumption.
Qed.

(* t 是本步动作所属的类别，u 是要检查的类别。两者相同才需要证明
   新的历史满足条件，否则直接沿用归纳假设。 *)
Theorem histories k pa pb ca cb (s : @State Job) : Reachable (initial k pa pb ca cb) s ->
  (forall t, fifo (select t s) /\ consumption_history (select t s)).
Proof.
  intros H; induction H as [|s t a s' H R S].
  - intros []; split; try reflexivity; unfold consumption_history; cbn [select initial lane_a lane_b initial_lane gets cs done];
    now rewrite initial_held.
  - intros u; destruct S as [s t a l L G N]; destruct t, u; cbn [select replace_lane lane_a lane_b] in *;
      try (exact (R A)); try (exact (R B)); split;
      first [eapply local_fifo | eapply local_get_history]; try eassumption;
      first [apply (R A) | apply (R B)].
Qed.

Lemma finished_no_remaining (l : @Lane Job) : finished_lane l -> flat_map remaining (ps l) = [].
Proof. intros [_ [P _]]; induction P as [|p tail Hp _ IH]; auto; destruct p; try contradiction; exact IH. Qed.
Lemma finished_no_held (l : @Lane Job) : finished_lane l -> flat_map held (cs l) = [].
Proof. intros [_ [_ C]]; induction C as [|c tail Hc _ IH]; auto; destruct c; try contradiction; exact IH. Qed.
(* 每类至少有一名消费者很关键。终态时它已回收，必然领过退出许可，
   从而可用 closure_safe 推出队列为空。 *)
Lemma finished_empty (l : @Lane Job) : closure_safe l -> finished_lane l -> cs l <> [] -> queue l = [].
Proof.
  intros [_ E] [_ [_ C]] Has. destruct (cs l) as [|c tail] eqn:CSeq; [contradiction |].
  inversion C as [|? ? HC ?]; destruct c; try contradiction.
  unfold burns in E; rewrite CSeq in E; cbn [tally c_burned] in E.
  assert (Hb : 0 <= tally c_burned tail).
  { apply tally_nonnegative. intros []; cbn [c_burned]; lia. }
  assert (Hone : 0 < 1 + tally c_burned tail) by lia.
  exact (proj2 (E Hone)).
Qed.

(* 在终态，待生产、仍排队、在手处理三部分都为空。把它们从守恒式
   消去，剩下的恰好是两类已完成任务。 *)
Theorem terminal_completed k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s -> cs (lane_a s) <> [] -> cs (lane_b s) <> [] ->
  terminal s -> Permutation (concat pa ++ concat pb) (done (lane_a s) ++ done (lane_b s)).
Proof.
  intros H NonA NonB [FA FB]. pose proof (task_conservation _ _ _ _ _ _ H) as P.
  pose proof (closure_invariant _ _ _ _ _ _ H) as [CA CB].
  unfold global_inventory, inventory in P.
  rewrite (finished_no_remaining _ FA), (finished_no_remaining _ FB),
    (finished_no_held _ FA), (finished_no_held _ FB),
    (finished_empty _ CA FA NonA), (finished_empty _ CB FB NonB) in P. exact P.
Qed.

Lemma inventory_puts (l : @Lane Job) : fifo l -> consumption_history l ->
  Permutation (inventory l) (flat_map remaining (ps l) ++ puts l).
Proof.
  intros F H. unfold fifo in F; unfold consumption_history in H; unfold inventory.
  rewrite F. apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head; symmetry; exact H |].
  apply Permutation_app_comm.
Qed.

Lemma lane_inventory_projection k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s ->
  Permutation (concat pa) (inventory (lane_a s)) /\ Permutation (concat pb) (inventory (lane_b s)).
Proof.
  intros H; induction H as [|s t a s' H [PA PB] S].
  - cbn [initial lane_a lane_b]. now rewrite !initial_inventory.
  - destruct S as [s t a l L G N]; destruct t; cbn [select replace_lane lane_a lane_b] in *;
      split; try assumption; (eapply Permutation_trans; [eassumption | eapply local_task_conservation; eassumption]).
Qed.

(* 分别对两类做守恒证明，排除总数正确却把 A 任务交给 B 消费者的情形。 *)
Theorem lane_type_isolation k pa pb ca cb (s : @State Job) (kind_of : Job -> Kind) :
  Forall (fun j => kind_of j = A) (concat pa) -> Forall (fun j => kind_of j = B) (concat pb) ->
  Reachable (initial k pa pb ca cb) s ->
  forall t, let l := select t s in
    Forall (fun j => kind_of j = t) (inventory l) /\
    Forall (fun j => kind_of j = t) (puts l) /\ Forall (fun j => kind_of j = t) (gets l).
Proof.
  intros AType BType R t. destruct (lane_inventory_projection _ _ _ _ _ _ R) as [PA PB].
  destruct (histories _ _ _ _ _ _ R t) as [F G].
  assert (Typed : Forall (fun j => kind_of j = t) (inventory (select t s))).
  { destruct t; cbn [select]; eapply Permutation_Forall; eassumption. }
  cbn zeta. split; [exact Typed |].
  apply (Permutation_Forall (inventory_puts _ F G)) in Typed.
  apply Forall_app in Typed as [_ AllPuts]; split; [exact AllPuts |].
  unfold fifo in F; rewrite F in AllPuts. now apply Forall_app in AllPuts as [AllGets _].
Qed.

(* 先把初始 ID 唯一性传给当前清单，再分别推出 PUT、GET、DONE 各自
   没有重复 ID。同一 ID 依次出现在三种不同历史里是正常的。 *)
Theorem histories_have_no_duplicate_ids {Id : Type} (id : Job -> Id) k pa pb ca cb (s : @State Job) :
  NoDup (map id (concat pa ++ concat pb)) -> Reachable (initial k pa pb ca cb) s ->
  forall t, let l := select t s in
    NoDup (map id (puts l)) /\ NoDup (map id (gets l)) /\ NoDup (map id (done l)).
Proof.
  intros Distinct R t.
  pose proof (task_conservation _ _ _ _ _ _ R) as P.
  apply (Permutation_map id) in P. apply (Permutation_NoDup P) in Distinct.
  unfold global_inventory in Distinct; rewrite map_app in Distinct.
  assert (L : NoDup (map id (inventory (select t s)))).
  { destruct t; cbn [select].
    - eapply NoDup_app_remove_r; exact Distinct.
    - eapply NoDup_app_remove_l; exact Distinct. }
  destruct (histories _ _ _ _ _ _ R t) as [F G].
  pose proof (Permutation_NoDup (Permutation_map id (inventory_puts _ F G)) L) as Put.
  rewrite map_app in Put. apply NoDup_app_remove_l in Put.
  assert (Get : NoDup (map id (gets (select t s)))).
  { unfold fifo in F. rewrite F, map_app in Put. eapply NoDup_app_remove_r; eassumption. }
  cbn zeta; split; [exact Put | split; [exact Get |]].
  unfold inventory in L. repeat rewrite map_app in L.
  repeat apply NoDup_app_remove_l in L. exact L.
Qed.

(* 每名生产者都遵循自己的输入顺序。多个生产者之间如何交错仍由调度决定。 *)
Theorem producer_submits_in_order k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s ->
  map plan (ps (lane_a s)) = pa /\ map plan (ps (lane_b s)) = pb.
Proof.
  intro R; induction R as [|s t a s' H [AOrder BOrder] S].
  - assert (InitPlans : forall xs, map plan (map (PWait []) xs) = xs).
    { induction xs as [|p tail IH]; [reflexivity |].
      change (p :: map plan (map (PWait []) tail) = p :: tail). now rewrite IH. }
    cbn [initial initial_lane lane_a lane_b ps]; split; apply InitPlans.
  - destruct S as [s t a l L G N]; pose proof (local_producer_order _ _ _ L).
    destruct t; cbn [select replace_lane lane_a lane_b] in *; split; congruence.
Qed.

End Safety.
