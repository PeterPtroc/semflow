From Coq Require Import List ZArith Lia Arith.Wf_nat Sorting.Permutation.
From SemFlow Require Import Protocol Safety Progress Liveness.
Import ListNotations.
Local Open Scope Z_scope.

Section Fair.
Context {Job : Type}.

(* 回收只把进程状态改成 CReaped，列表长度始终等于配置人数。
   因此可以把初始人数约束用于任意可达状态。 *)
Lemma consumer_counts k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s ->
  length (cs (lane_a s)) = ca /\ length (cs (lane_b s)) = cb.
Proof.
  intro R; induction R as [|s t a s' R [LA LB] S].
  - cbn [initial initial_lane lane_a lane_b cs]. now rewrite !repeat_length.
  - destruct S as [s t a l H _ _]; pose proof (local_actor_counts _ _ _ H) as [_ C].
    destruct t; cbn [select replace_lane lane_a lane_b] in *; split; congruence.
Qed.

Lemma reachable_has_consumers k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s -> (0 < ca)%nat -> (0 < cb)%nat ->
  cs (lane_a s) <> [] /\ cs (lane_b s) <> [].
Proof.
  intros R A B. destruct (consumer_counts _ _ _ _ _ _ R) as [LA LB].
  split; intro E; rewrite E in *; cbn [length] in *; lia.
Qed.

(* 汇集资源不变量、关闭规则和消费者人数，满足 Progress.v 的无死锁定理
   所需的条件。到这里为止都没有使用调度公平性。 *)
Theorem reachable_progress k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s -> 2 <= k -> (0 < ca)%nat -> (0 < cb)%nat ->
  terminal s \/ enabled s.
Proof.
  intros R K A B. destruct (resource_invariant _ _ _ _ _ _ K R) as [Acc N].
  destruct (closure_invariant _ _ _ _ _ _ R) as [SA SB].
  destruct (reachable_has_consumers _ _ _ _ _ _ R A B) as [CA CB].
  exact (no_nonterminal_deadlock k s K Acc N SA SB CA CB).
Qed.

(* 只问是否存在可达终态时，可以在每个未结束的状态任选一步，按 rank
   递减归纳。若要保证实际调度也会到达终态，还需处理下文允许的停顿。 *)
Theorem terminal_reachable k pa pb ca cb :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat ->
  forall s : @State Job, Reachable (initial k pa pb ca cb) s ->
    exists final, Reachable (initial k pa pb ca cb) final /\ terminal final.
Proof.
  intros K CA CB.
  refine (well_founded_induction (@progress_well_founded Job)
    (fun s => Reachable (initial k pa pb ca cb) s ->
      exists final, Reachable (initial k pa pb ca cb) final /\ terminal final) _).
  intros s IH R. destruct (reachable_progress _ _ _ _ _ _ R K CA CB) as [F|[t [a [s' H]]]].
  - now exists s.
  - apply (IH s'); [now exists t, a | eapply AfterStep; eassumption].
Qed.

(* run n 表示第 n 个观察时刻的状态。相邻时刻可以保持原状，也可以
   执行一个协议动作，所以观察次数可能超过 Liveness.v 给出的步数上界。 *)
Definition Run := nat -> @State Job.
Definition execution start (run : Run) := run 0%nat = start /\
  forall n, run (S n) = run n \/ successor (run (S n)) (run n).

(* 本模型采用系统层面的弱进展条件。若时刻 n 有动作可做，则在某个
   m ≥ n 时必有一步实际发生。允许等待，也不指定下一步由哪个进程执行。 *)
Definition weak_progress (run : Run) := forall n, enabled (run n) ->
  exists m, (n <= m)%nat /\ successor (run (S m)) (run m).

Lemma execution_reachable start run : execution start run -> forall n, Reachable start (run n).
Proof.
  intros [Init Next] n; induction n as [|n IH].
  - rewrite Init; constructor.
  - destruct (Next n) as [->|[t [a S]]]; [exact IH | eapply AfterStep; eassumption].
Qed.

Lemma execution_rank_monotone start run : execution start run -> forall n m,
  (n <= m)%nat -> rank (run m) <= rank (run n).
Proof.
  intros [_ Next] n m LE; induction LE.
  - lia.
  - destruct (Next m) as [->|[t [a H]]]; [assumption |].
    pose proof (step_decreases_rank _ _ _ _ H); lia.
Qed.

(* 对当前剩余工作量 fuel 做强归纳。若已结束，直接取当前时刻。
   否则无死锁给出 enabled，弱进展再给出一次实际执行的动作。 *)
Theorem every_fair_run_terminates k pa pb ca cb run :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat -> execution (initial k pa pb ca cb) run ->
  weak_progress run -> exists n, terminal (run n).
Proof.
  intros K CA CB Ex Fair.
  assert (Go : forall fuel n, Z.to_nat (rank (run n)) = fuel -> exists m, terminal (run m)).
  { induction fuel using lt_wf_ind; intros n Fuel.
    pose proof (execution_reachable _ _ Ex n) as R.
    destruct (reachable_progress _ _ _ _ _ _ R K CA CB) as [F|E].
    - now exists n.
    - destruct (Fair n E) as [m [LE [t [a Step]]]].
      (* 从 n 到 m，rank 不会增加。从 m 到 S m，又恰好减一。
         因此可以在 S m 处使用针对更小 fuel 的归纳假设。 *)
      pose proof (execution_rank_monotone _ _ Ex _ _ LE) as Monotone.
      pose proof (step_decreases_rank _ _ _ _ Step) as Less.
      pose proof (nonnegative_rank (run (S m))) as Pos.
      eapply (H (Z.to_nat (rank (run (S m))))); [| reflexivity]. lia. }
  exact (Go _ 0%nat eq_refl).
Qed.

(* 先找出到达终态的时刻 n，再用 Safety.v 的 terminal_completed
   验证该时刻的完成记录恰好覆盖原生产计划。 *)
Theorem abstract_normal_completion k pa pb ca cb run :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat -> execution (initial k pa pb ca cb) run ->
  weak_progress run -> exists n, terminal (run n) /\
    Permutation (concat pa ++ concat pb) (done (lane_a (run n)) ++ done (lane_b (run n))).
Proof.
  intros K A B Ex Fair. destruct (every_fair_run_terminates _ _ _ _ _ _ K A B Ex Fair) as [n F].
  pose proof (execution_reachable _ _ Ex n) as R.
  destruct (reachable_has_consumers _ _ _ _ _ _ R A B) as [CA CB].
  exists n. split; [exact F | exact (terminal_completed _ _ _ _ _ _ R CA CB F)].
Qed.

End Fair.
