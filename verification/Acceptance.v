(* SemFlow 双类共享缓冲区的安全性与终止性。 *)
From Coq Require Import List ZArith Lia Strings.Ascii Sorting.Permutation.
From SemFlow Require Import Protocol Input Safety Progress Fair Workload.
Local Open Scope Z_scope.

Section ProtocolProof.
Context (bytes : list ascii) (cfg : Configuration) (rs : list InputRecord).
Hypothesis valid : valid_input bytes cfg rs.

(* s 是从这份输入出发，进程按任意合法顺序交替执行后到达的状态。 *)
Variable s : @State Task.
Hypothesis reached : Reachable (input_initial cfg rs) s.
Let na := Z.of_nat (length (queue (lane_a s))).
Let nb := Z.of_nat (length (queue (lane_b s))).
Let K := capacity cfg.

(* 总空位和分类额度都不能为负。已申请但尚未放入的槽位也计入占用。 *)
Lemma slot_bounds : 0 <= na <= K - 1 /\ 0 <= nb <= K - 1 /\ na + nb <= K.
Proof.
  destruct (valid_input_bounds _ _ _ valid) as [[minimum _] _].
  destruct (resource_invariant _ _ _ _ _ _ minimum reached) as [balance nonneg].
  exact (capacity_safety _ _ balance nonneg).
Qed.

(* 1. 总容量。两类合计最多占 K 格。 *)
Theorem total_capacity : na + nb <= K.
Proof. destruct slot_bounds as [_ [_ total]]. exact total. Qed.

(* 2. 分类额度。任一类都不能独占全部 K 格。 *)
Theorem class_quota : na <= K - 1 /\ nb <= K - 1.
Proof. destruct slot_bounds as [[_ a] [[_ b] _]]. exact (conj a b). Qed.

(* 3. 分类 FIFO。每类的放入历史 = 已取出的前缀 ++ 仍在排队的后缀。 *)
Theorem fifo_by_kind (t : Kind) :
  let q := select t s in puts q = gets q ++ queue q.
Proof. exact (proj1 (histories _ _ _ _ _ _ reached t)). Qed.

(* 4. 任务守恒。先证明分配给生产者时不丢不重，再证明每一步都守恒。 *)
Theorem task_inventory :
  Permutation (tasks rs) (global_inventory s) /\
  NoDup (map task_id (global_inventory s)).
Proof.
  pose proof (producer_plans_cover_input _ _ _ valid) as assigned.
  pose proof (task_conservation _ _ _ _ _ _ reached) as preserved.
  pose proof (Permutation_trans assigned preserved) as same_tasks.
  split.
  - exact same_tasks.
  - apply (Permutation_NoDup (Permutation_map task_id same_tasks)).
    pose proof (valid_input_bounds _ _ _ valid). tauto.
Qed.

(* 5a. 无死锁。尚未结束时，总有一步可以执行。 *)
Theorem no_deadlock : terminal s \/ enabled s.
Proof.
  destruct (valid_input_bounds _ _ _ valid) as [size [_ [_ [ca [cb _]]]]].
  eapply reachable_progress; [exact reached | lia | lia | lia].
Qed.

(* 5b. 最终结束。若能推进就不会永远停住，则全部进程被回收，任务全部完成。 *)
Theorem fair_completion run :
  execution (input_initial cfg rs) run -> weak_progress run ->
  exists n, terminal (run n) /\
    Permutation (tasks rs) (done (lane_a (run n)) ++ done (lane_b (run n))).
Proof. exact (valid_input_abstract_completes _ _ _ run valid). Qed.
End ProtocolProof.
