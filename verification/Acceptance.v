(* make prove 的演示入口。第 1～4 项考察任意可达状态，第 5 项分成
   “现在能否继续”和“沿着一次运行能否最终完成”两个问题。

   以下用 input.txt 的 A7、A5、B3 举例，字母表示类别，数字表示任务 ID。
   证明对任意合法输入和协议允许的进程交错成立。模型中的一步由 Protocol.v
   定义，系统调用失败等异常路径不在这五项结论的范围内。 *)
From Coq Require Import List ZArith Lia Strings.Ascii Sorting.Permutation.
From SemFlow Require Import Protocol Input Safety Progress Fair Workload.
Local Open Scope Z_scope.

Section ProtocolProof.
(* bytes 是原始输入，cfg 是 CONFIG，rs 是后续记录。valid 要求三者符合
   Input.v 的解析规则，包括容量和人数范围、任务数上限、ID 唯一等条件。 *)
Context (bytes : list ascii) (cfg : Configuration) (rs : list InputRecord).
Hypothesis valid : valid_input bytes cfg rs.

(* reached 表示从初态走零步或多步可以到达 s。进程刚申请许可、尚未
   修改队列时也算一个状态。na、nb 只统计已在队列中的任务。 *)
Variable s : @State Task.
Hypothesis reached : Reachable (input_initial cfg rs) s.
Let na := Z.of_nat (length (queue (lane_a s))).
Let nb := Z.of_nat (length (queue (lane_b s))).
Let K := capacity cfg.

(* 第 1、2 项共用同一个引理。used_slots 还包括已申请但未放入的槽位，
   以及已取出但未归还的槽位，所以实际队长不会大于已占用的槽位数。 *)
Lemma slot_bounds : 0 <= na <= K - 1 /\ 0 <= nb <= K - 1 /\ na + nb <= K.
Proof.
  (* destruct 拆开合取，只保留本步需要的 K ≥ 2，模式里的 _ 忽略其余结论。 *)
  destruct (valid_input_bounds _ _ _ valid) as [[minimum _] _].
  (* balance 给出信号量与占用量的等式，nonneg 保证所有剩余许可非负。
     Protocol.v 对可达性做归纳，证明这些条件在每一步后都保持。 *)
  destruct (resource_invariant _ _ _ _ _ _ minimum reached) as [balance nonneg].
  (* 由 EMPTY ≥ 0 得总容量上界，由两项 QUOTA ≥ 0 得分类上界。 *)
  exact (capacity_safety _ _ balance nonneg).
Qed.

(* 1. 总容量。取 slot_bounds 的最后一项。K = 3 时 [A7, A5, B3] 刚好占满。 *)
Theorem total_capacity : na + nb <= K.
Proof.
  destruct slot_bounds as [_ [_ total]].
  exact total.
Qed.

(* 2. 分类额度。取出 B3 后虽然空出一格，A 已有 K−1 份，仍须等待。
   分别取两段不等式的上界 a、b，用 conj 合成一个同时成立的结论。 *)
Theorem class_quota : na <= K - 1 /\ nb <= K - 1.
Proof.
  destruct slot_bounds as [[_ a] [[_ b] _]].
  exact (conj a b).
Qed.

(* 3. 分类 FIFO。select t 只看一类，++ 表示列表拼接。再取走 A7 后，
   A 类满足 [7, 5] = [7] ++ [5]。这约束 GET 的次序，允许 DONE 先后不同。 *)
Theorem fifo_by_kind (t : Kind) :
  let q := select t s in puts q = gets q ++ queue q.
Proof.
  (* Safety.v 的 histories 同时证明 FIFO 和已取任务的去向，proj1 取前者。 *)
  exact (proj1 (histories _ _ _ _ _ _ reached t)).
Qed.

(* 4. 任务守恒。global_inventory 汇总待生产、排队中、消费者持有和已完成
   四处的任务。刚取出还没 DONE 的 B3 归消费者持有，不能漏算或重复统计。 *)
Theorem task_inventory :
  Permutation (tasks rs) (global_inventory s) /\
  NoDup (map task_id (global_inventory s)).
Proof.
  (* assigned 说明按生产者分组只改变排列，preserved 说明从初态走到 s
     也只改变排列。由传递性得到输入与当前清单逐项对应，重数相同。 *)
  pose proof (producer_plans_cover_input _ _ _ valid) as assigned.
  pose proof (task_conservation _ _ _ _ _ _ reached) as preserved.
  pose proof (Permutation_trans assigned preserved) as same_tasks.
  split.
  - exact same_tasks.
  - (* 把排列关系映射到 ID 列表，再把输入的 NoDup 传到当前清单。
       单看总数无法排除把 [7, 3, 5] 错换成 [7, 7, 5] 的情况。 *)
    apply (Permutation_NoDup (Permutation_map task_id same_tasks)).
    pose proof (valid_input_bounds _ _ _ valid). tauto.
Qed.

(* 5a. 无死锁。terminal 表示两类都关闭且所有子进程已回收，enabled 表示
   至少存在一个合法的下一步。这一结论不要求调度器已经选中某个进程。 *)
Theorem no_deadlock : terminal s \/ enabled s.
Proof.
  (* reachable_progress 需要 K ≥ 2 且每类至少一名消费者。
     从合法输入取出相应范围后，lia 自动完成剩余的整数不等式推导。 *)
  destruct (valid_input_bounds _ _ _ valid) as [size [_ [_ [ca [cb _]]]]].
  eapply reachable_progress; [exact reached | lia | lia | lia].
Qed.

(* 5b. 最终结束。execution 允许相邻时刻状态相同。weak_progress 排除
   “明明有一步可走，却永远停在原地”的运行。每次实际推进都使剩余工作量
   减一（Liveness.v），故在某个有限时刻 n 必到达终态（Fair.v）。 *)
Theorem fair_completion run :
  execution (input_initial cfg rs) run -> weak_progress run ->
  exists n, terminal (run n) /\
    Permutation (tasks rs) (done (lane_a (run n)) ++ done (lane_b (run n))).
Proof.
  (* Workload.v 把终态的完成清单追溯到原始输入。Permutation 保留每份
     任务及其出现次数，不要求消费者按照输入顺序完成。 *)
  exact (valid_input_abstract_completes _ _ _ run valid).
Qed.
End ProtocolProof.
