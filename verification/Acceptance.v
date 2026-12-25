From Coq Require Import List ZArith Strings.Ascii Sorting.Permutation.
From SemFlow Require Import Protocol Input Safety Progress Fair Workload.
Local Open Scope Z_scope.
Local Arguments histories {Job k pa pb ca cb s}.
Local Arguments valid_input_abstract_completes {bytes conf rs}.

Section ProtocolProof.
Context (bytes : list ascii) (cfg : Configuration) (rs : list InputRecord).
Hypothesis valid : valid_input bytes cfg rs.

Section Snapshot.
Variable s : @State Task.
Hypothesis reached : Reachable (input_initial cfg rs) s.

Let K := capacity cfg.
Let na := queue_size (lane_a s).
Let nb := queue_size (lane_b s).
Let limits := input_queue_limits valid reached.

(* 1. 总容量。两类合起来最多占 K 格。 *)
Theorem total_capacity : na + nb <= K.
Proof. exact (proj1 limits). Qed.

(* 2. 分类额度。任一类都不能独占缓冲区。 *)
Theorem class_quota : na <= K - 1 /\ nb <= K - 1.
Proof. exact (proj2 limits). Qed.

(* 3. 同类先进先出。放入顺序 = 已取出顺序 ++ 仍在排队的任务。 *)
Theorem fifo_by_kind (t : Kind) : fifo (select t s).
Proof. exact (proj1 (histories reached t)). Qed.

(* 4. 任务守恒。待生产、排队中、处理中、已完成四处合计，每个 ID 恰好一次。 *)
Theorem task_inventory :
  Permutation (tasks rs) (global_inventory s) /\
  NoDup (map task_id (global_inventory s)).
Proof. exact (input_inventory valid reached). Qed.

(* 5a. 现在能否继续？只要还没结束，就有一步可走。 *)
Theorem no_deadlock : terminal s \/ enabled s.
Proof. exact (input_progress valid reached). Qed.
End Snapshot.

(* 5b. 最终能否完成？若有路可走就不会永远停住，则所有任务最终完成。 *)
Theorem fair_completion run :
  execution (input_initial cfg rs) run -> weak_progress run ->
  exists n, terminal (run n) /\ Permutation (tasks rs) (completed_tasks (run n)).
Proof. exact (valid_input_abstract_completes run valid). Qed.
End ProtocolProof.
