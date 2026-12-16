(* 在独立文件中写出预期命题。Check 要求 Acceptance.v 的证明按下面的
   参数应用后具有指定类型。若给定理额外加上方便证明的前提，这里就会报错。
   五项演示共有六次检查，因为无死锁与最终完成的调度前提不同。 *)
From Coq Require Import List ZArith Strings.Ascii Sorting.Permutation.
From SemFlow Require Import Protocol Input Safety Progress Fair.
From SemFlow Require Acceptance.
Local Open Scope Z_scope.

Section Checks.
Context (bytes : list ascii) (cfg : Configuration) (rs : list InputRecord).
Context (valid : valid_input bytes cfg rs) (s : @State Task).
Context (reached : Reachable (input_initial cfg rs) s).
Let na := Z.of_nat (length (queue (lane_a s))).
Let nb := Z.of_nat (length (queue (lane_b s))).

Check (Acceptance.total_capacity bytes cfg rs valid s reached :
       na + nb <= capacity cfg).
Check (Acceptance.class_quota bytes cfg rs valid s reached :
       na <= capacity cfg - 1 /\ nb <= capacity cfg - 1).
(* FIFO 仅依赖初态和可达性。Coq 在关闭 Section 时会省略未用到的
   bytes 和 valid，因此这里直接传 cfg、rs、s 和 reached。 *)
Check (Acceptance.fifo_by_kind cfg rs s reached :
       forall t, let q := select t s in puts q = gets q ++ queue q).
Check (Acceptance.task_inventory bytes cfg rs valid s reached :
       Permutation (tasks rs) (global_inventory s) /\
       NoDup (map task_id (global_inventory s))).
(* 先检查单个状态是否已结束或能推进，再对整条运行加上弱公平前提。 *)
Check (Acceptance.no_deadlock bytes cfg rs valid s reached :
       terminal s \/ enabled s).
Check (Acceptance.fair_completion bytes cfg rs valid :
       forall run, execution (input_initial cfg rs) run -> weak_progress run ->
       exists n, terminal (run n) /\
         Permutation (tasks rs) (done (lane_a (run n)) ++ done (lane_b (run n)))).
End Checks.
