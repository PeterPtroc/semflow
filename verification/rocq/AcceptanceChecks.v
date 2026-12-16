(* Check the protocol claims independently of the proofs in Acceptance.v.
   In particular, no extra hypothesis may be added to make a claim easier. *)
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
Check (Acceptance.fifo_by_kind cfg rs s reached :
       forall t, let q := select t s in puts q = gets q ++ queue q).
Check (Acceptance.task_inventory bytes cfg rs valid s reached :
       Permutation (tasks rs) (global_inventory s) /\
       NoDup (map task_id (global_inventory s))).
Check (Acceptance.no_deadlock bytes cfg rs valid s reached :
       terminal s \/ enabled s).
Check (Acceptance.fair_completion bytes cfg rs valid :
       forall run, execution (input_initial cfg rs) run -> weak_progress run ->
       exists n, terminal (run n) /\
         Permutation (tasks rs) (done (lane_a (run n)) ++ done (lane_b (run n)))).
End Checks.
