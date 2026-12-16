From Coq Require Import List ZArith.
From compcert Require Import Integers.
From SemFlow Require Import SysV WaitStatus.

Record Attempt := attempt {
  set_id : int;
  operations : list SemOp;
  result_code : Z;
  error_value : int
}.

Definition WaitResult := option (positive * Termination).
Record WaitAttempt := wait_attempt {
  target : int;
  result : WaitResult;
  errno_after : int
}.

(* The two interfaces use a single carrier type at VST's external-state
   slot. Keep both streams between calls and project one during a local
   contract proof. Entries in each stream are newest first. *)
Record KernelHistory := kernel_history {
  wait_calls : list WaitAttempt;
  semop_calls : list Attempt
}.

Definition wait_only h := kernel_history h nil.
Definition semop_only h := kernel_history nil h.
