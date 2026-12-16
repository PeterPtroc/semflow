From Coq Require Import List ZArith Lia Arith.Wf_nat.
From SemFlow Require Import Protocol Safety.
Import ListNotations.

Section Liveness.
Context {Job : Type}.

(* rank 用剩余的协议动作数衡量进度。每份任务要经历生产端的申请、提交、
   发布，以及消费端的申请、取出、释放、完成，共 7 步。生产者还要退出、
   被回收，共 2 步。因此 PWait 的权重是 7 × 待生产数 + 2。

   申请时从 todo 拿出一份任务，常数项从 7 + 2 降到 8。提交时 8 降到 3，
   新入队的任务同时给队列增加 4，合计仍只减 1。发布时 3 再降到 2。 *)
Definition p_rank (p : @Producer Job) : nat :=
  match p with
  | PWait _ todo => 7 * length todo + 2
  | PReserved _ _ todo => 7 * length todo + 8
  | PStored _ todo => 7 * length todo + 3
  | PExited _ => 1 | PReaped _ => 0
  end.
(* 消费者最后还需申请、确认退出、解锁退出、被回收，故 CWait 为 4。
   正常取任务时 CReserved 从 3 变成 CTaken 的 6，队列减少 4，净减 1。
   随后的释放和完成使权重从 6 降到 5 再回到 4。 *)
Definition c_rank (c : @Consumer Job) : nat :=
  match c with
  | CWait => 4 | CReserved => 3 | CTaken _ => 6 | CWork _ => 5
  | CExitPermit => 2 | CExited => 1 | CReaped => 0
  end.
(* 父进程关闭每一类还需要拿锁、标记、发放退出许可三个动作。 *)
Definition f_rank f := match f with Open => 3 | CloseLocked => 2 | CloseMarked => 1 | Published => 0 end.
Local Open Scope Z_scope.

Definition lane_rank (l : @Lane Job) :=
  tally (fun p => Z.of_nat (p_rank p)) (ps l) +
  tally (fun c => Z.of_nat (c_rank c)) (cs l) +
  (4 * Z.of_nat (length (queue l)) + Z.of_nat (f_rank (closure l)))%Z.
Definition rank (s : @State Job) := (lane_rank (lane_a s) + lane_rank (lane_b s))%Z.

(* 逐条检查 LocalStep，展开被修改的进程和队列的权重。
   虽然单个进程的权重有时上升，整类合计在每一个分支中都恰好减一。 *)
Theorem local_rank_step (x y : @Lane Job) a : LocalStep x a y -> (lane_rank y + 1 = lane_rank x)%Z.
Proof.
  intro H; destruct H; unfold lane_rank; cbn [ps cs queue closure];
    repeat rewrite tally_app; repeat rewrite length_app;
    cbn [tally p_rank c_rank f_rank length];
    repeat (rewrite Nat2Z.inj_succ || rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul); lia.
Qed.

Theorem step_decreases_rank (s s' : @State Job) t a : Step s t a s' -> (rank s' + 1 = rank s)%Z.
Proof.
  intro S; destruct S as [s t a l H _ _]; pose proof (local_rank_step _ _ _ H).
  unfold rank; destruct t; cbn [replace_lane lane_a lane_b select] in *; lia.
Qed.

Lemma nonnegative_lane_rank l : (0 <= lane_rank l)%Z.
Proof.
  unfold lane_rank.
  assert (0 <= tally (fun p => Z.of_nat (p_rank p)) (ps l)) by (apply tally_nonnegative; lia).
  assert (0 <= tally (fun c => Z.of_nat (c_rank c)) (cs l)) by (apply tally_nonnegative; lia).
  lia.
Qed.
Lemma nonnegative_rank s : (0 <= rank s)%Z.
Proof. unfold rank; pose proof (nonnegative_lane_rank (lane_a s)); pose proof (nonnegative_lane_rank (lane_b s)); lia. Qed.

(* 为了按剩余工作量做良基归纳，把权重更小的后继状态 s' 放在关系左侧。
   由非负和严格递减可知，不可能有无限多个实际推进动作。 *)
Definition successor (s' s : @State Job) := exists t a, Step s t a s'.

Theorem progress_well_founded : well_founded successor.
Proof.
  apply (well_founded_lt_compat _ (fun s => Z.to_nat (rank s))).
  intros s s' [t [a H]]. pose proof (step_decreases_rank _ _ _ _ H).
  pose proof (nonnegative_rank s). pose proof (nonnegative_rank s'). lia.
Qed.

Lemma rank_initial_lane (plans : list (list Job)) n :
  lane_rank (initial_lane plans n) = (7 * Z.of_nat (length (concat plans)) +
     2 * Z.of_nat (length plans) + 4 * Z.of_nat n + 3)%Z.
Proof.
  unfold lane_rank, initial_lane; cbn [ps cs queue length closure f_rank].
  assert (T : forall c, tally (fun c => Z.of_nat (c_rank c)) (repeat CWait c) = (4 * Z.of_nat c)%Z).
  { induction c; [reflexivity |]. cbn [repeat tally c_rank]. rewrite Nat2Z.inj_succ, IHc; lia. }
  rewrite T. induction plans as [|p tail IH]; [cbn; lia |].
  cbn [map concat length tally p_rank]. rewrite length_app, !Nat2Z.inj_add, Nat2Z.inj_succ, Nat2Z.inj_mul. lia.
Qed.

(* 若有 M 份任务、P 名生产者、C 名消费者，初值为 7M + 2P + 4C + 6。
   input.txt 中 M=3、P=2、C=2，故初值为 39。它计量协议动作，
   不包括调度停顿，也不能直接用来预测运行耗时或 CSV 行数。 *)
Theorem rank_initial k (pa pb : list (list Job)) ca cb :
  rank (initial k pa pb ca cb) = (7 * Z.of_nat (length (concat pa ++ concat pb)) +
     2 * Z.of_nat (length pa + length pb) + 4 * Z.of_nat (ca + cb) + 6)%Z.
Proof.
  unfold rank; cbn [initial lane_a lane_b]; rewrite !rank_initial_lane, length_app, !Nat2Z.inj_add; lia.
Qed.

Inductive Steps (start : @State Job) : nat -> State -> Prop :=
| ZeroStep : Steps start 0%nat start
| MoreSteps n s t a s' : Steps start n s -> Step s t a s' -> Steps start (S n) s'.

(* 连走 n 步后，余量加上已走步数等于起始余量。终点余量非负即得步数上界。 *)
Theorem step_bound s n s' : Steps s n s' -> (Z.of_nat n <= rank s)%Z.
Proof.
  intro H. assert (E : (rank s' + Z.of_nat n = rank s)%Z).
  { induction H; [simpl; lia |]. pose proof (step_decreases_rank _ _ _ _ H0). lia. }
  pose proof (nonnegative_rank s'); lia.
Qed.

End Liveness.
