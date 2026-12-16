From Coq Require Import List ZArith Lia Sorting.Permutation.
Import ListNotations.
Local Open Scope Z_scope.

(* 先描述一类任务内部允许的动作 LocalStep，再由 Step 检查两类共享的信号量。
   Job 可以是任意任务类型，演示时由 Input.v 的 Task 具体化。 *)
Inductive Kind := A | B.

Section Protocol.
Context {Job : Type}.

(* 进程在列表中的下标固定，退出后仍保留位置，便于区分退出和父进程回收。
   put_rev 按最近一次放入在前保存本进程的历史，todo 保持原计划的顺序。
   PReserved 已占用槽位但还没放入，PStored 已放入但还没发布 READY。 *)
Inductive Producer :=
| PWait (put_rev todo : list Job)
| PReserved (put_rev : list Job) (job : Job) (todo : list Job)
| PStored (put_rev todo : list Job)
| PExited (put_rev : list Job)
| PReaped (put_rev : list Job).
(* CReserved 表示已领 READY 并持锁。若有任务则经过 CTaken（取出未解锁）
   和 CWork（锁外处理）。若本类已关闭且队列为空，则转入 CExitPermit。 *)
Inductive Consumer :=
| CWait | CReserved | CTaken (job : Job) | CWork (job : Job)
| CExitPermit | CExited | CReaped.
Inductive Closure := Open | CloseLocked | CloseMarked | Published.

(* 一条 Lane 只保留共享数组中某一类的任务，相当于过滤 src/buffer.c 的有效区。
   ps、cs 分别是生产者和消费者。puts、gets 按发生顺序追加，done 把最新
   完成的任务放在表头。历史用于证明，C 程序无需额外维护这些列表。 *)
Record Lane := lane {
  ps : list Producer;
  cs : list Consumer;
  closure : Closure;
  queue : list Job;
  puts : list Job;
  gets : list Job;
  done : list Job
}.

Inductive Action :=
| PutAcquire (actor : nat) | PutCommit (actor : nat) (job : Job) | PutPublish (actor : nat)
| ProducerExit (actor : nat) | ProducerReap (actor : nat)
| GetAcquire (actor : nat) | GetCommit (actor : nat) (job : Job) | GetRelease (actor : nat)
| Done (actor : nat) (job : Job)
| ExitCommit (actor : nat) | ConsumerExit (actor : nat) | ConsumerReap (actor : nat)
| CloseAcquire | CloseCommit | ClosePublish (permits : nat).

Definition reaped_p p := match p with PReaped _ => True | _ => False end.
Definition reaped_c c := match c with CReaped => True | _ => False end.

(* 读一条规则时，从旧状态、动作读到新状态。l ++ x :: r 把当前进程 x
   从列表中分离出来，它的下标为 length l，前后的其他进程 l、r 保持不变。
   生产分三步申请、入队、发布，分别对应 ipc_begin_put、buffer_put、ipc_publish。 *)
Inductive LocalStep : Lane -> Action -> Lane -> Prop :=
| LPutAcquire l r ds j todo c f q p g d :
    LocalStep (lane (l ++ PWait ds (j :: todo) :: r) c f q p g d)
      (PutAcquire (length l)) (lane (l ++ PReserved ds j todo :: r) c f q p g d)
| LPutCommit l r ds j todo c f q p g d :
    LocalStep (lane (l ++ PReserved ds j todo :: r) c f q p g d)
      (PutCommit (length l) j) (lane (l ++ PStored (j :: ds) todo :: r) c f
                                   (q ++ [j]) (p ++ [j]) g d)
| LPutPublish l r ds todo c f q p g d :
    LocalStep (lane (l ++ PStored ds todo :: r) c f q p g d)
      (PutPublish (length l)) (lane (l ++ PWait ds todo :: r) c f q p g d)
| LProducerExit l r ds c f q p g d :
    LocalStep (lane (l ++ PWait ds [] :: r) c f q p g d)
      (ProducerExit (length l)) (lane (l ++ PExited ds :: r) c f q p g d)
| LProducerReap l r ds c f q p g d :
    LocalStep (lane (l ++ PExited ds :: r) c f q p g d)
      (ProducerReap (length l)) (lane (l ++ PReaped ds :: r) c f q p g d)
(* 消费者先取得许可，再从本类队首 j :: q 取出 j，解锁归还空间后才处理。
   GET 在提交时写入 g，DONE 在完成时写入 d，二者之间可穿插其他动作。 *)
| LGetAcquire l r s f q p g d :
    LocalStep (lane s (l ++ CWait :: r) f q p g d)
      (GetAcquire (length l)) (lane s (l ++ CReserved :: r) f q p g d)
| LGetCommit l r s f j q p g d :
    LocalStep (lane s (l ++ CReserved :: r) f (j :: q) p g d)
      (GetCommit (length l) j) (lane s (l ++ CTaken j :: r) f q p (g ++ [j]) d)
| LGetRelease l r s f j q p g d :
    LocalStep (lane s (l ++ CTaken j :: r) f q p g d)
      (GetRelease (length l)) (lane s (l ++ CWork j :: r) f q p g d)
| LDone l r s f j q p g d :
    LocalStep (lane s (l ++ CWork j :: r) f q p g d)
      (Done (length l) j) (lane s (l ++ CWait :: r) f q p g (j :: d))
(* 与正常取任务共用 LGetAcquire。只有 Published 和空队列同时成立，
   已领取的许可才用来退出。这一路不会执行 LGetRelease 归还槽位。 *)
| LExitCommit l r s p g d :
    LocalStep (lane s (l ++ CReserved :: r) Published [] p g d)
      (ExitCommit (length l)) (lane s (l ++ CExitPermit :: r) Published [] p g d)
| LConsumerExit l r s f q p g d :
    LocalStep (lane s (l ++ CExitPermit :: r) f q p g d)
      (ConsumerExit (length l)) (lane s (l ++ CExited :: r) f q p g d)
| LConsumerReap l r s f q p g d :
    LocalStep (lane s (l ++ CExited :: r) f q p g d)
      (ConsumerReap (length l)) (lane s (l ++ CReaped :: r) f q p g d)
(* 父进程确认本类生产者全部回收后，拿锁、标记关闭，再发布 length c
   份退出许可。此时队列 q 可以非空，消费者仍能取走剩余任务。 *)
| LCloseAcquire s c q p g d :
    Forall reaped_p s ->
    LocalStep (lane s c Open q p g d) CloseAcquire (lane s c CloseLocked q p g d)
| LCloseCommit s c q p g d :
    LocalStep (lane s c CloseLocked q p g d) CloseCommit (lane s c CloseMarked q p g d)
| LClosePublish s c q p g d :
    LocalStep (lane s c CloseMarked q p g d) (ClosePublish (length c))
              (lane s c Published q p g d).

(* tally 对列表中每一项的贡献求和。下文用 0、1 统计处于某阶段的进程数。
   tally_app 可以拆开前缀和后缀，只计算本步发生变化的那个进程。 *)
Fixpoint tally {T : Type} (f : T -> Z) (xs : list T) : Z :=
  match xs with [] => 0 | x :: tail => f x + tally f tail end.
Lemma tally_app {T} (f : T -> Z) (xs ys : list T) :
  tally f (xs ++ ys) = tally f xs + tally f ys.
Proof. induction xs; simpl; lia. Qed.
Lemma tally_nonnegative {T} (f : T -> Z) (xs : list T) :
  (forall x, 0 <= f x) -> 0 <= tally f xs.
Proof. intro H; induction xs; simpl; [lia | specialize (H a); lia]. Qed.
Lemma tally_ones {T} (f : T -> Z) (xs : list T) :
  (forall x, 0 <= f x <= 1) -> 0 <= tally f xs <= Z.of_nat (length xs).
Proof. intro H; induction xs as [|x tail IH]; [cbn; lia |].
  change (0 <= f x + tally f tail <= Z.of_nat (S (length tail))).
  rewrite Nat2Z.inj_succ; specialize (H x); lia. Qed.

Definition p_reserved p := match p with PReserved _ _ _ => 1 | _ => 0 end.
Definition p_stored p := match p with PStored _ _ => 1 | _ => 0 end.
Definition c_reserved c := match c with CReserved => 1 | _ => 0 end.
Definition c_taken c := match c with CTaken _ => 1 | _ => 0 end.
Definition c_exiting c := match c with CExitPermit => 1 | _ => 0 end.
Definition c_burned c := match c with CExitPermit | CExited | CReaped => 1 | _ => 0 end.
Definition parent_lock f := match f with CloseLocked | CloseMarked => 1 | _ => 0 end.

(* 从进程阶段推算资源占用。拿锁到解锁之间的各个阶段都算持锁，
   包括父进程正在关闭这一类的两个中间阶段。 *)
Definition owners l := tally p_reserved (ps l) + tally p_stored (ps l) +
  tally c_reserved (cs l) + tally c_taken (cs l) + tally c_exiting (cs l) +
  parent_lock (closure l).
(* 槽位从 PutAcquire 起占用，到 GetRelease 才归还。仅数队列会漏掉
   入队前的 PReserved 和取出后的 CTaken，两段都须加回。 *)
Definition used_slots l := Z.of_nat (length (queue l)) +
  tally p_reserved (ps l) + tally c_taken (cs l).
(* 已入队但尚未发布的任务不提供 READY。关闭后加上全部退出许可，
   再扣除已用于退出的许可，以及消费者已领到但尚未决定用途的许可。 *)
Definition issued l := match closure l with Published => Z.of_nat (length (cs l)) | _ => 0 end.
Definition ready l := Z.of_nat (length (queue l)) - tally p_stored (ps l) +
  issued l - tally c_burned (cs l) - tally c_reserved (cs l).

(* 三元组依次是持锁数、占用槽位数、可用 READY 的变化量。
   例如 PutAcquire 的 (1, 1, 0) 使可用锁和空位各减一。PutCommit 只是
   把预留的格子变成队列中的任务，三个量都不变。 *)
Definition effect a : Z * Z * Z :=
  match a with
  | PutAcquire _ => (1, 1, 0)
  | PutPublish _ => (-1, 0, 1)
  | GetAcquire _ => (1, 0, -1)
  | GetRelease _ => (-1, -1, 0)
  | ConsumerExit _ => (-1, 0, 0)
  | CloseAcquire => (1, 0, 0)
  | ClosePublish n => (-1, 0, Z.of_nat n)
  | _ => (0, 0, 0)
  end.
Definition lock_delta a := fst (fst (effect a)).
Definition slot_delta a := snd (fst (effect a)).
Definition ready_delta a := snd (effect a).

(* 逐条展开 LocalStep，验证从进程状态推算的变化量恰好等于 effect 表。 *)
Lemma local_accounting x a y : LocalStep x a y ->
  owners y = owners x + lock_delta a /\
  used_slots y = used_slots x + slot_delta a /\
  ready y = ready x + ready_delta a.
Proof.
  intro H; destruct H; unfold owners, used_slots, ready, issued, lock_delta, slot_delta, ready_delta;
    cbn [ps cs closure queue effect fst snd]; repeat rewrite tally_app;
    repeat rewrite length_app; simpl length;
    repeat rewrite Nat2Z.inj_add; repeat rewrite Nat2Z.inj_succ;
    cbn [tally p_reserved p_stored c_reserved c_taken c_exiting c_burned parent_lock];
    try (destruct f; cbn [tally p_reserved p_stored c_reserved c_taken c_exiting c_burned parent_lock];
      repeat rewrite length_app; simpl length; repeat rewrite Nat2Z.inj_add;
      repeat rewrite Nat2Z.inj_succ); repeat split; lia.
Qed.

Record Semaphores := sems {
  mutex : Z; empty : Z; quota_a : Z; quota_b : Z; ready_a : Z; ready_b : Z
}.
Record State := state { lane_a : Lane; lane_b : Lane; permits : Semaphores }.
Definition select t s := match t with A => lane_a s | B => lane_b s end.
Definition replace_lane t s l m :=
  match t with A => state l (lane_b s) m | B => state (lane_a s) l m end.
(* 对应 src/ipc.c 中一次 semop。两类共用 MUTEX 和 EMPTY，只有当前类别
   的 QUOTA、READY 会变化。前两项记录占用增量，故要从可用量中减去。 *)
Definition apply_batch t a m :=
  let delta := slot_delta a in
  let (da, db) := match t with A => (delta, 0) | B => (0, delta) end in
  let (ra, rb) := match t with A => (ready_delta a, 0) | B => (0, ready_delta a) end in
  sems (mutex m - lock_delta a) (empty m - delta)
    (quota_a m - da) (quota_b m - db) (ready_a m + ra) (ready_b m + rb).
Definition nonnegative m :=
  0 <= mutex m /\ 0 <= empty m /\ 0 <= quota_a m /\ 0 <= quota_b m /\
  0 <= ready_a m /\ 0 <= ready_b m.
(* DONE 和 REAP 的记账抽象为一步。写日志前锁必须空闲，写后立即释放，
   因此 effect 中的持锁数净变化为零。 *)
Definition needs_log_lock a : Prop :=
  match a with Done _ _ | ProducerReap _ | ConsumerReap _ => True | _ => False end.

(* 局部动作合法、日志锁条件满足、整批更新后没有负数，才能构造全局一步。
   若某项许可不足，就没有这一步，也没有扣掉部分许可的中间状态。 *)
Inductive Step : State -> Kind -> Action -> State -> Prop :=
| Advance s t a l :
    LocalStep (select t s) a l ->
    (needs_log_lock a -> mutex (permits s) = 1) ->
    nonnegative (apply_batch t a (permits s)) ->
    Step s t a (replace_lane t s l (apply_batch t a (permits s))).

(* 关键不变量。把单独维护的六个信号量与两类进程及队列逐一核对。
   例如 EMPTY 加两类已占用的槽位数恒等于 K，哪怕某个进程暂停在锁内。 *)
Definition accounts k s :=
  permits s = sems (1 - owners (lane_a s) - owners (lane_b s))
    (k - used_slots (lane_a s) - used_slots (lane_b s))
    (k - 1 - used_slots (lane_a s)) (k - 1 - used_slots (lane_b s))
    (ready (lane_a s)) (ready (lane_b s)).

Theorem resource_step k s t a s' :
  accounts k s -> Step s t a s' -> accounts k s' /\ nonnegative (permits s').
Proof.
  intros H Hstep; destruct Hstep as [s t a l L G N].
  unfold accounts in *; pose proof (local_accounting _ _ _ L) as [M [E R]].
  destruct t; cbn [select replace_lane permits lane_a lane_b] in *; split; [|exact N| |exact N];
    unfold apply_batch; rewrite H; cbn [mutex empty quota_a quota_b ready_a ready_b]; f_equal; lia.
Qed.

Lemma owners_nonnegative l : 0 <= owners l.
Proof.
  unfold owners.
  pose proof (tally_nonnegative p_reserved (ps l) ltac:(destruct x; cbn [p_reserved]; lia)).
  pose proof (tally_nonnegative p_stored (ps l) ltac:(destruct x; cbn [p_stored]; lia)).
  pose proof (tally_nonnegative c_reserved (cs l) ltac:(destruct x; cbn [c_reserved]; lia)).
  pose proof (tally_nonnegative c_taken (cs l) ltac:(destruct x; cbn [c_taken]; lia)).
  pose proof (tally_nonnegative c_exiting (cs l) ltac:(destruct x; cbn [c_exiting]; lia)).
  destruct (closure l); cbn [parent_lock]; lia.
Qed.

Lemma used_slots_queue l : Z.of_nat (length (queue l)) <= used_slots l.
Proof.
  unfold used_slots.
  assert (0 <= tally p_reserved (ps l)) by (apply tally_nonnegative; destruct x; cbn [p_reserved c_taken]; lia).
  assert (0 <= tally c_taken (cs l)) by (apply tally_nonnegative; destruct x; cbn [p_reserved c_taken]; lia).
  lia.
Qed.

(* 将资源等式代入非负约束，先得到已占用槽位的上界，再利用
   used_slots_queue 把上界传给实际队长。 *)
Theorem capacity_safety k s : accounts k s -> nonnegative (permits s) ->
  0 <= Z.of_nat (length (queue (lane_a s))) <= k - 1 /\
  0 <= Z.of_nat (length (queue (lane_b s))) <= k - 1 /\
  Z.of_nat (length (queue (lane_a s))) + Z.of_nat (length (queue (lane_b s))) <= k.
Proof.
  intros H N. unfold accounts in H; rewrite H in N; unfold nonnegative in N; cbn [mutex empty quota_a quota_b ready_a ready_b] in N.
  pose proof (used_slots_queue (lane_a s)); pose proof (used_slots_queue (lane_b s)).
  repeat split; lia.
Qed.

Theorem mutual_exclusion k s : accounts k s -> nonnegative (permits s) ->
  0 <= mutex (permits s) <= 1 /\ mutex (permits s) + owners (lane_a s) + owners (lane_b s) = 1.
Proof.
  intros H N. unfold accounts in H; rewrite H in *; unfold nonnegative in N; cbn [mutex empty quota_a quota_b ready_a ready_b] in *.
  pose proof (owners_nonnegative (lane_a s)); pose proof (owners_nonnegative (lane_b s)).
  split; [split |]; lia.
Qed.

(* 每份计划对应一名等待生产的进程。队列和历史全空，信号量初值与
   ipc_create 写入的六个数按相同顺序排列。 *)
Definition initial_lane (plans : list (list Job)) n :=
  lane (map (PWait []) plans) (repeat CWait n) Open [] [] [] [].
Definition initial k plans_a plans_b cons_a cons_b :=
  state (initial_lane plans_a cons_a) (initial_lane plans_b cons_b) (sems 1 k (k-1) (k-1) 0 0).

Lemma tally_zero {T} (f : T -> Z) xs : (forall x, In x xs -> f x = 0) -> tally f xs = 0.
Proof.
  intros H; induction xs; simpl; [reflexivity |].
  rewrite H by (left; reflexivity); rewrite IHxs by (intros; apply H; now right); reflexivity.
Qed.

Lemma tally_map_zero {T U} (f : U -> Z) (g : T -> U) xs :
  (forall x, f (g x) = 0) -> tally f (map g xs) = 0.
Proof. intros H; apply tally_zero; intros x [y [<- _]]%in_map_iff; apply H. Qed.
Lemma tally_repeat_zero {T} (f : T -> Z) x n : f x = 0 -> tally f (repeat x n) = 0.
Proof. intro H; apply tally_zero; intros y Hy; rewrite (repeat_spec _ _ _ Hy); apply H. Qed.

Theorem initial_accounts k pa pb ca cb : 2 <= k ->
  accounts k (initial k pa pb ca cb) /\ nonnegative (permits (initial k pa pb ca cb)).
Proof.
  intro K; unfold accounts, initial, initial_lane; cbn [permits lane_a lane_b].
  split; [|unfold nonnegative; simpl; lia].
  unfold owners, used_slots, ready, issued; cbn [ps cs closure queue length parent_lock].
  repeat rewrite tally_map_zero by reflexivity.
  repeat rewrite tally_repeat_zero by reflexivity.
  simpl; f_equal; lia.
Qed.

Inductive Reachable (start : State) : State -> Prop :=
| AtStart : Reachable start start
| AfterStep s t a s' : Reachable start s -> Step s t a s' -> Reachable start s'.

(* 对 Reachable 归纳。零步用 initial_accounts，多走一步用 resource_step。
   两个分支覆盖任意长度的合法执行前缀，无需列举调度顺序。 *)
Theorem resource_invariant k pa pb ca cb s : 2 <= k -> Reachable (initial k pa pb ca cb) s ->
  accounts k s /\ nonnegative (permits s).
Proof.
  intros K H; induction H; [now apply initial_accounts |].
  eapply resource_step; [exact (proj1 IHReachable) | eassumption].
Qed.

End Protocol.
