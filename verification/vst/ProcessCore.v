From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Ctypes Clight Values Memory Memdata Integers Events Globalenvs Maps Cop.
From SemFlow Require Import ProgramLink SysV Protocol.
From SemFlow Require ClightLocal.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

(* This is an execution fragment, not yet ExecutionOf(ActualCProgram).
   Unmodeled externals have no step here. Mutable shared bytes are imported
   before each scheduled step and published after it; other blocks remain
   process-local. A successful MAP_SHARED allocation registers the backing
   bytes in the host before fork. A proof of the projection from GCC/Linux is still required. *)
Record SharedView := shared_view { shared_block : block; shared_bytes : list memval }.
Definition state_mem s :=
  match s with Clight.State _ _ _ _ _ m | Callstate _ _ _ m | Returnstate _ _ m => m end.
Definition with_mem s m :=
  match s with
  | Clight.State f c k e le _ => Clight.State f c k e le m
  | Callstate fd args k _ => Callstate fd args k m
  | Returnstate v k _ => Returnstate v k m
  end.
Definition import_shared region m :=
  match region with None => Some m | Some view => Mem.storebytes m (shared_block view) 0 (shared_bytes view) end.
Definition export_shared region m :=
  match region with
  | None => Some None
  | Some view =>
      option_map (fun bytes => Some (shared_view (shared_block view) bytes))
        (Mem.loadbytes m (shared_block view) 0 (Z.of_nat (List.length (shared_bytes view))))
  end.

Theorem import_preserves_private_reads view m m' b ofs n :
  import_shared (Some view) m = Some m' -> b <> shared_block view -> 0 <= n ->
  Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n.
Proof. cbn [import_shared]; intros Store Private Length. eapply Mem.loadbytes_storebytes_other; [exact Store | lia | now left]. Qed.

Theorem imported_view_is_current view m m' :
  import_shared (Some view) m = Some m' ->
  Mem.loadbytes m' (shared_block view) 0 (Z.of_nat (List.length (shared_bytes view))) =
  Some (shared_bytes view).
Proof. cbn [import_shared]; apply Mem.loadbytes_storebytes_same. Qed.

Theorem shared_snapshot_round_trip region m synchronized :
  import_shared region m = Some synchronized -> export_shared region synchronized = Some region.
Proof.
  destruct region as [[b bytes] |]; [|reflexivity].
  intro Imported. cbn [export_shared].
  rewrite (imported_view_is_current (shared_view b bytes) m synchronized Imported). reflexivity.
Qed.

Inductive Life := Running (s : Clight.state) | Zombie (status : int).
Record Process := process { parent_pid : option positive; errno_cell : val; life : Life }.
Record Host := host {
  processes : PTree.t Process;
  mapping : option SharedView;
  semaphore_set : option (int * Semaphores);
  adjustments : PTree.t Semaphores
}.
Definition replace_processes w ps := host ps (mapping w) (semaphore_set w) (adjustments w).
Definition update_life w pid p l :=
  replace_processes w (PTree.set pid (process (parent_pid p) (errno_cell p) l) (processes w)).
Definition zero_adj := sems 0 0 0 0 0 0.
Definition adjustment w pid := match PTree.get pid (adjustments w) with Some a => a | None => zero_adj end.
Definition exit_semantics w pid :=
  let set := option_map (fun '(id, m) =>
    (id, sem_set m Mutex (Z.max 0 (mutex m + mutex (adjustment w pid))))) (semaphore_set w) in
  host (processes w) (mapping w) set (PTree.remove pid (adjustments w)).
Definition after_fork w pid child p k m :=
  (* Linux copies the private address space and does not inherit semadj. *)
  host (PTree.set child (process (Some pid) (errno_cell p) (Running (Returnstate (Vint Int.zero) k m))) (processes w))
       (mapping w) (semaphore_set w) (PTree.remove child (adjustments w)).
Definition after_reap w child := replace_processes w (PTree.remove child (processes w)).
Definition after_semop w pid sid values adj :=
  host (processes w) (mapping w) (Some (sid, values)) (PTree.set pid adj (adjustments w)).

Definition replace_set w set :=
  host (processes w) (mapping w) set (PTree.empty Semaphores).
Definition replace_mapping w region :=
  host (processes w) (Some region) (semaphore_set w) (adjustments w).
Definition read_u16 m b ofs := option_map (fun v => match v with Vint x => Int.unsigned x | _ => -1 end)
                                     (Mem.load Mint16unsigned m b ofs).
Definition read_initial_values m b ofs :=
  match read_u16 m b ofs, read_u16 m b (ofs+2), read_u16 m b (ofs+4),
        read_u16 m b (ofs+6), read_u16 m b (ofs+8), read_u16 m b (ofs+10) with
  | Some mu, Some e, Some qa, Some qb, Some ra, Some rb => Some (sems mu e qa qb ra rb)
  | _, _, _, _, _, _ => None
  end.

Definition int_arg n := Vint (Int.repr n).
Definition pid_result p := int_arg (Z.pos p).
Definition child_waits_for expected child := expected = Int.mone \/ expected = Int.repr (Z.pos child).
Definition encoded_exit_status status := Int.shl (Int.and status (Int.repr 255)) (Int.repr 8).
Definition syscall name sg args ret cc vs k m :=
  Callstate (External (EF_external name sg) args ret cc) vs k m.
Definition local_c_state := ClightLocal.local_c_state.
Definition set_errno p m n := Mem.storev Mint32 m (errno_cell p) (int_arg n).

Definition decode_key n :=
  match n with
  | 0 => Some Mutex | 1 => Some Empty | 2 => Some QuotaA | 3 => Some QuotaB
  | 4 => Some ReadyA | 5 => Some ReadyB | _ => None
  end.
Fixpoint read_batch (m : mem) b ofs n : option (list SemOp) :=
  match n with
  | O => Some []
  | S rest =>
      match Mem.load Mint16unsigned m b ofs, Mem.load Mint16signed m b (ofs+2), Mem.load Mint16signed m b (ofs+4) with
      | Some (Vint index), Some (Vint delta), Some (Vint flags) =>
          match decode_key (Int.unsigned index), read_batch m b (ofs+6) rest with
          | Some key, Some tail =>
              if Int.eq delta Int.zero then None else
              if Int.eq flags Int.zero then Some (sem_op key (Int.signed delta) false :: tail) else
              if Int.eq flags (Int.repr 4096) then Some (sem_op key (Int.signed delta) true :: tail) else None
          | _, _ => None
          end
      | _, _, _ => None
      end
  end.

Inductive KernelEvent :=
| CStep | Forked (child : positive) | ForkFailed (err : Z)
| Exited (status : int) | Reaped (child : positive) (status : int) | WaitFailed (err : Z)
| Mapped (base : block) (size : Z) | MappingFailed
| SemaphoreCreated (id : int) | SemaphoreConfigured (values : Semaphores)
| SemaphoreRemoved | SemaphoreCallFailed
| SemopEnded (batch : list SemOp) (ret : SemopResult).
Definition errno_after_semop p m result errno m' :=
  match result with
  | Committed => m' = m
  | Interrupted => errno = 4 /\ set_errno p m errno = Some m'
  | Rejected => 0 < errno <= Int.max_signed /\ errno <> 4 /\ set_errno p m errno = Some m'
  end.

(* Linux returns a positive int in errno. Its representation preserves the
   distinction used by the production apply loop. *)
Theorem semop_failure_errno_matches_interruption p m result errno m' :
  errno_after_semop p m result errno m' -> result <> Committed ->
  (Int.repr errno = Int.repr 4 <-> result = Interrupted).
Proof.
  destruct result; cbn [errno_after_semop].
  - intros _ Impossible. contradiction Impossible; reflexivity.
  - intros (-> & _) _. split; reflexivity.
  - intros (Range & Different & _) _. split; [|discriminate].
    intro Equal. apply (f_equal Int.signed) in Equal.
    change (0 < errno <= 2147483647) in Range.
    assert (Fits : Int.min_signed <= errno <= Int.max_signed)
      by (change (-2147483648 <= errno <= 2147483647); lia).
    rewrite (Int.signed_repr _ Fits) in Equal. change (errno = 4) in Equal.
    contradiction.
Qed.

Definition semop_return result := match result with Committed => int_arg 0 | _ => int_arg (-1) end.

(* Kernel-step proofs do not use the ordinary C transition relation. Keep
   them parametric so they do not depend on the ambient external-call
   parameters of CompCert's stock Clight semantics. *)
Section RunningProcesses.
Variable c_transition : Clight.genv -> Clight.state -> Clight.state -> Prop.

Inductive reduce (ge : Clight.genv) pid p w : Clight.state -> KernelEvent -> Life -> Host -> Prop :=
| ReduceC s s' :
    local_c_state s -> c_transition ge s s' ->
    reduce ge pid p w s CStep (Running s') w
(* Clight's stock step_call only evaluates the fixed arity. This rule adds
   C's default conversions on the extra arguments of an external variadic
   call. It does not grant semantics to the target routine. *)
| ReduceVararg f dst target actual k le te m fixed rty cc ptr ef args :
    classify_fun (typeof target) = fun_case_f fixed rty cc ->
    cc_vararg cc = Some (Z.of_nat (List.length fixed)) ->
    (List.length fixed < List.length actual)%nat ->
    eval_expr ge le te m target ptr ->
    Genv.find_funct ge ptr = Some (External ef fixed rty cc) ->
    eval_exprlist ge le te m actual
      (fixed ++ map (fun x => default_argument_conversion (typeof x)) (skipn (List.length fixed) actual))%list args ->
    reduce ge pid p w (Clight.State f (Scall dst target actual) k le te m) CStep
      (Running (Callstate (External ef fixed rty cc) args (Kcall dst f le te k) m)) w
| ReduceFork sg args ret cc k m child :
    PTree.get child (processes w) = None -> Z.pos child <= Int.max_signed ->
    reduce ge pid p w (syscall "fork" sg args ret cc [] k m) (Forked child)
      (Running (Returnstate (pid_result child) k m)) (after_fork w pid child p k m)
| ReduceForkFailure sg args ret cc k m m' err :
    (err = 11 \/ err = 12) -> set_errno p m err = Some m' ->
    reduce ge pid p w (syscall "fork" sg args ret cc [] k m) (ForkFailed err)
      (Running (Returnstate (int_arg (-1)) k m')) w
| ReducePID sg args ret cc k m :
    reduce ge pid p w (syscall "getpid" sg args ret cc [] k m) CStep
      (Running (Returnstate (pid_result pid) k m)) w
| ReduceErrno sg args ret cc k m :
    reduce ge pid p w (syscall "__errno_location" sg args ret cc [] k m) CStep
      (Running (Returnstate (errno_cell p) k m)) w
| ReduceExit sg args ret cc k m status :
    reduce ge pid p w (syscall "_exit" sg args ret cc [Vint status] k m)
      (Exited status) (Zombie (encoded_exit_status status)) (exit_semantics w pid)
| ReduceWait sg args ret cc k m m' want dst child c status :
    child <> pid -> PTree.get child (processes w) = Some c -> parent_pid c = Some pid ->
    child_waits_for want child -> life c = Zombie status ->
    Mem.storev Mint32 m dst (Vint status) = Some m' ->
    reduce ge pid p w (syscall "waitpid" sg args ret cc [Vint want; dst; int_arg 0] k m)
      (Reaped child status) (Running (Returnstate (pid_result child) k m')) (after_reap w child)
| ReduceWaitFailure sg args ret cc k m m' want dst err :
    (err = 4 \/ (err = 10 /\ forall child c, PTree.get child (processes w) = Some c ->
      parent_pid c = Some pid -> ~ child_waits_for want child)) ->
    set_errno p m err = Some m' ->
    reduce ge pid p w (syscall "waitpid" sg args ret cc [Vint want; dst; int_arg 0] k m)
      (WaitFailed err) (Running (Returnstate (int_arg (-1)) k m')) w
| ReduceAcquireLoad sg args ret cc k m ptr v :
    Mem.loadv Mint32 m ptr = Some (Vint v) ->
    reduce ge pid p w (syscall "__atomic_load_4" sg args ret cc [ptr; int_arg 2] k m)
      CStep (Running (Returnstate (Vint v) k m)) w
| ReduceReleaseStore sg args ret cc k m m' ptr v :
    Mem.storev Mint32 m ptr (Vint v) = Some m' ->
    reduce ge pid p w (syscall "__atomic_store_4" sg args ret cc [ptr; Vint v; int_arg 3] k m)
      CStep (Running (Returnstate Vundef k m')) w
| ReduceSharedMap sg args ret cc k m size allocated b ready :
    mapping w = None -> 0 < Int64.unsigned size ->
    Mem.alloc m 0 (Int64.unsigned size) = (allocated, b) ->
    let bytes := repeat (Byte Byte.zero) (Z.to_nat (Int64.unsigned size)) in
    Mem.storebytes allocated b 0 bytes = Some ready ->
    reduce ge pid p w
      (syscall "mmap" sg args ret cc [Vnullptr; Vlong size; int_arg 3; int_arg 33; int_arg (-1); Vlong Int64.zero] k m)
      (Mapped b (Int64.unsigned size)) (Running (Returnstate (Vptr b Ptrofs.zero) k ready))
      (replace_mapping w (shared_view b bytes))
| ReduceSharedMapFailure sg args ret cc k m size err m' :
    (err = 12 \/ err = 13 \/ err = 22) -> set_errno p m err = Some m' ->
    reduce ge pid p w
      (syscall "mmap" sg args ret cc [Vnullptr; Vlong size; int_arg 3; int_arg 33; int_arg (-1); Vlong Int64.zero] k m)
      MappingFailed (Running (Returnstate (Vptrofs Ptrofs.mone) k m')) w
| ReduceSemget sg args ret cc k m sid :
    semaphore_set w = None -> 0 <= Int.signed sid ->
    reduce ge pid p w (syscall "semget" sg args ret cc [int_arg 0; int_arg 6; int_arg 896] k m)
      (SemaphoreCreated sid) (Running (Returnstate (Vint sid) k m)) (replace_set w (Some (sid, zero_adj)))
| ReduceSemgetFailure sg args ret cc k m err m' :
    (err = 12 \/ err = 28) -> set_errno p m err = Some m' ->
    reduce ge pid p w (syscall "semget" sg args ret cc [int_arg 0; int_arg 6; int_arg 896] k m)
      SemaphoreCallFailed (Running (Returnstate (int_arg (-1)) k m')) w
| ReduceSetAll sg args ret cc k m sid old union_arg b ofs values :
    semaphore_set w = Some (sid, old) ->
    (* By-copy evaluation of the variadic union passes a reference to its bytes. *)
    Mem.loadv Mptr m union_arg = Some (Vptr b ofs) ->
    read_initial_values m b (Ptrofs.unsigned ofs) = Some values -> set_in_range values ->
    reduce ge pid p w (syscall "semctl" sg args ret cc [Vint sid; int_arg 0; int_arg 17; union_arg] k m)
      (SemaphoreConfigured values) (Running (Returnstate (int_arg 0) k m)) (replace_set w (Some (sid, values)))
| ReduceRemoveSet sg args ret cc k m sid values :
    semaphore_set w = Some (sid, values) ->
    reduce ge pid p w (syscall "semctl" sg args ret cc [Vint sid; int_arg 0; int_arg 0] k m)
      SemaphoreRemoved (Running (Returnstate (int_arg 0) k m)) (replace_set w None)
| ReduceSemctlFailure sg args ret cc k m sid cmd operands err m' :
    ((cmd = 17 /\ List.length operands = 1%nat) \/ (cmd = 0 /\ operands = [])) ->
    (err = 1 \/ err = 13 \/ err = 14 \/ err = 22 \/ err = 34) ->
    set_errno p m err = Some m' ->
    reduce ge pid p w (syscall "semctl" sg args ret cc ([Vint sid; int_arg 0; int_arg cmd] ++ operands) k m)
      SemaphoreCallFailed (Running (Returnstate (int_arg (-1)) k m')) w
| ReduceSemop sg args ret cc k m m' sid base ofs n batch before after adj' result err :
    1 <= Int64.unsigned n <= 3 ->
    read_batch m base (Ptrofs.unsigned ofs) (Z.to_nat (Int64.unsigned n)) = Some batch ->
    semaphore_set w = Some (sid, before) ->
    semop_finish batch before (adjustment w pid) result after adj' ->
    errno_after_semop p m result err m' ->
    reduce ge pid p w (syscall "semop" sg args ret cc [Vint sid; Vptr base ofs; Vlong n] k m)
      (SemopEnded batch result) (Running (Returnstate (semop_return result) k m'))
      (after_semop w pid sid after adj').

Definition reconcile l w :=
  match l with Running s => export_shared (mapping w) (state_mem s) | Zombie _ => Some (mapping w) end.

Inductive schedule (ge : Clight.genv) : Host -> positive -> KernelEvent -> Host -> Prop :=
| Scheduled w w' pid p original synchronized op l region :
    PTree.get pid (processes w) = Some p -> life p = Running original ->
    import_shared (mapping w) (state_mem original) = Some synchronized ->
    reduce ge pid p w (with_mem original synchronized) op l w' ->
    reconcile l w' = Some region ->
    schedule ge w pid op
      (update_life (host (processes w') region (semaphore_set w') (adjustments w')) pid p l).

(* Committed semop changes kernel counters and SEM_UNDO accounting. Its
   process-memory result is a read-only step even with a shared mapping. *)
Theorem committed_semop_preserves_mapping ge w pid batch w' :
  schedule ge w pid (SemopEnded batch Committed) w' -> mapping w' = mapping w.
Proof.
  intro Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduce Export]; subst.
  inversion Reduce; subst.
  match goal with Eq : errno_after_semop _ _ Committed _ _ |- _ => cbn [errno_after_semop] in Eq; subst end.
  assert (Synchronized : state_mem (with_mem original synchronized) = synchronized) by now destruct original.
  match goal with Eq : _ = with_mem original synchronized |- _ =>
    apply (f_equal state_mem) in Eq; rewrite Synchronized in Eq; cbn [state_mem syscall] in Eq; subst
  end.
  cbn [reconcile after_semop state_mem mapping] in Export.
  pose proof (shared_snapshot_round_trip _ _ _ Import) as Same.
  cbn [update_life replace_processes mapping]. congruence.
Qed.

Definition production_fragment_step w pid op w' :=
  exists program, linked = Some program /\ schedule (Clight.globalenv program) w pid op w'.

Lemma reduction_preserves_running_peer ge pid p w s op l w' peer observed st :
  reduce ge pid p w s op l w' ->
  PTree.get peer (processes w) = Some observed -> life observed = Running st ->
  PTree.get peer (processes w') = Some observed.
Proof.
  intros R Present RunningPeer. inversion R; subst; try exact Present.
  - cbn [after_fork processes]. rewrite PTree.gso; [exact Present | congruence].
  - cbn [after_reap replace_processes processes].
    rewrite PTree.gro; [exact Present | congruence].
Qed.

Theorem schedule_preserves_running_peer ge w pid op w' peer observed st :
  schedule ge w pid op w' -> peer <> pid ->
  PTree.get peer (processes w) = Some observed -> life observed = Running st ->
  PTree.get peer (processes w') = Some observed.
Proof.
  intros Step Other Present Active. inversion Step; subst.
  cbn [update_life replace_processes processes].
  rewrite PTree.gso by exact Other.
  eapply reduction_preserves_running_peer; eassumption.
Qed.

Theorem fork_child_inherits_snapshot w pid child p k m :
  PTree.get child (processes (after_fork w pid child p k m)) =
    Some (process (Some pid) (errno_cell p) (Running (Returnstate (Vint Int.zero) k m))) /\
  adjustment (after_fork w pid child p k m) child = zero_adj.
Proof. unfold after_fork, adjustment; cbn; rewrite PTree.gss, PTree.grs; auto. Qed.

Theorem reap_removes_only_child w child :
  PTree.get child (processes (after_reap w child)) = None /\
  forall other, other <> child -> PTree.get other (processes (after_reap w child)) = PTree.get other (processes w).
Proof. unfold after_reap, replace_processes; cbn; split; [apply PTree.grs | intros; now apply PTree.gro]. Qed.

Theorem reduction_semop_atomic ge pid p w s batch ret l w' :
  reduce ge pid p w s (SemopEnded batch ret) l w' ->
  exists sid old new,
    semaphore_set w = Some (sid, old) /\ semaphore_set w' = Some (sid, new) /\
    (ret = Committed -> new = sum_batch batch old) /\
    (ret <> Committed -> new = old /\ adjustment w' pid = adjustment w pid).
Proof.
  intro R. inversion R; subst.
  exists sid, before, after. split; [assumption |]. split; [reflexivity |]. split.
  - intro H; subst.
    match goal with S : semop_finish _ _ _ Committed _ _ |- _ =>
      inversion S; subst; eapply checked_batch_exact; eassumption end.
  - intro Failed.
    match goal with S : semop_finish _ _ _ _ _ _ |- _ =>
      destruct (failed_batch_has_no_effect _ _ _ _ _ _ S Failed) as [-> Same] end.
    unfold adjustment at 1; cbn [after_semop adjustments]; rewrite PTree.gss. auto.
Qed.

Lemma committed_batch_in_range ge pid p w s batch l w' sid old :
  reduce ge pid p w s (SemopEnded batch Committed) l w' ->
  semaphore_set w = Some (sid, old) -> set_in_range old ->
  exists new, semaphore_set w' = Some (sid, new) /\ set_in_range new.
Proof.
  intros R Hset Bounds. inversion R; subst.
  match goal with S : semaphore_set w = Some _ |- _ =>
    rewrite Hset in S; inversion S; subst; clear S end.
  exists after. split; [reflexivity |].
  match goal with S : semop_finish _ _ _ Committed _ _ |- _ =>
    inversion S; subst; eapply checked_batch_range; eassumption end.
Qed.

Lemma logged_actions_have_no_batch {Job} t (a : @Action Job) :
  needs_log_lock a -> sync_batch t a = [].
Proof. destruct a; cbn [needs_log_lock sync_batch]; intuition. Qed.

Lemma reduce_semop_nonempty ge pid p w s batch ret l w' :
  reduce ge pid p w s (SemopEnded batch ret) l w' -> batch <> [].
Proof.
  intro R; inversion R; subst.
  match goal with S : semop_finish _ _ _ _ _ _ |- _ => destruct S; discriminate end.
Qed.

(* This bridge checks the external semaphore transition, not the application
   control-flow premise. The latter must follow from the worker/parent proof. *)
Theorem production_sync_simulates {Job} sid w w' pid t (a : @Action Job) s l :
  production_fragment_step w pid (SemopEnded (sync_batch t a) Committed) w' ->
  semaphore_set w = Some (sid, permits s) -> set_in_range (permits s) ->
  LocalStep (select t s) a l ->
  exists s', Step s t a s' /\ semaphore_set w' = Some (sid, permits s').
Proof.
  intros (program & Linked & ScheduledStep) Hset Bounds Local.
  inversion ScheduledStep as [x y who current original synchronized op lifetime region Look Run In Red Out]; subst.
  destruct (reduction_semop_atomic _ _ _ _ _ _ _ _ _ Red)
    as (id & old & new & Old & New & Delta & Failure).
  assert (id = sid /\ old = permits s) as [-> ->] by (split; congruence).
  destruct (committed_batch_in_range _ _ _ _ _ _ _ _ _ _ Red Hset Bounds)
    as (new' & New' & Bounded).
  assert (new' = new) as -> by congruence.
  specialize (Delta eq_refl); rewrite batch_deltas_match in Delta.
  exists (replace_lane t s l (apply_batch t a (permits s))).
  split.
  - constructor; [exact Local | | apply bounded_set_nonnegative; now rewrite <- Delta].
    intro Log. exfalso. eapply (reduce_semop_nonempty _ _ _ _ _ _ _ _ _ Red).
    now apply logged_actions_have_no_batch.
  - cbn [update_life replace_processes semaphore_set]. destruct t; cbn [replace_lane permits] in *;
      now rewrite <- Delta.
Qed.

End RunningProcesses.

(* This instantiation supplies CompCert's real ordinary steps; the guard in
   ReduceC excludes both external Callstate and Sbuiltin. Modeled external
   calls must therefore take a rule in reduce instead. *)
Definition clight_internal_step := ClightLocal.ordinary_step.
Definition clight_production_fragment := production_fragment_step clight_internal_step.
