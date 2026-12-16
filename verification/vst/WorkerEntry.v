From VST.floyd Require Import proofauto Component.
From SemFlow Require Import WorkerClight WorkerDelay.
From SemFlow Require ProcessCore.

#[local] Existing Instance WorkerDelay.CompSpecs.

Definition t_config := Tstruct _Config noattr.
Definition t_actor := Tstruct _Actor noattr.
Definition t_run := Tstruct _Run noattr.

Record Worker := worker {
  run_ptr : val;
  config_ptr : val;
  worker_index : Z;
  actor_share : share;
  startup_ms : Z;
  is_producer : bool
}.

Definition actor_path index := [ArraySubsc index; StructField _actors].
Definition actor_ptr w := field_address t_config (actor_path (worker_index w)) (config_ptr w).
Definition vint z := Vint (Int.repr z).
Definition word_index w := Vlong (Int64.repr (worker_index w)).
Definition worker_ok w :=
  isptr (run_ptr w) /\ 0 <= startup_ms w <= 3000 /\ 0 <= worker_index w < 32 /\
  field_compatible t_config (actor_path (worker_index w)) (config_ptr w) /\ readable_share (actor_share w).
Definition start_cell w :=
  field_at (actor_share w) t_actor [StructField _start_ms] (vint (startup_ms w)) (actor_ptr w).
Definition role_cell w :=
  field_at (actor_share w) t_actor [StructField _produces] (bool2val (is_producer w)) (actor_ptr w).

(* The worker loops will supply the per-role resource assertions. At entry,
   the same resources are available after a successful startup delay. *)
Record DispatchResources := dispatch_resources {
  before_dispatch : Worker -> mpred;
  after_dispatch : Worker -> bool -> int -> Z -> Z -> mpred
}.

Definition getpid_spec (self : positive) := DECLARE _getpid
  WITH prior : Z
  PRE [] PROP (Z.pos self <= Int.max_signed) PARAMS () SEP (clock_ns prior)
  POST [ tint ] PROP () RETURN (ProcessCore.pid_result self) SEP (clock_ns prior).

Definition produce_spec res self := DECLARE _produce
  WITH w : Worker, ep : val, e : int, began : Z
  PRE [ tptr t_run, tptr t_config, tulong, tint ]
    PROP (worker_ok w; is_producer w = true)
    PARAMS (run_ptr w; config_ptr w; word_index w; ProcessCore.pid_result self)
    SEP (start_cell w; role_cell w; before_dispatch res w; errno_cell ep e; clock_ns began)
  POST [ tint ] EX r : int, EX err : int, EX finish : Z,
    PROP (began <= finish) RETURN (Vint r)
    SEP (start_cell w; role_cell w; after_dispatch res w true r began finish; errno_cell ep err; clock_ns finish).

Definition consume_spec res self := DECLARE _consume
  WITH w : Worker, ep : val, e : int, began : Z
  PRE [ tptr t_run, tptr t_actor, tint ]
    PROP (worker_ok w; is_producer w = false)
    PARAMS (run_ptr w; actor_ptr w; ProcessCore.pid_result self)
    SEP (start_cell w; role_cell w; before_dispatch res w; errno_cell ep e; clock_ns began)
  POST [ tint ] EX r : int, EX err : int, EX finish : Z,
    PROP (began <= finish) RETURN (Vint r)
    SEP (start_cell w; role_cell w; after_dispatch res w false r began finish; errno_cell ep err; clock_ns finish).

Inductive Dispatch := StartupFailed | WorkerReturned (began : Z).
Definition entry_result w start finish r error ending :=
  match ending with
  | StartupFailed => r = Int.mone /\ delay_result (startup_ms w) start finish (-1) error
  | WorkerReturned began => start <= began <= finish /\ ns_ms (startup_ms w) <= began - start
  end.
Definition entry_world res w r finish ending :=
  match ending with
  | StartupFailed => before_dispatch res w
  | WorkerReturned began => after_dispatch res w (is_producer w) r began finish
  end.
Definition worker_run_spec res self := DECLARE _worker_run
  WITH w : Worker, ep : val, e : int, start : Z
  PRE [ tptr t_run, tptr t_config, tulong ]
    PROP (worker_ok w; Z.pos self <= Int.max_signed)
    PARAMS (run_ptr w; config_ptr w; word_index w)
    SEP (start_cell w; role_cell w; before_dispatch res w; errno_cell ep e; clock_ns start)
  POST [ tint ] EX r : int, EX err : int, EX finish : Z, EX ending : Dispatch,
    PROP (entry_result w start finish r err ending) RETURN (Vint r)
    SEP (start_cell w; role_cell w; entry_world res w r finish ending; errno_cell ep err; clock_ns finish).

Definition Gprog res self : funspecs :=
  (WorkerDelay.Gprog ++ [getpid_spec self; produce_spec res self;
                        consume_spec res self; worker_run_spec res self])%list.

Lemma selected_actor_address w : worker_ok w ->
  force_val (sem_binary_operation' Oadd (tarray t_actor 32) tulong
    (eval_field t_config _actors (config_ptr w)) (word_index w)) = actor_ptr w.
Proof.
  intros (_ & _ & Index & Fit & _).
  unfold actor_ptr. rewrite field_compatible_field_address by exact Fit.
  destruct Fit as [Ptr _]. destruct (config_ptr w) as [| | | | |b ofs] eqn:C; try contradiction.
  unfold actor_path.
  (* Constants are the offsets and sizeof from the generated layouts. *)
  change (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 40))
                  (Ptrofs.mul (Ptrofs.repr 20) (Ptrofs.of_int64 (Int64.repr (worker_index w))))) =
          offset_val (40 + 20 * worker_index w) (Vptr b ofs)).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
  rewrite ptrofs_mul_repr. exact (offset_offset_val (Vptr b ofs) 40 (20 * worker_index w)).
Qed.

Definition worker_join res w ep began :=
  EX r : int, EX err : int, EX finish : Z,
    PROP (began <= finish) LOCAL (temp _t'3 (Vint r))
    SEP (start_cell w; role_cell w; entry_world res w r finish (WorkerReturned began);
         errno_cell ep err; clock_ns finish).

Theorem body_worker_run res self :
  semax_body Vprog (Gprog res self) f_worker_run (worker_run_spec res self).
Proof.
  start_function.
  pose proof H as OK. destruct H as (Run & Starting & Index & Fit & Read).
  forward.
  pose proof (selected_actor_address w OK) as Address.
  unfold t_actor, t_config in Address. rewrite Address.
  unfold start_cell. forward. fold (start_cell w).
  forward_call (startup_ms w, ep, e, start).
  Intros reply. destruct reply as [[r err] now]. Intros. cbn [fst snd] in *.
  pose proof H as Delay.
  destruct H as (Clock & [(Code & Elapsed) | (Code & Error)]); subst r.
  - forward_if. { exfalso. vm_compute in H. discriminate H. }
    forward_call now.
    unfold role_cell. forward.
    { entailer!; destruct (is_producer w); [right | left]; reflexivity. }
    fold (role_cell w).
    forward_if (worker_join res w ep now).
    + assert (is_producer w = true) as Role.
      { match goal with B : typed_true tbool _ |- _ =>
          destruct (is_producer w); [reflexivity | vm_compute in B; discriminate B]
        end. }
      forward_call (w, ep, err, now).
      Intros reply. destruct reply as [[returned error] finish]. Intros. cbn [fst snd] in *.
      forward. unfold worker_join, entry_world. Exists returned error finish. rewrite Role. entailer!.
    + assert (is_producer w = false) as Role.
      { match goal with B : typed_false tbool _ |- _ =>
          destruct (is_producer w); [vm_compute in B; discriminate B | reflexivity]
        end. }
      forward_call (w, ep, err, now).
      Intros reply. destruct reply as [[returned error] finish]. Intros. cbn [fst snd] in *.
      forward. unfold worker_join, entry_world. Exists returned error finish. rewrite Role. entailer!.
    + unfold worker_join. Intros r err' finish. forward.
      Exists r err' finish (WorkerReturned now). cbn [entry_result]. entailer!.
  - forward_if.
    + forward. Exists Int.mone err now StartupFailed.
      cbn [entry_result entry_world]. entailer!.
    + exfalso. apply H. reflexivity.
Qed.

Theorem getpid_contract_matches_core transition ge self pr host sg args cc k m op l host' :
  ProcessCore.reduce transition ge self pr host
    (ProcessCore.syscall "getpid"%string sg args tint cc [] k m) op l host' <->
  op = ProcessCore.CStep /\
  l = ProcessCore.Running (Clight.Returnstate (ProcessCore.pid_result self) k m) /\ host' = host.
Proof.
  split.
  - inversion 1; subst; cbn [ProcessCore.local_c_state] in *; tauto.
  - intros (-> & -> & ->). apply ProcessCore.ReducePID.
Qed.

Theorem startup_delay_in_worker_environment res self :
  semax_body Vprog (Gprog res self) f_delay_ms delay_spec.
Proof.
  eapply semax_body_subsumespec; [apply body_delay_ms | |].
  - apply semax_prog.suboption_make_tycontext_s_g.
    + intros i. rewrite !initial_world.make_tycontext_s_find_id.
      unfold Gprog. rewrite assoclists.find_id_app_char.
      destruct (initial_world.find_id i WorkerDelay.Gprog);
        [apply sub_option_refl | exact I].
    + vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
      apply list_norepet_nil.
    + vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
      apply list_norepet_nil.
  - intros i. unfold Gprog. rewrite assoclists.find_id_app_char.
    destruct (initial_world.find_id i WorkerDelay.Gprog);
      [apply expr.subsumespec_refl | exact I].
Qed.
