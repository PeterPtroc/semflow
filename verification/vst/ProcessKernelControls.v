From Coq Require Import List PArith ZArith Lia.
From compcert Require Import AST Clight Coqlib Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ClightProjection ProcessOrdinaryProjection ProcessProjectionLifecycle SysV.
Import ListNotations.
Local Open Scope Z_scope.

Local Lemma load_int_projects j m common src dst chunk ofs word :
  Mem.inject j m common -> j src = Some (dst, 0) ->
  Mem.load chunk m src ofs = Some (Vint word) ->
  Mem.load chunk common dst ofs = Some (Vint word).
Proof.
  intros Inj At Read.
  destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ Inj Read At) as (v & Load & Rel).
  rewrite Z.add_0_r in Load. inversion Rel; subst; exact Load.
Qed.

Local Lemma read_batch_projects j m common src dst n ofs batch :
  Mem.inject j m common -> j src = Some (dst, 0) ->
  read_batch m src ofs n = Some batch -> read_batch common dst ofs n = Some batch.
Proof.
  intros Inj At. revert ofs batch.
  induction n as [|n IH]; intros ofs batch Read; cbn [read_batch] in *; [exact Read |].
  destruct (Mem.load Mint16unsigned m src ofs) as [[]|] eqn:Index; try discriminate.
  destruct (Mem.load Mint16signed m src (ofs + 2)) as [[]|] eqn:Delta; try discriminate.
  destruct (Mem.load Mint16signed m src (ofs + 4)) as [[]|] eqn:Flags; try discriminate.
  rewrite (load_int_projects _ _ _ _ _ _ _ _ Inj At Index),
    (load_int_projects _ _ _ _ _ _ _ _ Inj At Delta),
    (load_int_projects _ _ _ _ _ _ _ _ Inj At Flags).
  destruct (decode_key (Int.unsigned i)) as [key|]; [|discriminate].
  destruct (read_batch m src (ofs + 6) n) as [tail|] eqn:Tail; [|discriminate].
  rewrite (IH _ _ Tail). exact Read.
Qed.

Local Lemma read_u16_projects j m common src dst ofs word :
  Mem.inject j m common -> j src = Some (dst, 0) ->
  read_u16 m src ofs = Some word -> 0 <= word -> read_u16 common dst ofs = Some word.
Proof.
  intros Inj At. unfold read_u16.
  destruct (Mem.load Mint16unsigned m src ofs) as [v|] eqn:Read; [|discriminate].
  destruct v; cbn [option_map]; intros Eq Nonnegative; injection Eq as <-; try lia.
  now rewrite (load_int_projects _ _ _ _ _ _ _ _ Inj At Read).
Qed.

Local Lemma read_setall_projects j m common src dst ofs values :
  Mem.inject j m common -> j src = Some (dst, 0) ->
  read_initial_values m src ofs = Some values -> set_in_range values ->
  read_initial_values common dst ofs = Some values.
Proof.
  intros Inj At. unfold read_initial_values.
  destruct (read_u16 m src ofs) as [mu|] eqn:Mu; [|discriminate].
  destruct (read_u16 m src (ofs + 2)) as [e|] eqn:EmptyRead; [|discriminate].
  destruct (read_u16 m src (ofs + 4)) as [qa|] eqn:QA; [|discriminate].
  destruct (read_u16 m src (ofs + 6)) as [qb|] eqn:QB; [|discriminate].
  destruct (read_u16 m src (ofs + 8)) as [ra|] eqn:RA; [|discriminate].
  destruct (read_u16 m src (ofs + 10)) as [rb|] eqn:RB; [|discriminate].
  intros Eq Bounds. injection Eq as <-.
  rewrite (read_u16_projects _ _ _ _ _ _ _ Inj At Mu (proj1 (Bounds Mutex))),
    (read_u16_projects _ _ _ _ _ _ _ Inj At EmptyRead (proj1 (Bounds Empty))),
    (read_u16_projects _ _ _ _ _ _ _ Inj At QA (proj1 (Bounds QuotaA))),
    (read_u16_projects _ _ _ _ _ _ _ Inj At QB (proj1 (Bounds QuotaB))),
    (read_u16_projects _ _ _ _ _ _ _ Inj At RA (proj1 (Bounds ReadyA))),
    (read_u16_projects _ _ _ _ _ _ _ Inj At RB (proj1 (Bounds ReadyB))). reflexivity.
Qed.

(* The System V operations below preserve the scheduled process memory on
   success. Interrupted and rejected calls can instead write its errno. *)
Definition successful_sysv_result event : option int :=
  match event with
  | SemaphoreCreated sid => Some sid
  | SemaphoreConfigured _ | SemaphoreRemoved | SemopEnded _ Committed => Some Int.zero
  | _ => None
  end.

(* Replay the same successful kernel transition on the common memory.
   Pointer arguments can move, but the array bytes and the semaphore
   state transition must satisfy the original syscall rule. *)
Theorem successful_sysv_reduction_projects ge w pid p fd args args' k k' m common event ret reduced j :
  blockwise j -> Mem.inject j m common -> Val.inject_list j args args' ->
  successful_sysv_result event = Some ret ->
  reduce clight_internal_step ge pid p w (Callstate fd args k m) event
    (Running (Returnstate (Vint ret) k m)) reduced ->
  reduce clight_internal_step ge pid p w (Callstate fd args' k' common) event
    (Running (Returnstate (Vint ret) k' common)) reduced.
Proof.
  intros [Zero _] Inj Args Success Step.
  inversion Step; subst; cbn [successful_sysv_result] in Success; try discriminate.
  all: unfold int_arg in *.
  all: repeat match goal with
  | Rel : Val.inject_list _ (_ :: _) _ |- _ => inversion Rel; subst; clear Rel
  | Rel : Val.inject_list _ [] _ |- _ => inversion Rel; subst; clear Rel
  | Rel : Val.inject _ (Vint _) _ |- _ => inversion Rel; subst; clear Rel
  | Rel : Val.inject _ (Vlong _) _ |- _ => inversion Rel; subst; clear Rel
  end.
  - now apply ReduceSemget.
  - match goal with
    | Load : Mem.loadv Mptr m ?arg = Some (Vptr _ _), Arg : Val.inject j ?arg _ |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Inj Load Arg) as (ptr & Read & Rel);
      inversion Rel; subst; clear Rel
    end.
    match goal with
    | At : j ?b = Some (?dst, ?delta) |- _ =>
      pose proof (Zero b dst delta At) as ->; rewrite Ptrofs.add_zero in Read;
      eapply ReduceSetAll; [eassumption | exact Read | eapply read_setall_projects; eassumption | eassumption]
    end.
  - eapply ReduceRemoveSet; eassumption.
  - destruct result; try discriminate Success. injection Success as <-.
    match goal with
    | Ptr : Val.inject j (Vptr _ _) _ |- _ => inversion Ptr; subst; clear Ptr
    end.
    match goal with
    | At : j ?b = Some (?dst, ?delta) |- _ =>
      pose proof (Zero b dst delta At) as ->; rewrite Ptrofs.add_zero
    end.
    eapply ReduceSemop with (err := err);
      [eassumption | eapply read_batch_projects; eassumption | eassumption | eassumption | reflexivity].
Qed.

Local Lemma sysv_successful_reply transition ge w pid event after result :
  schedule transition ge w pid event after -> successful_sysv_result event = Some result ->
  exists p before synced fd args k reduced,
    PTree.get pid (processes w) = Some p /\ life p = Running before /\
    import_shared (mapping w) (state_mem before) = Some synced /\
    with_mem before synced = Callstate fd args k synced /\
    reduce transition ge pid p w (Callstate fd args k synced) event
      (Running (Returnstate (Vint result) k synced)) reduced /\
    mapping after = mapping w /\
    semaphore_set after = semaphore_set reduced /\ adjustments after = adjustments reduced /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (Vint result) k synced))) /\
    (forall peer, peer <> pid -> PTree.get peer (processes after) = PTree.get peer (processes w)).
Proof.
  intros Step Reply.
  destruct event; cbn [successful_sysv_result] in Reply; try discriminate.
  all: try (destruct ret; cbn in Reply; try discriminate).
  all: injection Reply as <-.
  all: inversion Step as [old reduced self p before synced event next region Present Live Import Reduce Export]; subst;
    inversion Reduce; subst.
  all: try match goal with Eq : errno_after_semop _ _ Committed _ _ |- _ => cbn [errno_after_semop] in Eq; subst end.
  all: match goal with Eq : syscall _ _ _ _ _ _ _ ?m = with_mem ?s ?synced |- _ =>
    assert (m = synced) as -> by (apply (f_equal state_mem) in Eq; now destruct s)
  end.
  all: pose proof (shared_snapshot_round_trip _ _ _ Import) as RoundTrip;
    cbn [reconcile state_mem after_semop replace_set mapping] in Export;
    rewrite RoundTrip in Export; injection Export as <-.
  all: eexists _, _, _, _, _, _, _; split; [exact Present |]; split; [exact Live |]; split; [exact Import |];
    split; [symmetry; eassumption |].
  all: split; [match goal with Call : syscall _ _ _ _ _ _ _ _ = with_mem _ _ |- _ =>
    rewrite <- Call in Reduce; exact Reduce end |].
  all: split; [reflexivity |]; split; [reflexivity |]; split; [reflexivity |]; split; [apply PTree.gss |].
  all: intros peer Other; cbn [update_life replace_processes after_semop replace_set processes]; now rewrite PTree.gso.
Qed.

(* The projection of the syscall keeps the caller continuation and all
   other controls. It uses the memory imported by the concrete scheduler. *)
Theorem successful_sysv_preserves_controls program w pid event after ret j controls view target common :
  ProgramLink.linked = Some program ->
  clight_production_fragment w pid event after -> successful_sysv_result event = Some ret ->
  mapping w = Some view -> running_controls_project (globalenv program) w j controls view target common ->
  exists p fd args k reduced,
    PTree.get pid (processes w) = Some p /\
    (exists ctl, PTree.get pid controls = Some ctl /\ with_mem ctl common = Callstate fd args k common) /\
    reduce clight_internal_step (globalenv program) pid p w (Callstate fd args k common) event
      (Running (Returnstate (Vint ret) k common)) reduced /\
    semaphore_set after = semaphore_set reduced /\ adjustments after = adjustments reduced /\
    mapping after = Some view /\
    running_controls_project (globalenv program) after j
      (PTree.set pid (Returnstate (Vint ret) k common) controls) view target common.
Proof.
  intros Linked (prog & Actual & Step) Result Map Project.
  assert (prog = program) as -> by congruence.
  destruct (sysv_successful_reply _ _ _ _ _ _ _ Step Result)
    as (p & before & synced & fd & args & k & reduced & Present & Live & Import & Call & Reduction &
        SameMap & SetAfter & Undo & At & Peers).
  destruct (Project _ _ _ Present Live) as (ctl & m & Ctl & Imported & Backing & Globals & Blocks & Related).
  rewrite Map in Import. assert (m = synced) as -> by congruence.
  rewrite Call in Related. inversion Related as [|? ? projected_args ? projected_k ? ? Values Cont Inj|]; subst.
  match goal with C : Callstate _ _ _ _ = with_mem ctl common |- _ =>
    assert (with_mem ctl common = Callstate fd projected_args projected_k common) as ProjectedCall
      by (destruct ctl; cbn [with_mem] in *; congruence)
  end.
  rewrite ProjectedCall in Related.
  pose proof (state_projects_dry_memory _ _ _ Related) as Memory.
  exists p, fd, projected_args, projected_k, reduced. split; [exact Present |]. split.
  { exists ctl. split; [exact Ctl | exact ProjectedCall]. }
  split.
  { exact (successful_sysv_reduction_projects (globalenv program) w pid p fd args projected_args
      k projected_k synced common event ret reduced (j pid) Blocks Memory Values Result Reduction). }
  split; [exact SetAfter |]. split; [exact Undo |]. split; [congruence |].
  intros who pr st Found Active.
  destruct (peq who pid) as [->|Other].
  - rewrite At in Found. injection Found as <-. cbn [life] in Active. injection Active as <-.
    eexists _, synced. rewrite PTree.gss. split; [reflexivity |].
    split; [eapply synced_import_idempotent; exact Import |]. split; [exact Backing |].
    split; [exact Globals |]. split; [exact Blocks |].
    constructor; [constructor | exact Cont | exact Memory].
  - rewrite (Peers who Other) in Found.
    destruct (Project _ _ _ Found Active) as (pc & ms & PC & Sync & Base & Global & Unique & Peer).
    exists pc, ms. rewrite PTree.gso by exact Other. repeat (first [assumption | split]).
Qed.
