From Coq Require Import Lia List ZArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBackingFrame ProductionClightFrame
  ProductionExecution ProductionPoolFrame ProductionReplyFrame ProductionSourceFrame ProductionStepFrame.
From SemFlow Require MmapGuard ProductionDiagnostics ProductionPeer ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Definition timer_permit program (j : positive -> meminj) b rt op :=
  let w := timed_process_host rt in
  match op with
  | ProcessAction pid action => permitted_request (globalenv program) (j pid) b w pid action
  | LeftSleep pid _ => forall req p, PTree.get pid (pending_sleeps rt) = Some req ->
      PTree.get pid (processes w) = Some p ->
      writable_arg (j pid) b (errno_cell p) /\ writable_arg (j pid) b (timespec_address req)
  | _ => True
  end.

Theorem permitted_timer_frame program j b bytes rt op rt' :
  let w := timed_process_host rt in let n := Z.of_nat (length bytes) in
  ProgramLink.linked = Some program -> timed_step MmapGuard.linux_step rt op rt' ->
  mapping w = Some (shared_view b bytes) -> running_backing w b n -> (forall pid, j pid b <> None) ->
  (forall pid child, op = ProcessAction pid (Forked child) -> j pid = j child) ->
  timer_permit program j b rt op -> pool_frame j b n w (timed_process_host rt').
Proof.
  cbn zeta. intros Linked Step Map Full At Copy Permit.
  eapply timer_pool_frame; [exact Step|exact Map|exact Copy|].
  destruct Step as [m now requests future Later
    |m now requests prod pid next Idle (prog & Link & Schedule)
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    intros who Eq; cbn [event_process] in Eq; [discriminate Eq|injection Eq as <-|injection Eq as <-|injection Eq as <-].
  - assert (prog = program) as -> by congruence.
    eapply scheduled_selected_frame; [exact Schedule|exact Map|apply At| |exact Permit].
    intros. eapply Full; eassumption.
  - intros a st c result Found Live Here Run. cbn [timed_process_host] in Found, Here. assert (c = a) as -> by congruence.
    assert (result = st) as -> by congruence. apply snapshot_refl.
  - intros a st c result Found Live Here Run. cbn [timed_process_host] in Found, Map.
    assert (a = p) as -> by congruence. assert (st = s) as -> by congruence.
    cbn [timed_process_host update_life replace_processes processes] in Here. rewrite PTree.gss in Here.
    injection Here as <-. cbn [life] in Run. injection Run as <-.
    destruct (Permit req p Waiting Lookup) as (Err & Addr). rewrite Map in Import.
    pose proof (snapshot_import (j pid) _ _ _ _ Import) as First.
    eapply snapshot_trans; [exact First|]. eapply wake_frame; [exact Wake|apply At| |exact Err|exact Addr].
    eapply bound_frame; [apply At|exact (proj1 (Full _ _ _ Lookup Active))|exact First].
Qed.

Definition attached_backing s b n := root_mapping_detached s = false /\
  (exists bytes, mapping (host_of s) = Some (shared_view b bytes) /\ Z.of_nat (length bytes) = n) /\
  running_backing (host_of s) b n.

Lemma attached_kernel_frame points program j b n s op after :
  ProgramLink.linked = Some program -> production_step program (linux points) s (KernelEvent op) after ->
  attached_backing s b n -> (forall pid, j pid b <> None) ->
  (forall pid child, op = ProcessAction pid (Forked child) -> j pid = j child) ->
  timer_permit program j b (runtime s) op ->
  pool_frame j b n (host_of s) (host_of after) /\ attached_backing after b n.
Proof.
  intros Linked Move (Attached & (bytes & Map & <-) & Full) At Copy Permit.
  inversion Move as [before event next Step| | |]; subst.
  assert (Visible : uses_shared_view s (timed_actor op) = true)
    by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
  unfold runtime_for in Step. rewrite Visible in Step.
  pose proof (permitted_timer_frame _ _ _ _ _ _ _ Linked Step Map Full At Copy Permit) as Frame.
  destruct (ProductionPeer.timed_frame _ _ _ _ Step _ _ Map) as (new & View & Len).
  split; [exact Frame|]. split; [exact Attached|]. split.
  - exists new. split; [|now rewrite Len].
    cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping mapping]. now rewrite Attached.
  - eapply pool_backing; [exact At|exact Full|exact Frame].
Qed.

(* During the fork, worker and reap loops there are no file or libc
   actions. The backing length and permissions need only hold at entry. *)
Definition kernel_interval program j b run start stop := forall t event,
  (start <= t < stop)%nat -> action_at run t = Some event ->
  exists op, event = KernelEvent op /\ timer_permit program j b (runtime (at_state run t)) op /\
    (forall pid child, op = ProcessAction pid (Forked child) -> j pid = j child).

Theorem attached_interval_frame points program call run start stop j b n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (start <= stop)%nat ->
  (forall pid, j pid b <> None) -> attached_backing (at_state run start) b n ->
  kernel_interval program j b run start stop ->
  pool_frame j b n (host run start) (host run stop) /\ attached_backing (at_state run stop) b n.
Proof.
  intros Linked Exec Le At Attached. induction Le as [|t Le IH]; intros Range.
  - split; [apply pool_frame_refl|assumption].
  - destruct IH as (Before & Full); [intros i e Bound; apply Range; lia|].
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
    + destruct (Range _ _ ltac:(exact (conj Le (Nat.lt_succ_diag_r t))) Action) as (op & -> & Permit & Copy).
      destruct (attached_kernel_frame _ _ _ _ _ _ _ _ Linked (proj2 Step) Full At Copy Permit) as (Frame & After).
      split; [eapply pool_frame_trans; eassumption|exact After].
    + rewrite (proj1 Step). auto.
Qed.
