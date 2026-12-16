From Coq Require Import List Classical_Prop.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProcessSleep ProductionExecution
  ProductionPrivateReply ProductionPrivateSchedule.

(* The errno destination is inherited, independently of the current
   instruction. Only three kinds of events need a local write proof. *)
Definition write_site program a s op := match op with
  | ProcessAction who CStep => private_request (globalenv program) a (host_of s) who CStep
  | ProcessAction who (Reaped child raw) => forall p st,
      current_process s who = Some p -> life p = Running st -> private_reply a (Reaped child raw) st
  | LeftSleep who _ => forall req, PTree.get who (pending_sleeps (runtime s)) = Some req -> away a (timespec_address req)
  | _ => True end.

Local Lemma reduction_call transition ge pid p w st op l next :
  reduce transition ge pid p w st op l next -> op <> CStep ->
  exists fd args k m, st = Callstate fd args k m.
Proof. destruct 1; intro Other; try contradiction; do 4 eexists; reflexivity. Qed.

Local Lemma event_call program ext s who op after p st :
  production_step program ext s (KernelEvent (ProcessAction who op)) after -> op <> CStep ->
  current_process s who = Some p -> life p = Running st -> exists fd args k m, st = Callstate fd args k m.
Proof.
  intros Move Other Found Live. inversion Move as [before event next Tick| | |]; subst.
  unfold current_process in Found. cbn [timed_actor] in Tick.
  assert (Table : processes (timed_process_host (runtime_for s (Some who))) = processes (host_of s))
    by (unfold runtime_for; destruct uses_shared_view; reflexivity).
  rewrite <- Table in Found. generalize dependent (runtime_for s (Some who)).
  intros rt Found Tick _. inversion Tick; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule as [w w' self proc orig fresh ev l region Present Active Import Reduction Export]; subst.
  cbn [timed_process_host] in Found. rewrite Found in Present. injection Present as <-.
  rewrite Live in Active. injection Active as <-.
  destruct (reduction_call _ _ _ _ _ _ _ _ _ Reduction Other) as (fd & args & k & mem0 & Call).
  destruct st; cbn [with_mem] in Call; try discriminate Call. do 4 eexists; reflexivity.
Qed.

Theorem write_site_private program ext s op after a :
  production_step program ext s (KernelEvent op) after ->
  (forall who p, current_process s who = Some p -> away a (errno_cell p)) ->
  write_site program a s op -> private_timer program a (runtime s) op.
Proof.
  intros Step Err Site. destruct op as [|who op| |who reason]; try exact I.
  - destruct (classic (op = CStep)) as [->|Other]; [exact Site|].
    intros p st synced Found Live Import next reduced Reduce Active.
    assert (Same : state_mem (with_mem st synced) = synced) by now destruct st.
    rewrite <- Same at 1. eapply private_reduction; [exact Reduce|exact Active| |exact (Err _ _ Found)|].
    + destruct (event_call _ _ _ _ _ _ _ _ Step Other Found Live) as (fd & args & k & m & ->). exact (fun H => H).
    + replace (private_reply a op (with_mem st synced)) with (private_reply a op st) by now destruct st,op.
      destruct op; try exact I; [contradiction Other; reflexivity|exact (Site _ _ Found Live)].
  - intros req p Pending Found. exact (conj (Err _ _ Found) (Site _ Pending)).
Qed.
