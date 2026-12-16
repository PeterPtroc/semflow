From Coq Require Import Lia.
From compcert Require Import Clight.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionOrdinary ProductionParent ProductionPrivateSteps ProductionRootSpan.
From SemFlow Require ClightLocal ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* A private call may be followed up to an observed worker exit, or for
   as long as needed by a fairly scheduled main process. *)
Definition private_progress program ext run pid parent (cut : nat -> Prop) :=
  forall n ep b base c Q, cut n -> at_control pid parent ep b base c (at_state run n) ->
    source_frame program pid (at_control pid parent ep b base c) ->
    private_step program ext pid (at_control pid parent ep b base c) Q ->
    exists j, n <= j /\ cut (S j) /\ private_span run pid n (S j) /\ Q (at_state run (S j)).

Lemma deadline_private_progress points program call run pid parent stop :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  private_deadline run pid stop -> private_progress program (linux points) run pid parent (fun t => t <= stop).
Proof.
  intros Linked Exec Healthy End n ep b base c Q Time Start Cert Contract.
  destruct (deadline_private_step _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start Cert Contract)
    as (j & [Later Limit] & Result). exists j. exact (conj Later (conj Limit Result)).
Qed.

Lemma worker_private_progress points program call run pid parent stop :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ ProductionWorkerBase.running_at pid (at_state run stop) ->
  private_progress program (linux points) run pid parent (fun t => t <= stop).
Proof.
  intros L E H D. exact (deadline_private_progress _ _ _ _ _ _ _ L E H (or_introl D)).
Qed.

Lemma framed_root_private_step points program call run n ep b base c Q F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  at_control pid None ep b base c (at_state run n) ->
  source_frame program pid (at_control pid None ep b base c) -> private_step program (linux points) pid (at_control pid None ep b base c) Q ->
  exists j, n <= j /\ private_span run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Inv Start Cert Contract.
  assert (Ready : forall s, at_control pid None ep b base c s -> ~ returned call s /\ pid_enabled program (linux points) pid s).
  { intros s Here. destruct (Contract _ Here) as (p & st & next & Found & Live & Idle & Move & _). split.
    - intros (status & pr & m & Present & _ & Return). unfold pid in Found. assert (pr = p) as -> by congruence.
      assert (st = Returnstate (Values.Vint status) Kstop m) as -> by congruence.
      inversion Move; subst. match goal with H : ClightLocal.ordinary_step _ _ _ |- _ => inversion H end.
    - eexists _, _. split; [|exact (ordinary_view_enables_production _ _ _ _ _ _ _ _ Linked Found Live Idle Move)].
      reflexivity. }
  destruct (first_fair_selection _ _ _ _ _ pid _ Exec Fair Start Ready (at_control_peer points program _ _ _ _ _ _))
    as (j & event & Time & Wait & Here & Act & Sel & Step).
  destruct (Contract _ Here) as (p & st & next & Found & Live & Idle & Move & Post).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j,event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Sel Clean) as (-> & After).
  assert (Kept : forall t, n <= t <= j -> F (at_state run t)).
  { intros t T. destruct (prefix_selection _ _ _ _ n t pid F Exec (proj1 T) Inv
      (fun s e s' H M A => Stable s e s' H M (or_introl A))) as [(_ & Frame)|(u & e & U & _ & _ & A & S & _)];
      [exact Frame|contradiction (Wait u e ltac:(lia) A S)]. }
  exists j. refine (conj Time (conj (span_tick _ _ _ _ Wait Act (contract_ticket _ _ _ _ _ _ Linked Cert (private_step_local _ _ _ _ _ Contract) Here) _) (conj Act (conj
    (Stable _ _ _ (Kept j ltac:(lia)) Step (or_intror eq_refl)) _)))); rewrite After; [|exact Post].
  destruct Here as (old & bytes & archived & _ & _ & View & _). rewrite View. apply resumed_visible.
  unfold visible_mapping in View. destruct uses_shared_view; [reflexivity|discriminate View].
Qed.

Lemma root_private_progress points program call run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  private_progress program (linux points) run (root_pid call) None (fun _ => True).
Proof.
  intros Linked Exec Fair Healthy n ep b base c Q _ Start Cert Contract.
  destruct (framed_root_private_step _ _ _ _ n ep b base c Q (fun _ => True) Linked Exec Fair Healthy
    (fun _ _ _ _ _ _ => I) I Start Cert Contract) as (j & Time & Span & _ & _ & Next).
  exists j. exact (conj Time (conj I (conj Span Next))).
Qed.

Theorem progress_guarded_path program ext run pid parent cut n ep b base c d G :
  private_progress program ext run pid parent cut -> cut n -> refresh_guard b base G ->
  guarded_path (globalenv program) G c d -> at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u /\ cut u /\ private_span run pid n u /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Progress Time Guard Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start.
  - exists n. split; [lia|]. split; [exact Time|]. split; [intros j e B; lia|exact Start].
  - destruct (Progress _ _ _ _ _ _ Time Start (guarded_source _ _ _ _ _ _ _ _ G Guard Step) (guarded_private_step _ _ _ _ _ _ _ _ _ G Guard Step))
      as (j & Later & Limit & L & Next).
    destruct (IH (S j) Limit Next) as (t & T & Bound & R & At). exists t. split; [lia|].
    exact (conj Bound (conj (span_join _ _ _ _ _ L R) At)).
Qed.

Theorem progress_path program ext run pid parent cut n ep b base c d :
  private_progress program ext run pid parent cut -> cut n -> control_path (globalenv program) c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u /\ cut u /\ private_span run pid n u /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Progress Time Path. exact (progress_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True)
    Progress Time (fun _ _ _ => I) (control_path_guard _ _ _ _ Path)).
Qed.
