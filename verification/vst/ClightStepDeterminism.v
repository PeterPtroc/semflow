From Coq Require Import List Lia.
From compcert Require Import AST Ctypes Clight Cop Events Globalenvs Maps.
From VST.veric Require Import Clight_lemmas.
From SemFlow Require Import ClightLocal ProcessCore ProcessDiagnostics ProcessInput ProcessInputSafety.
From SemFlow Require ConfigEndDiagnostics ConfigGetlineCall ConfigHeap ConfigReadReport ProcessSequential.

Local Lemma function_entry2_fun ge f args m e te m' e' te' m'' :
  function_entry2 ge f args m e te m' -> function_entry2 ge f args m e' te' m'' ->
  (e, te, m') = (e', te', m'').
Proof.
  intros A B. inversion A; inversion B; subst.
  match goal with
  | X : alloc_variables _ _ _ _ _ _, Y : alloc_variables _ _ _ _ _ _ |- _ =>
      pose proof (alloc_variables_fun X Y) as Same; injection Same as -> ->
  end.
  congruence.
Qed.

(* The application supplies the external boundary. The ordinary rules
   inherit deterministic evaluation and allocation from CompCert/VST. *)
Theorem ordinary_step_deterministic ge s a b :
  ordinary_step ge s a -> ordinary_step ge s b -> a = b.
Proof.
  intros First Second.
  destruct First; inversion Second; subst; try solve [reflexivity | contradiction | congruence].
  all: repeat match goal with
    | Either : _ \/ _ |- _ => destruct Either as [Either | Either]; subst; try discriminate
    end.
  all: try solve [reflexivity | congruence | simpl in *; contradiction].
  all: repeat match goal with
    | A : eval_lvalue ?ge ?ve ?te ?m ?expr _ _ _, B : eval_lvalue ?ge ?ve ?te ?m ?expr _ _ _ |- _ =>
        let Eq := fresh "Same" in pose proof (eval_lvalue_fun A B) as Eq; clear B; inversion Eq; clear Eq; subst
    | A : eval_expr ?ge ?ve ?te ?m ?expr _, B : eval_expr ?ge ?ve ?te ?m ?expr _ |- _ =>
        pose proof (eval_expr_fun A B); clear B; subst
    | A : eval_exprlist ?ge ?ve ?te ?m ?expr ?types _, B : eval_exprlist ?ge ?ve ?te ?m ?expr ?types _ |- _ =>
        pose proof (eval_exprlist_fun A B); clear B; subst
    | A : assign_loc ?env ?ty ?m ?loc ?ofs ?bf ?v _, B : assign_loc ?env ?ty ?m ?loc ?ofs ?bf ?v _ |- _ =>
        pose proof (assign_loc_fun A B); clear B; subst
    | A : function_entry2 ?ge ?f ?args ?m _ _ _, B : function_entry2 ?ge ?f ?args ?m _ _ _ |- _ =>
        let Eq := fresh "Same" in pose proof (function_entry2_fun _ _ _ _ _ _ _ _ _ _ A B) as Eq;
        clear B; inversion Eq; clear Eq; subst
    | A : ?observation = Some ?x, B : ?observation = Some ?y |- _ =>
        first [constr_eq x y; fail 1 | assert (x = y) by congruence; clear B; subst]
    | A : fun_case_f _ _ _ = fun_case_f _ _ _ |- _ => inversion A; clear A; subst
    | A : ?observation = fun_case_f _ _ _, B : ?observation = fun_case_f _ _ _ |- _ =>
        rewrite A in B
    end.
  all: try solve [reflexivity | congruence | simpl in *; contradiction].
Qed.

Local Lemma eval_exprlist_arity ge ve te m expressions types values :
  eval_exprlist ge ve te m expressions types values -> length expressions = length types.
Proof. induction 1; simpl; congruence. Qed.

(* Variadic call dispatch and external replies are disjoint from each
   enabled ordinary step at the same process control state. *)
Theorem ordinary_reduction_forced ge pid p w s t event lifetime w' :
  ordinary_step ge s t -> reduce ordinary_step ge pid p w s event lifetime w' ->
  event = CStep /\ lifetime = Running t /\ w' = w.
Proof.
  intros Ordinary Reduction. pose proof (ordinary_step_has_local_source _ _ _ Ordinary) as IsLocal.
  inversion Reduction; subst; try solve [cbn [syscall ProcessCore.local_c_state ClightLocal.local_c_state] in IsLocal; contradiction].
  - assert (t = s') by (eapply ordinary_step_deterministic; eassumption). now subst t.
  - inversion Ordinary; subst;
      try solve [match goal with H : _ \/ _ |- _ => destruct H; discriminate end].
    match goal with
    | AR : eval_exprlist _ _ _ _ ?xs ?params _, VS : (length ?fixed < length ?xs)%nat,
      A : classify_fun _ = fun_case_f ?fixed _ _, B : classify_fun _ = fun_case_f ?params _ _ |- _ =>
        let Size := fresh "Arity" in
        pose proof (eval_exprlist_arity _ _ _ _ _ _ _ AR) as Size;
        rewrite A in B; inversion B; subst; lia
    end.

Qed.

(* The existence direction is ProcessSequential.ordinary_view_step_schedules.
   Once the synchronized ordinary step is enabled, the chosen process cannot
   take an external reply or a variadic dispatch instead of it. *)
Theorem ordinary_view_schedule_forced ge w pid p s v event after :
  PTree.get pid (processes w) = Some p -> life p = Running s ->
  ProcessSequential.ordinary_view_step ge (s, mapping w) E0 v ->
  schedule ordinary_step ge w pid event after ->
  event = CStep /\ after = ProcessSequential.install_view w pid p v.
Proof.
  intros At Live Candidate ScheduledStep.
  inversion Candidate as [s0 t region region' dry Imported' Ordinary Exported']; subst.
  inversion ScheduledStep as [host changed who proc state synchronized op lifetime out Current RunningState Imported Reduced Exported]; subst.
  assert (proc = p) as -> by congruence.
  assert (state = s) as -> by congruence.
  assert (synchronized = dry) as -> by congruence.
  destruct (ordinary_reduction_forced _ _ _ _ _ _ _ _ _ Ordinary Reduced) as (-> & -> & <-).
  cbn [reconcile] in Exported. assert (out = region') as -> by congruence.
  split; reflexivity.
Qed.

Theorem unmapped_ordinary_schedule_forced ge w pid p s t event after :
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
  ordinary_step ge s t -> schedule ordinary_step ge w pid event after ->
  event = CStep /\ after = update_life w pid p (Running t).
Proof.
  intros Map At Live Ordinary ScheduledStep.
  assert (Candidate : ProcessSequential.ordinary_view_step ge (s, mapping w) E0 (t, None)).
  { rewrite Map. apply ProcessSequential.OrdinaryViewStep with (synchronized := state_mem s).
    - reflexivity.
    - replace (with_mem s (state_mem s)) with s by now destruct s. exact Ordinary.
    - reflexivity. }
  destruct (ordinary_view_schedule_forced _ _ _ _ _ _ _ _ At Live Candidate ScheduledStep) as (-> & ->).
  split; [reflexivity |]. destruct w; cbn in Map; now subst.
Qed.

Local Lemma memory_call_is_external p kind pending returned :
  input_memory_call p kind pending returned -> ~ ClightLocal.local_c_state pending.
Proof. destruct kind; cbn [input_memory_call]; inversion 1; exact (fun Unreachable => Unreachable). Qed.

(* Restrict a scheduled event to its selected process. An enabled ordinary
   reader step determines that process's next state and preserves the FILE
   and stderr states. *)
Theorem ordinary_input_step_forced ge w log pid p f state ids s t event after :
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
  ordinary_step ge s t -> input_event_pid event = pid ->
  input_step ge (input_host (diagnostic_host w log) pid f state ids) event after ->
  event = InputDiagnostic (DiagnosticCore pid CStep) /\
  after = replace_input_life w log pid p f state ids t.
Proof.
  intros Map At Live Ordinary Who Step.
  pose proof (ordinary_step_has_local_source _ _ _ Ordinary) as IsLocal.
  revert Who.
  inversion Step as
    [h h' owner fp input allocations action Diagnostic
    |host log' owner fp input proc line cap before k m old reply status buffer state' current returned others
      Unmapped Current Pending Size Called
    |host log' owner fp input proc indicator k m allocations Unmapped Current Pending
    |host log' owner fp input proc kind pending returned allocations allocations' Unmapped Current Pending Called Ledger]; subst; intro Who.
  - revert Who.
    inversion Diagnostic as
      [wk wk' diagnostic caller op Scheduled
      |wk diagnostic proc fmt number ptr k m returned emitted Unmapped Current pending Pending Called
      |wk diagnostic proc kind ptr k m returned attempt emitted Unmapped Current pending Pending Called]; subst; intro Who.
    + cbn [input_event_pid] in Who. subst caller.
      destruct (unmapped_ordinary_schedule_forced _ _ _ _ _ _ _ _ Map At Live Ordinary Scheduled) as (-> & ->).
      now split.
    + cbn [input_event_pid] in Who. rewrite <- Who in At.
      change (PTree.get (stderr_owner log) (processes w) = Some proc) in Current.
      rewrite At in Current. injection Current as <-. unfold pending in Pending.
      rewrite Live in Pending. injection Pending as ->. contradiction.
    + cbn [input_event_pid] in Who. rewrite <- Who in At.
      rewrite At in Current. injection Current as <-. unfold pending in Pending.
      rewrite Live in Pending. injection Pending as ->. destruct kind; contradiction.
  - rewrite At in Current. injection Current as <-. rewrite Live in Pending. injection Pending as ->. contradiction.
  - rewrite At in Current. injection Current as <-. rewrite Live in Pending. injection Pending as ->. contradiction.
  - rewrite At in Current. injection Current as <-. rewrite Live in Pending. injection Pending as ->.
    exfalso. apply (memory_call_is_external _ _ _ _ Called), IsLocal.
Qed.
