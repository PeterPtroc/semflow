From Coq Require Import Lia List ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionDecodeTasks ProductionExecution ProductionPrivateReply
  ProductionPrivateSchedule ProductionPublicImage ProductionPublicRows ProductionTaskImage ProductionWorkerDispatch.
From SemFlow Require ConfigActors Input ConfigLibc ConfigOwned ConfigTask MmapGuard ProductionDiagnostics ProgramLink.
#[local] Existing Instance ConfigTask.entry_default.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Definition readable_process w who cfg actors tasks conf := forall p st,
  PTree.get who (processes w) = Some p -> life p = Running st -> config_reads (state_mem st) cfg actors tasks conf.
Definition inputs_private b cfg tasks := cfg <> b /\ forall a,
  In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b.

Lemma reads_preserved program b cfg actors tasks conf m next : inputs_private b cfg tasks ->
  config_reads m cfg actors tasks conf ->
  (forall a, In a (public_reads program cfg tasks) -> a <> b -> keeps_block a m next) ->
  config_reads next cfg actors tasks conf.
Proof.
  intros [Cfg Apart] [Actors Cells] Frame. pose proof (Frame cfg (or_introl eq_refl) Cfg) as Fixed. split.
  - intros i Index. destruct (Actors i Index) as (Clear & Length & Read).
    split; [exact Clear|]. split; [exact Length|]. eapply Mem.loadbytes_unchanged_on; [exact Fixed| |exact Read]. reflexivity.
  - intros j J. destruct (Cells j J) as ((Clear & Length & Read) & Pointer & Data).
    pose proof (Znth_In _ _ J) as Member. set (a := ConfigOwned.id_block (ConfigTask.entry_location (Znth j tasks))).
    assert (Id : keeps_block a m next).
    { apply Frame; [apply public_member; right; right; exists (Znth j tasks); now split|].
      apply Apart. unfold ConfigTask.known_allocations. now apply in_map. }
    split; [split; [exact Clear|]; split; [exact Length|]; eapply Mem.loadbytes_unchanged_on; [exact Id| |exact Read]; reflexivity|].
    split; [eapply Mem.load_unchanged_on; [exact Fixed| |exact Pointer]; reflexivity|].
    intros job Match. eapply keep_task_image; [exact Fixed| |exact (Data _ Match)]. reflexivity.
Qed.

Lemma imported_reads (program : Clight.program) b cfg actors tasks conf bytes m next : inputs_private b cfg tasks ->
  config_reads m cfg actors tasks conf -> import_shared (Some (shared_view b bytes)) m = Some next ->
  config_reads next cfg actors tasks conf.
Proof.
  intros Private Reads Load. eapply reads_preserved with (program := program); [exact Private|exact Reads|].
  intros a InSet Apart. eapply Mem.storebytes_unchanged_on; [exact Load|]. intros z Range Eq. apply Apart. symmetry. exact Eq.
Qed.

Section Step.
Context (program : Clight.program) (b cfg : block) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (conf : Input.Configuration).
Hypothesis Private : inputs_private b cfg tasks.

Local Lemma schedule_reads bytes w pid op after who :
  schedule MmapGuard.linux_step (globalenv program) w pid op after -> mapping w = Some (shared_view b bytes) ->
  (forall a, In a (public_reads program cfg tasks) -> a <> b -> private_request (globalenv program) a w pid op) ->
  op <> Forked who -> readable_process w who cfg actors tasks conf -> readable_process after who cfg actors tasks conf.
Proof.
  intros Schedule Map Permit NotFork Reads p st Found Alive.
  destruct Schedule as [w reduced self proc old synced op result region Here Live Import Reduce Export].
  cbn [update_life replace_processes processes] in Found. destruct (Pos.eq_dec who self) as [->|Other].
  - rewrite PTree.gss in Found. injection Found as <-. cbn [life] in Alive. subst result.
    eapply reads_preserved with (program := program) (m := synced); [exact Private| |].
    + rewrite Map in Import. exact (imported_reads program _ _ _ _ _ _ _ _ Private (Reads _ _ Here Live) Import).
    + intros a Member Ne. exact (Permit a Member Ne proc old synced Here Live Import st reduced Reduce ltac:(congruence)).
  - rewrite PTree.gso in Found by exact Other. inversion Reduce; subst; try solve [exact (Reads _ _ Found Alive)].
    + cbn [after_fork processes] in Found. rewrite PTree.gso in Found by congruence. exact (Reads _ _ Found Alive).
    + cbn [after_reap replace_processes processes] in Found. destruct (Pos.eq_dec who child) as [->|Away].
      * rewrite PTree.grs in Found. discriminate Found.
      * rewrite PTree.gro in Found by exact Away. exact (Reads _ _ Found Alive).
Qed.

Lemma timer_reads bytes rt op after who : ProgramLink.linked = Some program ->
  timed_step MmapGuard.linux_step rt op after -> mapping (timed_process_host rt) = Some (shared_view b bytes) ->
  (forall a, In a (public_reads program cfg tasks) -> a <> b -> private_timer program a rt op) ->
  (forall pid, op <> ProcessAction pid (Forked who)) -> readable_process (timed_process_host rt) who cfg actors tasks conf ->
  readable_process (timed_process_host after) who cfg actors tasks conf.
Proof.
  intros Linked Step. destruct Step as [m now requests future Later
    |m now requests prod pid next Idle (prog & Link & Schedule)
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    cbn [timed_process_host]; intros Map Permit Other Reads; try exact Reads.
  - assert (prog = program) as -> by congruence. eapply schedule_reads; [exact Schedule|exact Map|exact Permit| |exact Reads].
    intro Eq. apply (Other pid). now rewrite Eq.
  - intros q st Found Live. cbn [update_life replace_processes processes] in Found.
    destruct (Pos.eq_dec who pid) as [->|Ne].
    + rewrite PTree.gss in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
      eapply reads_preserved with (program := program) (m := memory); [exact Private| |].
      * rewrite Map in Import. exact (imported_reads program _ _ _ _ _ _ _ _ Private (Reads _ _ Lookup Active) Import).
      * intros a Member Ne. destruct (Permit a Member Ne req p Waiting Lookup) as [Err Addr].
        exact (private_wake _ _ _ _ _ _ _ Wake Err Addr).
    + rewrite PTree.gso in Found by exact Ne. exact (Reads _ _ Found Live).
Qed.
End Step.
