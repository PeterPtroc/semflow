From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAdmission ProductionCleanupPaths ProductionCollectLoop
  ProductionDenseRows ProductionExecution ProductionFairCollection ProductionMainRemove ProductionMainReturn
  ProductionOutputReady ProductionPoolPath ProductionRootKernel ProductionSoloPath ProductionSpawn ProductionTimeline.
From SemFlow Require Input MainCleanupEntry Observation ProductionComposition ProductionDiagnostics ProgramLink
  SharedInit TraceRecordProof.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Definition cleanup_span points call run last u s :=
  (exists t, last < t <= u /\
    (ProductionAfterChildren.respects_view points -> timeline (at_state run t) = timeline (at_state run last)) /\
    acquired_resources (at_state run t) = acquired_resources (at_state run last) /\
    adjustments (host_of (at_state run t)) = adjustments (host_of (at_state run last)) /\
    root_moves call run t u) /\
  (exists ep st, root_alone call ep st (host_of (at_state run (S u)))) /\
  semaphore_set (host_of (at_state run (S u))) = None /\
  acquired_resources s = acquired_resources (at_state run (S u)).

Local Lemma advance_cleanup points call run last u s after :
  cleanup_span points call run last u s -> acquired_resources after = acquired_resources s ->
  cleanup_span points call run last u after.
Proof. intros (A & B & C & Ledger) Same. exact (conj A (conj B (conj C (eq_trans Same Ledger)))). Qed.

Theorem fair_main_trace points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f i le regs fd u j jm bytes,
    let s := at_state run j in let w := host_of s in let b := shared_addr c in let m := m_dry jm in
    cleanup_span points call run last u s /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    ProductionPublicText.input_separation program (config_addr c) tasks (collector_errno c) /\
    start <= last /\ last < u < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) /\
    attached_root call w s /\ root_alone call (collector_errno c) (trace_call c le regs conf sid fd m) w /\
    output_ready call fd tasks s /\ semaphore_set w = None /\ adjustments w = PTree.empty _ /\
    main_owned c sid conf actors tasks jm /\ mapping w = Some (shared_view b bytes) /\
    Z.of_nat (length bytes) = SharedInit.shared_size /\ import_shared (mapping w) m = Some m /\
    Mem.range_perm m b 0 SharedInit.shared_size Cur Freeable /\
    Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i) /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records (interval f start last)) /\
    Observation.normal_timeline conf records (interval f start last) /\
    row_table program conf b (config_addr c) actors tasks ids (mapping w) i (interval f start last).
Proof.
  intros Linked Exec Allowed Valid Healthy. pose proof (proj1 Allowed) as Fair.
  destruct (fair_main_return _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & i & le & regs & fd & t & st & values & na & nb & live &
      Quiet & Ledger & Adjust & Launch & Apart & Times & Caller & Sid & Root & Alone & Output & SetAt & Free & (bytes & Map & Size) & Rights & Return & Shape & Normal & Rows).
  destruct (refresh_main _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Root Alone Return)
    as (archived & jm & Original & Import & Sync & Frame).
  assert (Full : Mem.range_perm (m_dry jm) (shared_addr c) 0 SharedInit.shared_size Cur Freeable).
  { unfold root_alone in Original. rewrite Map in Import. rewrite <- Size in Rights |- *.
    apply (proj2 (ProductionBackingStep.imported_backing _ _ _ _ Import
      (Rights (root_pid call) (process None (collector_errno c) (Running
        (Returnstate (Vint Int.zero) (caller c) archived))) _ ltac:(rewrite Original, PTree.gss; reflexivity) eq_refl))). }
  destruct (cleanup_paths _ _ _ _ _ _ _ _ _ _ Linked Caller Sid Frame) as (Pre & Post).
  destruct (fair_solo_unchanged _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Root Original Import Pre ltac:(intro E; discriminate E))
    as (p & before & Before & Ready & AtRequest & Request & Keep & Same & Sem & _).
  destruct (fair_remove_set _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy AtRequest Request
    ltac:(rewrite Same; exact Sync) (eq_trans Sem SetAt) (attached_ready _ _ _ _ _ Keep Output))
    as (u & reply & Until & Later & Event & AtReply & Only & ReadyOut & Backing & Empty & Undo).
  rewrite Same in Backing.
  destruct (fair_solo_unchanged _ _ _ _ _ _ (m_dry jm) _ _ _ Linked Exec Fair AtReply Only
    ltac:(rewrite Backing; exact Sync) Post ltac:(intro E; discriminate E))
    as (j & after & _ & Next & AtTrace & Write & Final & View & Cleared & Reset).
  rewrite Backing in View. pose proof (attached_host _ _ _ AtTrace) as Host.
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,i,le,regs,fd,u,j,jm,bytes. cbn zeta. rewrite Host.
  split.
  { split.
    - exists t. split; [lia|]. refine (conj Quiet (conj Ledger (conj Adjust _))).
      intros z Time. destruct (Nat.lt_ge_cases z p); [apply Before|apply Until]; lia.
    - rewrite (attached_host _ _ _ AtReply). split; [eexists _,_; exact Only|].
      split; [exact Empty|]. destruct Final as (_ & _ & _ & _ & Acq & _). exact Acq. }
  split; [exact Launch|]. refine (conj Apart (conj (proj1 Times) (conj _ (conj Caller (conj Sid (conj Event (conj AtTrace (conj Write
    (conj (attached_ready _ _ _ _ _ Final ReadyOut) (conj (eq_trans Cleared Empty) (conj (eq_trans Reset Undo)
      (conj Frame (conj (eq_trans View Map) (conj Size (conj _ (conj Full (conj _ (conj Shape (conj Normal _))))))))))))))))))).
  - lia.
  - now rewrite View.
  - destruct Free as (cells & raw & m & v & Image & From & _ & Count & _).
    rewrite Map in Image, Sync. injection Image as <-.
    eapply peer_load; [exact From|exact Sync|lia|rewrite Size; vm_compute; intro E; discriminate E|exact Count].
  - now rewrite View.
Qed.
