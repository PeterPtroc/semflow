From Coq Require Import Arith Lia List.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionAttachedPool ProductionCFrame
  ProductionCollectLoop ProductionExecution ProductionFairCollection ProductionMainDestroy ProductionMainReturn
  ProductionMonitor ProductionMutexInterval ProductionMutexSchedule ProductionNormalOutput ProductionPrivateSteps
  ProductionReplayAction ProductionReplayFamily ProductionReplayFinish ProductionReplayPeer ProductionRootKernel
  ProductionSafetyBridge ProductionTimedFrame.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionResults ProgramLink.
Local Open Scope nat_scope.

(* Look ahead only to this incarnation's next action. When there is no
   selection, the entry must be the sole surviving root at the boundary. *)
Lemma client_progress program call run start last b n sid ep src :
  ProgramLink.linked = Some program -> execution program linux call run ->
  client_interval program b run start last -> attached_backing (at_state run start) b n ->
  live_mutex (host_of (at_state run start)) sid None ->
  root_alone call ep src (host_of (at_state run last)) -> can_replay (at_state run last) (root_pid call) ->
  (forall j, start <= j <= last -> forall pid, aligned_errno (at_state run j) pid) ->
  forall i, start <= i < last -> forall pid p st, current_process (at_state run i) pid = Some p -> life p = Running st ->
  pid_enabled program linux pid (at_state run i) \/ kernel_waiting (at_state run i) pid p st.
Proof.
  intros Link Exec Client Back Live Alone End Aligned i [Lower Upper] pid p st Found Run.
  pose proof (attached_interval_backing points program call run start i b n Exec Lower Back
    ltac:(intros t e Range A; destruct (Client t e ltac:(lia) A) as (x & -> & _); now exists x)) as BackI.
  destruct (unselected_archive points program call run i pid p st b n Found Run BackI Exec) as (P & Init & Peer & Context).
  destruct (prefix_selection program linux call run i last pid P Exec (Nat.lt_le_incl _ _ Upper) Init Peer)
    as [(_ & Final)|(j & event & Time & Wait & Ready & Act & Actor & _)].
  - specialize (Context _ Final). rewrite (proj1 Context) in Found.
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as [-> _].
    left. exact (End program linux _ Link Context).
  - destruct (Client j event ltac:(lia) Act) as (op & -> & _).
    destruct (interval_live_mutex points program call run start i b sid None Exec Lower Live
      ltac:(intros k e Range; apply Client; lia)) as (owner & LiveI & _).
    exact (next_action_safe points program call run i j pid p st b n sid owner op Link Exec (proj1 Time) BackI LiveI
      ltac:(intros k e Range; apply Client; lia) Wait Found Run (Context _ Ready) (Aligned j ltac:(lia) pid) Act Actor).
Qed.

Theorem concurrent_safety program call conf records run start last f :
  ProgramLink.linked = Some program -> execution program linux call run -> ProductionComposition.fault_free run ->
  run_history program call conf records run start last f ->
  forall i, start <= i < last -> state_safe program linux call (at_state run i).
Proof.
  intros Link Exec Healthy History i Time.
  destruct History as (c & finish & n & sid & actors & tasks & ids & order & final & mark & release & st & picked &
    na & nb & live & k & Launch & Origin & Done & Alone & _ & _ & _ & (_ & Public & _) & _).
  destruct (main_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as
    (le & regs & fd & _ & _ & _ & _ & _ & _ & _ & _ & (Distinct & _) & _).
  pose proof (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
    (execution_reaches_states _ _ _ _ Exec i)) as Image.
  pose proof (family_safety points program call run conf records c start finish n sid actors tasks ids last st
    Link Exec Healthy Launch (proj1 Origin) (proj1 Public) Alone ltac:(lia)) as Family.
  split; [exact (proj2 (proj2 Image) Distinct)|]. split; [exact (proj1 (Family i ltac:(lia)))|].
  assert (Live : live_mutex (host_of (at_state run start)) sid None).
  { split; [exact (proj1 (proj2 (proj2 (proj1 Origin))))|intros who E; discriminate E]. }
  intros pid p src Found Run. right.
  exact (client_progress _ _ _ _ _ _ _ _ _ _ Link Exec (proj1 Public) (proj1 (proj1 Origin)) Live Alone
    (collection_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done) (fun j T => proj2 (Family j T)) i Time pid p src Found Run).
Qed.

Theorem linux_total_correctness : ProductionComposition.semflow_total_correctness linux.
Proof.
  intros program call conf records run Linked Valid Exec Allowed Healthy.
  destruct (fair_main_success points _ _ _ _ _ Linked Exec Allowed Valid Healthy) as
    (start & last & f & u & j & h & t & Clean & Time & Early & Later & Remove & _ & _ & Return & Empty & In &
      (History & Shape) & Normal & Disk).
  split.
  - eapply safety_bridge with (u := u) (finish := t); [exact Exec|exact Time|lia|lia|exact Remove|exact Clean|exact History| |].
    + exists Int.zero. exact Return.
    + exact (concurrent_safety _ _ _ _ _ _ _ _ Linked Exec Healthy History).
  - pose proof (complete_timeline program call conf records run start last f u t Linked Exec Valid Healthy
      Time ltac:(lia) Remove Clean History Normal) as Timeline.
    exists t. split; [exact Return|]. split; [|exact Empty].
    apply ProductionResults.history_output; [exact Valid|now rewrite Timeline|exact In|now rewrite Timeline].
Qed.
