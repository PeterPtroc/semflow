From Coq Require Import Lia List PArith Relation_Operators ZArith.
From compcert Require Import AST Clight Ctypes Events Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessSequential ProductionClockFrame ProductionExecution
  ProductionSingleRoot ProductionRootKernel ProductionSoloView ProductionSoloExternal ProductionSoloIO ProductionSoloPath.
From SemFlow Require ClightStackInit ProcessLinuxFile ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The tail of main runs either with the original mapping (munmap failed),
   or without it. The two cases have identical private control paths. *)
Definition detached_for (region : option SharedView) := match region with None => true | Some _ => false end.
Definition cleanup_root call ep region st s := launch s = call /\ root_alone call ep st (host_of s) /\
  mapping (host_of s) = region /\ pending_sleeps (runtime s) = PTree.empty _ /\
  root_mapping_detached s = detached_for region /\ input_stream (libc s) = None.

Lemma cleanup_visible call ep region st s actor : cleanup_root call ep region st s ->
  visible_mapping s actor = region.
Proof. intros (_ & _ & Map & _ & View & _). rewrite solo_import; [exact Map|destruct region; [left;exact View|right;exact Map]]. Qed.

Lemma cleanup_ordinary ge source target : ProcessLinuxFile.unchanged_c_steps ge source target ->
  ClightStackInit.ordinary_steps ge source target.
Proof. induction 1 as [|s t u [Move _] Rest IH]; [constructor|eapply Relation_Operators.rt1n_trans; eassumption]. Qed.

Theorem fair_cleanup_path points program call run ep region source target n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  cleanup_root call ep region source (at_state run n) ->
  import_shared region (state_mem source) = Some (state_mem source) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) source target ->
  exists j, (n <= j)%nat /\ cleanup_root call ep region target (at_state run j) /\
    attached_resources (at_state run n) (at_state run j).
Proof.
  intros Link Exec Fair (Launch & Alone & Map & Idle & Mode & Closed) Import Path.
  destruct region as [view|].
  - change (root_mapping_detached (at_state run n) = false) in Mode. assert (At : attached_root call (host_of (at_state run n)) (at_state run n)) by (now constructor).
    destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone
      (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping (host_of (at_state run n))) Path ltac:(rewrite Map; exact Import)))
      as (j & w & _ & Le & [Host Call Pending Attached' In] & Next & Frame & View & _).
    subst w. exists j. exact (conj Le (conj (conj Call (conj Next (conj (eq_trans View Map)
      (conj Pending (conj Attached' In))))) Frame)).
  - set (s := at_state run n) in *.
    assert (At : single_root_at (root_mapping_detached s) (fun _ => True) (active_output s) call ep source s)
      by (constructor; [exact Launch|exact Alone|exact Map|exact Idle|reflexivity|reflexivity|exact I]).
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair (cleanup_ordinary _ _ _ Path) n At)
      as (j & Le & [Call Next View Pending Writer Mode' _] & Frame).
    pose proof Frame as (_ & _ & Lib & _). exists j. split; [exact Le|]. split; [|exact (conj Writer Frame)].
    refine (conj Call (conj Next (conj _ (conj Pending (conj (eq_trans Mode' Mode) _))))).
    + exact View.
    + rewrite Lib. exact Closed.
Qed.

Theorem fair_cleanup_external points program call run ep region ef args ret cc operands k m n :
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> cleanup_root call ep region request (at_state run n) ->
  ~ timed_control request ->
  (forall s, cleanup_root call ep region request s -> attached_resources (at_state run n) s ->
     pid_enabled program (linux points) (root_pid call) s) ->
  exists j reply, (n <= j)%nat /\ cleanup_root call ep region request (at_state run j) /\
    attached_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    external_call (linux points) program (root_pid call) reply (at_state run j) (at_state run (S j)).
Proof.
  intros request Link Exec Fair (Launch & Alone & Map & Idle & Mode & Closed) Untimed Enabled.
  destruct region as [view|].
  - change (root_mapping_detached (at_state run n) = false) in Mode. assert (At : attached_root call (host_of (at_state run n)) (at_state run n)) by (now constructor).
    destruct (fair_solo_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair At Alone)
      as (j & event & Le & Here & Frame & _ & Action & Selected & Move).
    { intro now. apply Enabled; [exact (conj Launch (conj Alone (conj Map (conj Idle (conj Mode Closed)))))|repeat split]. }
    destruct (solo_external_selected _ _ _ _ _ _ _ _ _ Here Alone Untimed Selected Move) as (reply & -> & Ext).
    exists j,reply. refine (conj Le (conj _ (conj Frame (conj Action Ext)))).
    destruct Here as [Host Call Pending Attached' In]. unfold cleanup_root. rewrite Host.
    exact (conj Call (conj Alone (conj Map (conj Pending (conj Attached' In))))).
  - set (s := at_state run n) in *.
    set (Root := single_root_at (root_mapping_detached s) (fun _ => True) (active_output s) call ep request).
    assert (At : Root s) by (constructor; [exact Launch|exact Alone|exact Map|exact Idle|reflexivity|reflexivity|exact I]).
    assert (Phase : forall t, Root t -> single_root_resources s t -> cleanup_root call ep None request t /\ attached_resources s t).
    { intros t [Call Next View Pending Writer Mode' _] Frame. pose proof Frame as (_ & _ & Lib & _).
      split; [|exact (conj Writer Frame)]. refine (conj Call (conj Next (conj _ (conj Pending (conj (eq_trans Mode' Mode) _))))).
      - exact View.
      - rewrite Lib. exact Closed. }
    assert (NoWrite : no_writev_request request).
    { unfold request,no_writev_request. destruct ef; try exact I. intro H. apply Untimed. right. now right. }
    assert (NoKernel : kernel_unsupported (globalenv program) request).
    { split.
      - intros pid p w action next w' Move. apply Untimed. left. exact (ProductionRootKernel.has_kernel_control _ _ _ _ _ _ _ _ Move).
      - intros now req Sleep. apply Untimed. right. unfold request in *. inversion Sleep; subst. now left. }
    destruct (fair_single_root_external_reply_writer _ _ _ _ _ _ _ _ _ _ _ _ n (single_root_resources s)
      Link Exec Fair (or_intror NoWrite) NoKernel (single_root_resources_trans s)
      ltac:(intros t Root' Frame; destruct (Phase _ Root' Frame) as [Here Keep]; exact (Enabled _ Here Keep))
      At ltac:(repeat split)) as (j & reply & Le & Here & Frame & _ & Action & Ext).
    destruct (Phase _ Here Frame) as [Ready Keep]. exists j,reply. exact (conj Le (conj Ready (conj Keep (conj Action Ext)))).
Qed.
