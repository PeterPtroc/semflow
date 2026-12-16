From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSequential ProcessSleep ProductionCommitSpan ProductionPrivateSteps ProductionControl ProductionExecution
  ProductionIntervalPool ProductionOrdinary ProductionParent ProductionPoolFrame ProductionPublicImage ProductionRoleEntry
  ProductionWorkerBound ProductionWorkerRole SharedProjection.
From SemFlow Require Buffer ClightLocal ProductionComposition ProductionDiagnostics ProgramLink WorkerClight WorkerGet.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* Invert only the function entry rule. The slot is identified by the
   actual environment, independently of the juicy witness chosen later. *)
Lemma consumer_allocation ge f args k m x te after :
  fn_vars f = [(WorkerClight._task, Buffer.t_task)] ->
  ClightLocal.ordinary_step ge (Callstate (Ctypes.Internal f) args k m)
    (State f (fn_body f) k (consumer_env x) te after) ->
  ~ Mem.valid_block m x.
Proof.
  intros Vars Step. inversion Step; subst.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inversion H; subst end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    rewrite Vars in H;
    inversion H; subst end.
  match goal with H : alloc_variables _ _ _ [] _ _ |- _ => inversion H; subst end.
  eapply Mem.fresh_block_alloc; eassumption.
Qed.

(* Reimport the old snapshot to test block validity. The actual backing
   may be in the middle of a peer's sequence of stores. *)
Lemma consumer_snapshot_private ge j b bytes target common s pid parent ep source k rb cfg i ms next view x after :
  running_views_project j (host_of s) (shared_view b bytes) target common ->
  current_process s pid = Some (process parent ep (Running (at_role_call k rb cfg i ms pid false source))) ->
  ordinary_view_step ge (at_role_call k rb cfg i ms pid false source, visible_mapping s (Some pid)) E0 (next, view) ->
  next = role_entry k rb cfg i ms pid (Some x) after -> j pid x = None.
Proof.
  intros Images Found Step ->.
  destruct (Images pid _ _ Found eq_refl) as (_ & m & Import & Inj).
  inversion Step as [src dst v v' synced Sync Move Export]; subst.
  change (import_shared (backing b bytes) source = Some m) in Import.
  assert (Fresh : ~ Mem.valid_block synced x) by (eapply consumer_allocation; [|exact Move]; reflexivity).
  eapply Mem.mi_freeblocks; [exact Inj|]. unfold Mem.valid_block in *.
  rewrite (Mem.nextblock_storebytes _ _ _ _ _ Import).
  change (import_shared (visible_mapping s (Some pid)) source = Some synced) in Sync.
  destruct (visible_mapping s (Some pid)) as [v|]; [now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Sync) in Fresh|].
  injection Sync as <-. exact Fresh.
Qed.

Lemma consumer_view_private ge j b bytes target common s pid parent ep source k rb cfg i ms next view x after :
  projected_state j b bytes target common s ->
  current_process s pid = Some (process parent ep (Running (at_role_call k rb cfg i ms pid false source))) ->
  ordinary_view_step ge (at_role_call k rb cfg i ms pid false source, visible_mapping s (Some pid)) E0 (next, view) ->
  next = role_entry k rb cfg i ms pid (Some x) after -> j pid x = None.
Proof. intros (_ & _ & _ & Images). now apply consumer_snapshot_private with (bytes := bytes) (b := b) (target := target) (common := common). Qed.

Definition private_slot s pid b x := forall j bytes target common,
  running_views_project j (host_of s) (shared_view b bytes) target common -> j pid x = None.

Theorem public_slot_private points program call run start t b cfg tasks bytes common pid x :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (start <= t)%nat ->
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run start) ->
  public_interval program b cfg tasks run start t -> private_slot (at_state run t) pid b x ->
  public_pool program b cfg tasks pid x = None.
Proof.
  intros Linked Exec Bound State Interval Slot.
  assert (At : forall p, public_pool program b cfg tasks p b <> None)
    by (intro p; unfold public_pool; rewrite public_backing; discriminate).
  destruct (projected_interval _ _ _ _ _ _ _ _ _ _ _ Linked Exec Bound At State (public_projection _ _ _ _ _ _ _ Interval))
    as (Frame & _).
  exact (Slot _ _ _ _ (pool_frame_projects _ _ _ _ _ _ _ (proj2 (proj2 (proj2 State))) Frame)).
Qed.

Theorem deadline_consumer_allocation points program call run n stop pid parent ep b base k rb cfg i ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid false) (at_state run n) ->
  exists t x, (n <= t < stop)%nat /\ (S t <= stop)%nat /\ x <> b /\ private_slot (at_state run t) pid b x /\
    no_commit run pid n (S t) /\ action_at run t = Some (KernelEvent (ProcessAction pid CStep)) /\
    owned_control pid parent ep b (m_dry base) (role_entry k rb cfg i ms pid (Some x))
      (role_frame P (Some x)) (at_state run (S t)).
Proof.
  intros Linked Exec Healthy Time End Live Private Own At.
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End At (at_control_peer points program _ _ _ _ _ _)
    ltac:(intros s H; eapply control_running; exact H)) as (t & event & Bound & Wait & Here & Act & Selected & Step & Limit).
  destruct (role_entry_contract program (linux points) pid parent ep b base k rb cfg i ms false P Linked Live Private Own _ Here)
    as (p & source & next & view & Found & Run & Idle & Move & [x|] & Kind & Post); [|discriminate Kind].
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists t, event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Run Idle Move Step Selected Clean) as (-> & After).
  assert (Cert : source_frame program pid (at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid false))).
  { apply edit_source. intros m fresh a H Bad. exact Bad. }
  specialize (Limit (contract_ticket _ _ _ _ _ _ Linked Cert (role_entry_contract program (linux points) pid parent ep b base k rb cfg i ms false P Linked Live Private Own) Here)).
  exists t, x. split; [lia|]. split; [lia|]. split; [exact (proj2 Kind)|].
  split; [|split; [exact (quiet_selected _ _ _ _ _ Wait Act ltac:(intros batch Eq; discriminate Eq))|rewrite After; now split]].
  destruct Here as (old & current & raw & Source & _). rewrite Found in Source. injection Source as ->.
  cbn [life] in Run. injection Run as <-.
  destruct Post as (stack & (prev & now & dst & Next & _) & _). rewrite ordinary_resume_process in Next.
  assert (Eq : next = role_entry k rb cfg i ms pid (Some x) dst) by (injection Next; auto).
  intros j bytes target common State. eapply consumer_snapshot_private; [exact State|exact Found|exact Move|exact Eq].
Qed.

Theorem bounded_consumer_allocation points program call run n stop pid parent ep b base k rb cfg i ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid false) (at_state run n) ->
  exists t x, (n <= t < stop)%nat /\ (S t < stop)%nat /\ x <> b /\ private_slot (at_state run t) pid b x /\
    no_commit run pid n (S t) /\ action_at run t = Some (KernelEvent (ProcessAction pid CStep)) /\
    owned_control pid parent ep b (m_dry base) (role_entry k rb cfg i ms pid (Some x))
      (role_frame P (Some x)) (at_state run (S t)).
Proof. 
  intros L E H T D V P0 O A.
  destruct (deadline_consumer_allocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V P0 O A)
    as (t & x & B & Bound & Post).
  assert (S t <> stop).
  { intro Eq. subst stop. apply D. destruct Post as (_ & _ & _ & _ & stack & Next & _). eapply control_running; exact Next. }
  exists t,x. split; [exact B|]. split; [lia|exact Post].
 Qed.
