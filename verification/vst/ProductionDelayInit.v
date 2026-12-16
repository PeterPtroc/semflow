From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProductionControl ProductionDelayMemory
  ProductionDelayStack ProductionExecution ProductionParent ProductionWorkerBound ProductionWorkerDispatch WorkerClight.
From SemFlow Require ClightLocal ProcessPrivateStore ProductionComposition ProductionDiagnostics ProgramLink
  TraceRecordWrite WorkerDelay WorkerEntry.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation word := WorkerEntry.vint.

Definition seconds ms := ms / 1000.
Definition nanos ms := ms mod 1000 * 1000000.
Definition delay_lhs (second : bool) := Efield (Evar _remaining WorkerDelay.t_timespec)
  (if second then _tv_nsec else _tv_sec) tlong.
Definition delay_rhs (second : bool) :=
  let part := Ebinop (if second then Omod else Odiv) (Etempvar _ms tint) (Econst_int (Int.repr 1000) tint) tint in
  if second then Ebinop Omul part (Econst_long (Int64.repr 1000000) tlong) tlong else part.
Definition delay_assign second := Sassign (delay_lhs second) (delay_rhs second).
Definition delay_loop_tail := match delay_tail with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition delay_initialized k slot te := State delay_code delay_loop_tail k (delay_env slot) te.

Local Lemma eval_delay_rhs ge slot ms m second : 0 < ms <= 3000 ->
  exists v, @Clight.eval_expr ge (delay_env slot) (delay_temps ms) m (delay_rhs second) v /\
    Cop.sem_cast v (typeof (delay_rhs second)) tlong m = Some (ticks (if second then nanos ms else seconds ms)).
Proof.
  intro Range. pose proof (Z.mod_pos_bound ms 1000 ltac:(lia)) as Mod.
  pose proof (Z.div_mod ms 1000 ltac:(lia)) as Div.
  assert (Safe : Int.eq (Int.repr ms) (Int.repr Int.min_signed) && false = false) by apply Bool.andb_false_r.
  destruct second.
  - exists (ticks (nanos ms)). split; [|reflexivity].
    eapply eval_Ebinop with (v1 := word (ms mod 1000)) (v2 := ticks 1000000); [|constructor|].
    + eapply eval_Ebinop with (v1 := word ms) (v2 := word 1000); [apply eval_Etempvar, PTree.gss|constructor|].
      change ((if Int.eq (Int.repr ms) (Int.repr Int.min_signed) && false then None
        else Some (Vint (Int.mods (Int.repr ms) (Int.repr 1000)))) = Some (word (ms mod 1000))).
      rewrite Safe. unfold Int.mods. rewrite Int.signed_repr by rep_lia.
      change (Int.signed (Int.repr 1000)) with 1000. now rewrite Z.rem_mod_nonneg by lia.
    + change (Some (Vlong (Int64.mul (Int64.repr (Int.signed (Int.repr (ms mod 1000)))) (Int64.repr 1000000))) = Some (ticks (nanos ms))).
      rewrite Int.signed_repr by rep_lia. now rewrite mul64_repr.
  - exists (word (seconds ms)). split.
    + eapply eval_Ebinop with (v1 := word ms) (v2 := word 1000); [apply eval_Etempvar, PTree.gss|constructor|].
      change ((if Int.eq (Int.repr ms) (Int.repr Int.min_signed) && false then None
        else Some (Vint (Int.divs (Int.repr ms) (Int.repr 1000)))) = Some (word (seconds ms))).
      rewrite Safe. unfold Int.divs. rewrite Int.signed_repr by rep_lia.
      change (Int.signed (Int.repr 1000)) with 1000. now rewrite Z.quot_div_nonneg by lia.
    + change (Some (ticks (Int.signed (Int.repr (seconds ms)))) = Some (ticks (seconds ms))).
      unfold seconds. now rewrite Int.signed_repr by rep_lia.
Qed.

Local Lemma eval_delay_lhs program slot te m second : ProgramLink.linked = Some program ->
  @Clight.eval_lvalue (globalenv program) (delay_env slot) te m (delay_lhs second)
    slot (Ptrofs.repr (if second then 8 else 0)) Full.
Proof.
  intro Linked. pose proof linked_delay_layout as Layout. rewrite Linked in Layout.
  assert (Layout' : TraceRecordWrite.member_at (globalenv program) _timespec
    (if second then _tv_nsec else _tv_sec) (if second then 8 else 0)) by (destruct second; tauto).
  unfold TraceRecordWrite.member_at in Layout'.
  destruct (PTree.get _timespec (genv_cenv (globalenv program))) as [co|] eqn:Composite; [|contradiction].
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr (if second then 8 else 0))).
  eapply eval_Efield_struct with (id := _timespec) (co := co);
    [|reflexivity|exact Composite|exact Layout'].
  eapply eval_Elvalue with (bf := Full); [apply eval_Evar_local, PTree.gss|now apply deref_loc_copy].
Qed.

Definition init_cells slot ms (second : bool) (done : bool) P :=
  timer_frame slot (if second || done then ticks (seconds ms) else Vundef)
    (if second && done then ticks (nanos ms) else Vundef) P.

Lemma timer_store_effect points program pid parent ep b base k ms slot second P :
  ProgramLink.linked = Some program -> 0 < ms <= 3000 -> slot <> b -> private_to b P -> (init_cells slot ms second false P * TT)%logic (m_phi base) ->
  source_frame program pid (at_control pid parent ep b (m_dry base) (State delay_code (delay_assign second) k (delay_env slot) (delay_temps ms))) /\
  private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (State delay_code (delay_assign second) k (delay_env slot) (delay_temps ms)))
    (owned_control pid parent ep b (m_dry base) (State delay_code Sskip k (delay_env slot) (delay_temps ms))
      (init_cells slot ms second true P)).
Proof.
  intros Linked Range Fresh Outside Owned. split.
  - apply edit_source; intro m; eapply stack_store with (slot:=slot) (id:=_remaining);
      [intro Eq; discriminate Eq|apply PTree.gss|exact (fun fresh => eval_delay_lhs program slot (delay_temps ms) fresh second Linked)].
  - eapply framed_effect_contract with (P := init_cells slot ms second false P);
      [intro; now split|intro; now split|apply timer_frame_private; assumption|exact Owned|].
    intros bytes jm view Sync Own.
    assert (Write : exists after, Mem.store Mint64 (m_dry jm) slot (Ptrofs.unsigned (Ptrofs.repr (if second then 8 else 0)))
        (ticks (if second then nanos ms else seconds ms)) = Some (m_dry after) /\
        (init_cells slot ms second true P * TT)%logic (m_phi after)).
    { unfold init_cells, timer_frame in *. rewrite VST.msl.seplog.sepcon_assoc in Own |- *.
      destruct second; [exact (timer_store_nanos _ _ _ _ (nanos ms) _ Own)|exact (timer_store_seconds _ _ _ _ (seconds ms) _ Own)]. }
    destruct Write as (after & Store & Frame).
    pose proof (ProcessPrivateStore.private_store_keeps_import (shared_view b bytes) _ _ _ _ _ _ _ Sync Fresh Store) as Current.
    exists after. split; [|exact (conj Current Frame)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    destruct (eval_delay_rhs (globalenv program) slot ms (m_dry jm) second Range) as (v & Eval & Cast).
    eapply ClightLocal.step_assign with (bf := Full) (v2 := v) (v := ticks (if second then nanos ms else seconds ms));
      [exact (eval_delay_lhs _ _ _ _ second Linked)|exact Eval|exact Cast|].
    eapply assign_loc_value with (chunk := Mint64); [reflexivity|exact Store].
Qed.

Local Lemma bounded_timer_store points program call run n stop pid parent ep b base k ms slot second P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  0 < ms <= 3000 -> slot <> b -> private_to b P -> (init_cells slot ms second false P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (State delay_code (delay_assign second) k (delay_env slot) (delay_temps ms)) (at_state run n) ->
  exists j after, (n < j <= stop)%nat /\ no_commit run pid n j /\ Mem.valid_block (m_dry after) b /\
    (init_cells slot ms second true P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (State delay_code Sskip k (delay_env slot) (delay_temps ms)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Range Fresh Outside Owned Start.
  destruct (timer_store_effect points program pid parent ep b base k ms slot second P Linked Range Fresh Outside Owned) as [Cert Contract].
  destruct (deadline_quiet_contract _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
    (at_control_peer points program _ _ _ _ _ _)
    Cert (private_step_local _ _ _ _ _ Contract)) as (j & Later & Quiet & _ & after & Next & Frame & Valid).
  exists (S j), after. split; [lia|]. split; [exact Quiet|exact (conj (Valid Live) (conj Frame Next))].
Qed.

Definition tail_cont k := Kseq delay_loop_tail k.
Definition seconds_cont k := Kseq (Ssequence (delay_assign true) delay_loop_tail) k.
Definition writing k slot ms second := State delay_code (delay_assign second) k (delay_env slot) (delay_temps ms).
Definition written k slot ms := State delay_code Sskip k (delay_env slot) (delay_temps ms).

Lemma delay_nonzero_path ge k slot ms : 0 < ms <= 3000 ->
  control_path ge (delay_entry k ms slot) (writing (seconds_cont k) slot ms false).
Proof.
  intro Range. assert (Nonzero : Int.repr ms <> Int.zero).
  { intro Eq. apply (f_equal Int.signed) in Eq. rewrite Int.signed_repr in Eq by rep_lia.
    change (ms = 0) in Eq. lia. }
  unfold delay_entry. next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := word ms) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|constructor|change (Some (Val.of_bool (Int.eq (Int.repr ms) Int.zero)) = Some Vfalse);
       now rewrite Int.eq_false]|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). next_control ltac:(apply ClightLocal.step_seq).
  apply Relation_Operators.rt1n_refl.
Qed.

Lemma delay_middle_path ge k slot ms : control_path ge (written (seconds_cont k) slot ms)
    (writing (tail_cont k) slot ms true).
Proof.
  next_control ltac:(apply ClightLocal.step_skip_seq). next_control ltac:(apply ClightLocal.step_seq).
  apply Relation_Operators.rt1n_refl.
Qed.

Lemma delay_final_path ge k slot ms : control_path ge (written (tail_cont k) slot ms)
    (delay_initialized k slot (delay_temps ms)).
Proof. next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl. Qed.

Theorem deadline_delay_init points program call run n stop pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  0 < ms <= 3000 -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  exists j slot after, (n < j <= stop)%nat /\ no_commit run pid n j /\ slot <> b /\ Mem.valid_block (m_dry after) b /\
    (timer_frame slot (ticks (seconds ms)) (ticks (nanos ms)) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (delay_initialized k slot (delay_temps ms)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Range Private Owned Start.
  destruct (deadline_delay_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Live Private Owned Start)
    as (t & slot & stack & Later & Q0 & Fresh & Valid & Frame & Entry).
  unfold delay_frame in Frame. rewrite timer_cells_empty in Frame.
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy (proj2 Later) End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (delay_nonzero_path _ k slot ms Range)) Entry) as (u & Order & Q1 & First).
  destruct (bounded_timer_store _ _ _ _ u stop _ _ _ _ stack (seconds_cont k) ms slot false P Linked Exec Healthy ltac:(lia)
    End Valid Range Fresh Private Frame First) as (v & middle & Step & Q2 & Kept & Partial & One).
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy (proj2 Step) End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (delay_middle_path _ k slot ms)) One) as (w & Next & Q3 & Second).
  destruct (bounded_timer_store _ _ _ _ w stop _ _ _ _ middle (tail_cont k) ms slot true P Linked Exec Healthy ltac:(lia)
    End Kept Range Fresh Private Partial Second) as (x & after & Last & Q4 & Final & Both & Two).
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy (proj2 Last) End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (delay_final_path _ k slot ms)) Two) as (j & Done & Q5 & Ready).
  exists j, slot, after. split; [lia|]. split; [|exact (conj Fresh (conj Final (conj Both Ready)))].
  eapply quiet_join; [exact Q0|]. eapply quiet_join; [exact (quiet_private _ _ _ _ Q1)|].
  eapply quiet_join; [exact Q2|]. eapply quiet_join; [exact (quiet_private _ _ _ _ Q3)|].
  exact (quiet_join _ _ _ _ _ Q4 (quiet_private _ _ _ _ Q5)).
Qed.

Theorem bounded_delay_init points program call run n stop pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  0 < ms <= 3000 -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  exists j slot after, (n < j < stop)%nat /\ no_commit run pid n j /\ slot <> b /\ Mem.valid_block (m_dry after) b /\
    (timer_frame slot (ticks (seconds ms)) (ticks (nanos ms)) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (delay_initialized k slot (delay_temps ms)) (at_state run j).
Proof. 
  intros L E H T D V R P0 O A.
  destruct (deadline_delay_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V R P0 O A)
    as (j & slot & after & B & Post). exists j,slot,after. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 (Post)))))). lia.
 Qed.
