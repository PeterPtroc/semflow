From Coq Require Import Relation_Operators.
From compcert Require Import Clight Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore.
From SemFlow Require ClightLocal.

(* The sequential view of one process includes the host's current shared
   bytes. It retains the process's own CompCert memory between steps. *)
Definition process_view := (Clight.state * option SharedView)%type.

Inductive ordinary_view_step (ge : Clight.genv) : process_view -> trace -> process_view -> Prop :=
| OrdinaryViewStep s t region region' synchronized :
    import_shared region (state_mem s) = Some synchronized ->
    ClightLocal.ordinary_step ge (with_mem s synchronized) t ->
    export_shared region (state_mem t) = Some region' ->
    ordinary_view_step ge (s, region) E0 (t, region').

Definition install_view w pid p (v : process_view) :=
  update_life (host (processes w) (snd v) (semaphore_set w) (adjustments w)) pid p (Running (fst v)).

Local Lemma install_current_view w pid p s region :
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = region ->
  install_view w pid p (s, region) = w.
Proof.
  destruct w, p. cbn. intros At -> <-.
  unfold install_view, update_life, replace_processes. cbn. now rewrite PTree.gsident.
Qed.

Local Lemma install_view_twice w pid p mid last :
  install_view (install_view w pid p mid) pid
    (process (parent_pid p) (errno_cell p) (Running (fst mid))) last = install_view w pid p last.
Proof. unfold install_view, update_life, replace_processes. cbn. now rewrite PTree.set2. Qed.

Theorem ordinary_view_step_schedules ge pid w p s region v :
  PTree.get pid (processes w) = Some p -> life p = Running s -> mapping w = region ->
  ordinary_view_step ge (s, region) E0 v ->
  schedule clight_internal_step ge w pid CStep (install_view w pid p v).
Proof.
  intros At Live Map Step. inversion Step; subst. unfold install_view. cbn.
  eapply Scheduled with (w' := w) (synchronized := synchronized) (original := s).
  - exact At.
  - exact Live.
  - eassumption.
  - apply ReduceC.
    + eapply ClightLocal.ordinary_step_has_local_source; eassumption.
    + eassumption.
  - cbn [reconcile]. eassumption.
Qed.

Definition scheduled_c_steps ge pid :=
  clos_refl_trans_1n Host (fun w w' => schedule clight_internal_step ge w pid CStep w').

(* A whole ordinary segment uses one scheduler lemma, including when a
   mapping is present. Every intermediate import and export is accounted for. *)
Theorem ordinary_view_path_schedules ge pid first last :
  Smallstep.star ordinary_view_step ge first E0 last ->
  forall w p, PTree.get pid (processes w) = Some p ->
    life p = Running (fst first) -> mapping w = snd first ->
    scheduled_c_steps ge pid w (install_view w pid p last).
Proof.
  refine (@Smallstep.star_E0_ind Clight.genv process_view ordinary_view_step ge
    (fun first last => forall w p, PTree.get pid (processes w) = Some p ->
       life p = Running (fst first) -> mapping w = snd first ->
       scheduled_c_steps ge pid w (install_view w pid p last)) _ _ first last).
  - intros [s region] w p At Live Map. cbn in Live, Map.
    rewrite (install_current_view w pid p s region At Live Map). apply rt1n_refl.
  - intros [s region] mid target Step IH w p At Live Map. cbn in Live, Map.
    eapply rt1n_trans with (y := install_view w pid p mid).
    + exact (ordinary_view_step_schedules ge pid w p s region mid At Live Map Step).
    + specialize (IH (install_view w pid p mid) (process (parent_pid p) (errno_cell p) (Running (fst mid)))
                    (PTree.gss _ _ _) eq_refl eq_refl).
      rewrite install_view_twice in IH. exact IH.
Qed.

Local Lemma ordinary_unmapped_path ge s t :
  clos_refl_trans_1n Clight.state (ClightLocal.ordinary_step ge) s t ->
  Smallstep.star ordinary_view_step ge (s, None) E0 (t, None).
Proof.
  induction 1 as [s |s mid t Step Rest IH].
  - apply Smallstep.star_refl.
  - eapply Smallstep.star_left with (t1 := E0); [|exact IH |reflexivity].
    apply OrdinaryViewStep with (synchronized := state_mem s).
    + reflexivity.
    + replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
    + reflexivity.
Qed.

Theorem unmapped_ordinary_path_schedules ge pid w p s t :
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
  clos_refl_trans_1n Clight.state (ClightLocal.ordinary_step ge) s t ->
  scheduled_c_steps ge pid w (update_life w pid p (Running t)).
Proof.
  intros Map At Live Steps.
  pose proof (ordinary_view_path_schedules ge pid _ _ (ordinary_unmapped_path ge s t Steps) w p At Live Map) as Run.
  destruct w; cbn in Map; subst. exact Run.
Qed.

(* Each peer step still has its original kernel event. It can leave the
   selected process's view unchanged only if it preserves the backing bytes.
   The protocol proof must discharge this condition for lock holders. *)
Definition stable_peer_steps ge pid :=
  clos_refl_trans_1n Host (fun w w' =>
    exists peer event, peer <> pid /\ schedule clight_internal_step ge w peer event w' /\ mapping w' = mapping w).

Theorem stable_peers_preserve_view ge pid w w' :
  stable_peer_steps ge pid w w' ->
  forall p s, PTree.get pid (processes w) = Some p -> life p = Running s ->
    PTree.get pid (processes w') = Some p /\ mapping w' = mapping w.
Proof.
  induction 1 as [w |w mid w' (peer & event & Other & Step & Map) Tail IH]; intros p s Present RunningAt.
  - now split.
  - assert (StillPresent : PTree.get pid (processes mid) = Some p).
    { eapply schedule_preserves_running_peer; [exact Step | congruence | exact Present | exact RunningAt]. }
    destruct (IH p s StillPresent RunningAt) as [At SameMap]. split; [exact At | congruence].
Qed.

Theorem ordinary_view_path_after_peers ge pid first last w w' p :
  stable_peer_steps ge pid w w' ->
  PTree.get pid (processes w) = Some p -> life p = Running (fst first) -> mapping w = snd first ->
  Smallstep.star ordinary_view_step ge first E0 last ->
  scheduled_c_steps ge pid w' (install_view w' pid p last).
Proof.
  intros Peers At Live Map Path.
  destruct (stable_peers_preserve_view ge pid w w' Peers p (fst first) At Live) as [Present SameMap].
  eapply ordinary_view_path_schedules; try eassumption. now rewrite SameMap.
Qed.
