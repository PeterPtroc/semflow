From Coq Require Import Relation_Operators.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSequential.

(* Ordinary steps and variadic-call evaluation can share one scheduling
   proof when they leave memory unchanged. CStep may consult the caller's
   pid or errno cell, both of which stay fixed as its continuation moves. *)
Definition readonly_c_steps ge pid p w := clos_refl_trans_1n state (fun s t =>
  state_mem s = state_mem t /\ reduce clight_internal_step ge pid p w s CStep (Running t) w).

Local Lemma retarget_c_step ge pid p w s t p' w' :
  reduce clight_internal_step ge pid p w s CStep (Running t) w ->
  errno_cell p' = errno_cell p ->
  reduce clight_internal_step ge pid p' w' s CStep (Running t) w'.
Proof.
  intros Step Errno. inversion Step; subst; try solve [econstructor; eassumption].
  rewrite <- Errno. apply ReduceErrno.
Qed.

Theorem readonly_c_path_schedules ge pid p0 w0 s t :
  readonly_c_steps ge pid p0 w0 s t ->
  forall w p region,
    errno_cell p = errno_cell p0 -> PTree.get pid (processes w) = Some p ->
    life p = Running s -> mapping w = region ->
    import_shared region (state_mem s) = Some (state_mem s) ->
    scheduled_c_steps ge pid w (install_view w pid p (t, region)).
Proof.
  induction 1 as [s |s mid t (Same & Step) Tail IH]; intros w p region Errno Found Live Map Imported.
  - destruct w, p. cbn in *. subst. unfold install_view, update_life, replace_processes. cbn.
    rewrite PTree.gsident by exact Found. apply rt1n_refl.
  - eapply rt1n_trans with (y := install_view w pid p (mid, region)).
    + unfold install_view. cbn. eapply Scheduled with (original := s) (synchronized := state_mem s)
        (w' := w); [exact Found | exact Live | now rewrite Map | |].
      * replace (with_mem s (state_mem s)) with s by now destruct s.
        eapply retarget_c_step; eassumption.
      * cbn [reconcile]. rewrite Map, <- Same. exact (shared_snapshot_round_trip _ _ _ Imported).
    + specialize (IH (install_view w pid p (mid, region))
        (process (parent_pid p) (errno_cell p) (Running mid)) region Errno
        (PTree.gss _ _ _) eq_refl eq_refl ltac:(now rewrite <- Same)).
      unfold install_view, update_life, replace_processes in *. cbn in *.
      now rewrite PTree.set2 in IH.
Qed.
