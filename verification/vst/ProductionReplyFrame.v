From Coq Require Import Lia List ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClightFrame ProductionPoolFrame ProductionSourceFrame.
From SemFlow Require MmapGuard SysV.

Import ListNotations.
Local Open Scope Z_scope.

Definition writable_arg (j : meminj) b v := match v with Vptr a _ => j a = None \/ a = b | _ => True end.

(* Among the kernel replies, only waitpid and the atomic release store
   write through an argument. Error replies write through errno. *)
Definition reply_args j b op s := match op, s with
  | Reaped _ _, Callstate _ (_ :: dst :: _) _ _ => writable_arg j b dst
  | CStep, Callstate (External _ _ _ _) (dst :: _ :: _ :: nil) _ _ => writable_arg j b dst
  | _, _ => True
  end.

Lemma permitted_storev j b n m after ch addr v :
  backing_bound m b n -> writable_arg j b addr -> Mem.storev ch m addr v = Some after -> snapshot_frame j b n m after.
Proof. destruct addr; cbn [Mem.storev]; try discriminate. intros. eapply permitted_store; eassumption. Qed.

Lemma errno_frame j b n m after p err :
  backing_bound m b n -> writable_arg j b (errno_cell p) -> set_errno p m err = Some after -> snapshot_frame j b n m after.
Proof. unfold set_errno. apply permitted_storev. Qed.

Theorem reduction_frame ge w pid p s op result after j b n :
  reduce MmapGuard.linux_step ge pid p w s op (Running result) after -> mapping w <> None ->
  j b <> None -> backing_bound (state_mem s) b n -> permitted_edit ge j b s ->
  writable_arg j b (errno_cell p) -> reply_args j b op s -> Mem.range_perm (state_mem result) b 0 n Cur Readable ->
  snapshot_frame j b n (state_mem s) (state_mem result).
Proof.
  intros Step Active At Bound Edit Err Args Read. inversion Step; subst; cbn [state_mem syscall] in Bound |- *;
    try apply snapshot_refl; try contradiction; try solve [eapply errno_frame; eassumption].
  - eapply linux_clight_frame; eassumption.
  - eapply permitted_storev; [exact Bound|exact Args|eassumption].
  - eapply permitted_storev; [exact Bound|exact Args|eassumption].
  - match goal with Eq : errno_after_semop _ _ ?r _ _ |- _ => destruct r; cbn [errno_after_semop] in Eq;
      [subst; apply snapshot_refl|destruct Eq as [_ Store]|destruct Eq as [_ [_ Store]]] end;
      eapply errno_frame; eassumption.
Qed.

Definition permitted_request ge (j : meminj) b w pid op :=
  forall p st synced, PTree.get pid (processes w) = Some p -> life p = Running st ->
    import_shared (mapping w) (state_mem st) = Some synced ->
    forall next reduced, reduce MmapGuard.linux_step ge pid p w (with_mem st synced) op (Running next) reduced ->
    mapping w <> None -> forall a, j a <> None -> a <> b ->
    Mem.unchanged_on (fun x _ => x = a) synced (state_mem next).

(* Protect the backing's permissions using the singleton injection. For
   all other mapped blocks the caller supplies the actual memory frame. *)
Lemma pointwise_snapshot j b n m after : j b <> None ->
  snapshot_frame (fun a => if Pos.eq_dec a b then Some (b,0) else None) b n m after ->
  (forall a, j a <> None -> a <> b -> Mem.unchanged_on (fun x _ => x = a) m after) ->
  snapshot_frame j b n m after.
Proof.
  intros At (Base & Perm) Frame. split; [constructor|exact Perm].
  - exact (Mem.unchanged_on_nextblock _ _ _ Base).
  - intros x z k p (Mapped & Outside) Valid. destruct (Pos.eq_dec x b) as [->|Ne].
    + eapply Mem.unchanged_on_perm; [exact Base|split; [unfold mapped_source; destruct (Pos.eq_dec b b); congruence|exact Outside]|exact Valid].
    + eapply Mem.unchanged_on_perm; [exact (Frame x Mapped Ne)|reflexivity|exact Valid].
  - intros x z (Mapped & Outside) Read. destruct (Pos.eq_dec x b) as [->|Ne].
    + eapply Mem.unchanged_on_contents; [exact Base|split; [unfold mapped_source; destruct (Pos.eq_dec b b); congruence|exact Outside]|exact Read].
    + eapply Mem.unchanged_on_contents; [exact (Frame x Mapped Ne)|reflexivity|exact Read].
Qed.

Local Lemma singleton_args b op s :
  reply_args (fun a => if Pos.eq_dec a b then Some (b,0) else None) b op s.
Proof.
  assert (Ok : forall v, writable_arg (fun a => if Pos.eq_dec a b then Some (b,0) else None) b v).
  { destruct v; try exact I. cbn [writable_arg]. destruct (Pos.eq_dec _ _); auto. }
  destruct op,s; try exact I; cbn [reply_args]; repeat match goal with
  | |- context[match ?l with _ => _ end] => destruct l; try exact I end; apply Ok.
Qed.

Theorem scheduled_selected_frame ge w pid op after j b bytes :
  schedule MmapGuard.linux_step ge w pid op after -> mapping w = Some (shared_view b bytes) -> j b <> None ->
  (forall p st, PTree.get pid (processes w) = Some p -> life p = Running st ->
    backing_bound (state_mem st) b (Z.of_nat (length bytes))) ->
  permitted_request ge j b w pid op -> selected_frame j b (Z.of_nat (length bytes)) w pid after.
Proof.
  intros Step Map At Bounds Permit p st q next Found Live Present Run.
  inversion Step as [before reduced self proc original synchronized event result region Here RunningAt Import Reduce Export]; subst.
  assert (proc = p) as -> by congruence. assert (original = st) as -> by congruence.
  cbn [update_life replace_processes processes] in Present. rewrite PTree.gss in Present. injection Present as <-.
  cbn [life] in Run. subst result.
  specialize (Permit _ _ _ Found Live Import next reduced Reduce ltac:(congruence)).
  rewrite Map in Import. pose proof (snapshot_import j _ _ _ _ Import) as First.
  assert (Mem : state_mem (with_mem st synchronized) = synchronized) by now destruct st.
  eapply snapshot_trans; [exact First|]. apply pointwise_snapshot; [exact At| |exact Permit]. rewrite <- Mem at 1.
  eapply reduction_frame; [exact Reduce|congruence| | | | |apply singleton_args|].
  - destruct (Pos.eq_dec b b); congruence.
  - rewrite Mem. eapply bound_frame; [exact At|eapply Bounds; eassumption|exact First].
  - intros a _. destruct (Pos.eq_dec a b); auto.
  - destruct (errno_cell p); try exact I. cbn [writable_arg]. destruct (Pos.eq_dec _ _); auto.
  - assert (Same : mapping reduced = Some (shared_view b bytes)) by (destruct Reduce; congruence || exact Map).
    cbn [reconcile] in Export. rewrite Same in Export. cbn [export_shared shared_block shared_bytes] in Export.
    destruct (Mem.loadbytes _ _ _ _) eqn:Load; [exact (Mem.loadbytes_range_perm _ _ _ _ _ Load)|discriminate Export].
Qed.

Theorem wake_frame p req time m reason next j b n :
  wake_sleep p req time m reason next -> j b <> None -> backing_bound m b n ->
  writable_arg j b (errno_cell p) -> writable_arg j b (timespec_address req) ->
  snapshot_frame j b n m (state_mem next).
Proof.
  intros Wake At Bound Err Dest. destruct Wake; cbn [state_mem]; [apply snapshot_refl| |eapply errno_frame; eassumption].
  match goal with Write : write_timespec _ _ _ _ = _ |- _ =>
    unfold write_timespec in Write; destruct (Mem.storev _ _ _ _) as [middle|] eqn:First in Write; [|discriminate];
    pose proof (permitted_storev _ _ _ _ _ _ _ _ Bound Dest First) as A;
    assert (D : writable_arg j b (add_byte_offset (timespec_address req) 8)) by (destruct (timespec_address req); exact Dest);
    pose proof (permitted_storev _ _ _ _ _ _ _ _ (bound_frame _ _ _ _ _ At Bound A) D Write) as B;
    pose proof (snapshot_trans _ _ _ _ _ _ A B) as Both;
    eapply snapshot_trans; [exact Both|eapply errno_frame; [eapply bound_frame; eassumption|exact Err|eassumption]] end.
Qed.
