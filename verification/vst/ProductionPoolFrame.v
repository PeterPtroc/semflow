From Coq Require Import Lia List ZArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionSourceFrame SharedProjection.

(* A child can inherit the parent's projection of immutable and shared
   blocks. No condition is imposed on the survival of an old PID. *)
Definition pool_frame (j : positive -> meminj) b n w after :=
  forall pid p st, PTree.get pid (processes after) = Some p -> life p = Running st ->
    exists old q before, PTree.get old (processes w) = Some q /\ life q = Running before /\
      j old = j pid /\ snapshot_frame (j pid) b n (state_mem before) (state_mem st).

Lemma pool_frame_refl j b n w : pool_frame j b n w w.
Proof. intros pid p st Found Live. exists pid, p, st. auto using snapshot_refl. Qed.

Lemma pool_frame_trans j b n w mid after :
  pool_frame j b n w mid -> pool_frame j b n mid after -> pool_frame j b n w after.
Proof.
  intros A B pid p st Found Live. destruct (B _ _ _ Found Live) as (prev & q & s & At & Run & Same & Later).
  destruct (A _ _ _ At Run) as (old & r & t & Old & Was & Eq & Early). rewrite Same in Early.
  exists old, r, t. exact (conj Old (conj Was (conj (eq_trans Eq Same) (snapshot_trans _ _ _ _ _ _ Early Later)))).
Qed.

Lemma pool_frame_interval j b n run start stop :
  (start <= stop)%nat -> (forall t, (start <= t < stop)%nat ->
    pool_frame j b n (host_of (at_state run t)) (host_of (at_state run (S t)))) ->
  pool_frame j b n (host_of (at_state run start)) (host_of (at_state run stop)).
Proof.
  intros Bound. induction Bound as [|stop Le IH]; intros Steps; [apply pool_frame_refl|].
  eapply pool_frame_trans; [apply IH; intros; apply Steps; lia|apply Steps; lia].
Qed.

Theorem pool_frame_projects j b bytes w after target common :
  running_views_project j w (shared_view b bytes) target common ->
  pool_frame j b (Z.of_nat (length bytes)) w after -> running_views_project j after (shared_view b bytes) target common.
Proof.
  intros Images Frame pid p st Found Live. destruct (Frame _ _ _ Found Live) as (old & q & s & At & Run & Same & Kept).
  pose proof (Images _ _ _ At Run) as Before. rewrite Same in Before. eapply projected_source_frame; eassumption.
Qed.

(* It suffices to classify the selected process's memory effect. The
   schedule itself accounts for all other process-table changes. *)
Definition selected_frame j b n w pid after :=
  forall p st q next, PTree.get pid (processes w) = Some p -> life p = Running st ->
    PTree.get pid (processes after) = Some q -> life q = Running next ->
    snapshot_frame j b n (state_mem st) (state_mem next).

Theorem scheduled_pool_frame transition ge j b bytes w pid op after :
  schedule transition ge w pid op after -> mapping w = Some (shared_view b bytes) ->
  (forall child, op = Forked child -> j pid = j child) ->
  selected_frame (j pid) b (Z.of_nat (length bytes)) w pid after ->
  pool_frame j b (Z.of_nat (length bytes)) w after.
Proof.
  intros Step Map Copy Frame who q next Found Live.
  inversion Step as [before reduced self proc original synchronized event result region Present Run Import Reduce Export]; subst.
  destruct (Pos.eq_dec who pid) as [->|Other].
  { exists pid, proc, original. exact (conj Present (conj Run (conj eq_refl (Frame _ _ _ _ Present Run Found Live)))). }
  cbn [update_life replace_processes processes] in Found. rewrite PTree.gso in Found by exact Other.
  assert (Keep : PTree.get who (processes w) = Some q ->
    exists old r st, PTree.get old (processes w) = Some r /\ life r = Running st /\ j old = j who /\
      snapshot_frame (j who) b (Z.of_nat (length bytes)) (state_mem st) (state_mem next)).
  { intro At. exists who, q, next. auto using snapshot_refl. }
  rewrite Map in Import. inversion Reduce; subst; try solve [apply Keep; exact Found].
  - cbn [after_fork processes] in Found. destruct (Pos.eq_dec who child) as [->|NotChild].
    + rewrite PTree.gss in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
      exists pid, proc, original. refine (conj Present (conj Run (conj (Copy _ eq_refl) _))).
      match goal with Eq : _ = with_mem original synchronized |- _ =>
        apply (f_equal state_mem) in Eq; destruct original; cbn [with_mem state_mem syscall] in Eq; subst
      end; eapply snapshot_import; exact Import.
    + apply Keep. now rewrite PTree.gso in Found.
  - cbn [after_reap replace_processes processes] in Found. apply Keep. rewrite PTree.grspec in Found.
    destruct (PTree.elt_eq who child); [discriminate|exact Found].
Qed.
