From Coq Require Import List ZArith.
From compcert Require Import Clight Coqlib Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessProjectionLifecycle ProductionClightFrame
  ProductionPoolFrame ProductionSourceFrame.

Local Open Scope Z_scope.

Definition exact_backing m b n := backing_bound m b n /\ Mem.range_perm m b 0 n Cur Freeable.

Definition running_backing w b n := forall pid p st,
  PTree.get pid (processes w) = Some p -> life p = Running st -> exact_backing (state_mem st) b n.

Lemma allocated_backing m b n allocated bytes ready :
  Mem.alloc m 0 n = (allocated,b) -> Mem.storebytes allocated b 0 bytes = Some ready ->
  exact_backing ready b n.
Proof.
  intros Alloc Store. split.
  - split.
    + unfold Mem.valid_block. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store).
      exact (Mem.valid_new_block _ _ _ _ _ Alloc).
    + intros z Write. eapply Mem.perm_alloc_3; [exact Alloc|]. eapply Mem.perm_storebytes_2; eassumption.
  - intros z Inside. eapply Mem.perm_storebytes_1; [exact Store|]. eapply Mem.perm_alloc_2; eassumption.
Qed.

Theorem mapped_backing w pid b n after :
  clight_production_fragment w pid (Mapped b n) after ->
  (forall who p st, PTree.get who (processes w) = Some p -> life p = Running st -> who = pid) ->
  running_backing after b n.
Proof.
  intros Step Alone. destruct (production_mapping_transition _ _ _ _ _ Step)
    as (_ & p & before & allocated & ready & k & Found & Live & Alloc & Store & ->).
  intros who q st Here Run. cbn [update_life replace_processes replace_mapping processes] in Here.
  rewrite PTree.gsspec in Here. destruct (peq who pid) as [->|Other].
  - injection Here as <-. cbn [life] in Run. injection Run as <-. eapply allocated_backing; eassumption.
  - contradiction (Other (Alone _ _ _ Here Run)).
Qed.

Lemma backing_frame j b n m after :
  j b <> None -> exact_backing m b n -> snapshot_frame j b n m after -> exact_backing after b n.
Proof.
  intros At (Bound & Full) Frame. split; [eapply bound_frame; eassumption|].
  intros z Inside. apply (proj1 (proj2 Frame z Cur Freeable Inside)). exact (Full z Inside).
Qed.

Theorem pool_backing j b n w after :
  (forall pid, j pid b <> None) -> running_backing w b n -> pool_frame j b n w after -> running_backing after b n.
Proof.
  intros At Full Frame pid p st Found Live.
  destruct (Frame _ _ _ Found Live) as (old & q & before & Here & Run & _ & Kept).
  exact (backing_frame _ _ _ _ _ (At pid) (Full _ _ _ Here Run) Kept).
Qed.
