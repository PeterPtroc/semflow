From Coq Require Import List PArith ZArith.
From compcert Require Import Coqlib Maps Memory Values Integers Memdata Clight.
From SemFlow Require Import ProcessCore ProcessProjectionLifecycle SharedProjection.

Local Open Scope Z_scope.

Definition zero_view b size := shared_view b (repeat (Byte Byte.zero) (Z.to_nat size)).

(* Replay mmap in the common memory, leaving the old domain untouched. *)
Theorem mapping_extends_projection w pid b size w' f common :
  clight_production_fragment w pid (Mapped b size) w' ->
  (forall who p s, PTree.get who (processes w) = Some p -> life p = Running s ->
    who = pid /\ Mem.inject f (state_mem s) common) ->
  exists g allocated ready,
    Mem.alloc common 0 size = (allocated, Mem.nextblock common) /\
    Mem.storebytes allocated (Mem.nextblock common) 0 (shared_bytes (zero_view b size)) = Some ready /\
    g b = Some (Mem.nextblock common, 0) /\ (forall x, x <> b -> g x = f x) /\ inject_incr f g /\
    mapping w' = Some (zero_view b size) /\
    running_views_project (fun _ => g) w' (zero_view b size) (Mem.nextblock common) ready.
Proof.
  intros Step Alone.
  destruct (production_mapping_transition _ _ _ _ _ Step)
    as (_ & p & before & allocated & ready & k & Present & Live & Allocation & Fill & ->).
  destruct (Alone _ _ _ Present Live) as (_ & Inj).
  destruct (Mem.alloc_parallel_inject _ _ _ _ _ _ _ _ _ Inj Allocation (Z.le_refl 0) (Z.le_refl size))
    as (g & other & target & Alloc & Extended & Incr & Base & Rest).
  pose proof (Mem.alloc_result _ _ _ _ _ Alloc) as ->.
  assert (Zeros : forall n, list_forall2 (memval_inject g)
    (repeat (Byte Byte.zero) n) (repeat (Byte Byte.zero) n)).
  { induction n; constructor; [constructor|assumption]. }
  destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Extended Fill Base (Zeros _))
    as (backing & Store & Injected).
  exists g, other, backing. refine (conj Alloc (conj Store (conj Base (conj Rest (conj Incr (conj eq_refl _)))))).
  intros peer pr s Found Active. cbn [update_life replace_processes replace_mapping processes] in Found.
  rewrite PTree.gsspec in Found. destruct (peq peer pid) as [->|Other].
  - injection Found as <-. cbn [life] in Active. injection Active as <-.
    split; [exact Base|]. exists ready. split; [|exact Injected].
    exact (synced_import_idempotent (zero_view b size) allocated ready Fill).
  - destruct (Alone _ _ _ Found Active) as (Same & _). contradiction.
Qed.

(* The loader need not constrain bytes in unreachable blocks. *)
Local Lemma mapping_starts_in w pid b size w' common :
  clight_production_fragment w pid (Mapped b size) w' ->
  (forall who p s, PTree.get who (processes w) = Some p -> life p = Running s -> who = pid) ->
  exists g ready,
    g b = Some (Mem.nextblock common, 0) /\ (forall x, x <> b -> g x = None) /\
    mapping w' = Some (zero_view b size) /\
    running_views_project (fun _ => g) w' (zero_view b size) (Mem.nextblock common) ready.
Proof.
  intros Step Alone.
  assert (Empty : forall m, Mem.inject (fun _ => None) m common).
  { intro m. constructor; [constructor| | |unfold Mem.meminj_no_overlap| |]; intros; discriminate || reflexivity. }
  destruct (mapping_extends_projection w pid b size w' (fun _ => None) common Step
    (fun who p s Found Live => conj (Alone who p s Found Live) (Empty _)))
    as (g & allocated & ready & _ & _ & Base & Rest & _ & Map & Project).
  exists g, ready. exact (conj Base (conj Rest (conj Map Project))).
Qed.

Theorem mapping_starts_projection w pid b size w' :
  clight_production_fragment w pid (Mapped b size) w' ->
  (forall who p s, PTree.get who (processes w) = Some p -> life p = Running s -> who = pid) ->
  exists g ready,
    g b = Some (1%positive, 0) /\ (forall x, x <> b -> g x = None) /\
    mapping w' = Some (zero_view b size) /\
    running_views_project (fun _ => g) w' (zero_view b size) 1%positive ready.
Proof. exact (mapping_starts_in w pid b size w' Mem.empty). Qed.

Theorem mapping_starts_at_source w pid b size w' :
  clight_production_fragment w pid (Mapped b size) w' ->
  (forall who p s, PTree.get who (processes w) = Some p -> life p = Running s -> who = pid) ->
  exists g ready,
    g b = Some (b, 0) /\ (forall x, x <> b -> g x = None) /\
    mapping w' = Some (zero_view b size) /\
    running_views_project (fun _ => g) w' (zero_view b size) b ready.
Proof.
  intros Step Alone.
  destruct (production_mapping_transition _ _ _ _ _ Step)
    as (_ & p & before & allocated & ready & k & _ & _ & Alloc & _).
  pose proof (mapping_starts_in w pid b size w' (state_mem before) Step Alone) as Image.
  now rewrite <- (Mem.alloc_result _ _ _ _ _ Alloc) in Image.
Qed.
