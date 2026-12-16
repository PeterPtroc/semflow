From Coq Require Import List ZArith.
From compcert Require Import Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionControl ProductionExecution ProductionPoolStore SharedProjection.

Local Notation backing b bytes := (Some (shared_view b bytes)).

(* A suspended Clight control can hold an older copy of the mapping. Its
   private base and the raw memory in the process table have the same
   refresh, even if another process published a new backing meanwhile. *)
Lemma control_import pid parent ep b base c s bytes synced :
  at_control pid parent ep b base c s -> (forall m, state_mem (c m) = m) ->
  visible_mapping s (Some pid) = backing b bytes -> import_shared (backing b bytes) base = Some synced ->
  exists p st, current_process s pid = Some p /\ life p = Running st /\
    import_shared (backing b bytes) (state_mem st) = Some synced.
Proof.
  intros (old & now & archived & Found & _ & Visible & Len & Import) Mem Map Read.
  rewrite Map in Visible. injection Visible as <-.
  destruct (import_new_backing _ _ _ _ _ Len Import) as (fresh & Direct & Refresh).
  eexists _, (c archived). split; [exact Found|]. split; [reflexivity|]. rewrite Mem. congruence.
Qed.

Definition running_family (j : positive -> meminj) w b bytes f base :=
  exists pid p st, PTree.get pid (processes w) = Some p /\ life p = Running st /\ f = j pid /\
    import_shared (backing b bytes) (state_mem st) = import_shared (backing b bytes) base.

Lemma raw_member j w b bytes pid p st :
  PTree.get pid (processes w) = Some p -> life p = Running st ->
  running_family j w b bytes (j pid) (state_mem st).
Proof. intros Found Live. exists pid, p, st. auto. Qed.

Lemma control_member j pid parent ep b base c s bytes synced :
  at_control pid parent ep b base c s -> (forall m, state_mem (c m) = m) ->
  visible_mapping s (Some pid) = backing b bytes -> import_shared (backing b bytes) base = Some synced ->
  running_family j (host_of s) b bytes (j pid) base.
Proof.
  intros At Mem Map Read. destruct (control_import _ _ _ _ _ _ _ _ _ At Mem Map Read) as (p & st & Found & Live & Refresh).
  exists pid, p, st. exact (conj Found (conj Live (conj eq_refl (eq_trans Refresh (eq_sym Read))))).
Qed.

Theorem running_pool j w b bytes target common :
  running_views_project j w (shared_view b bytes) target common <->
  projected_pool (running_family j w b bytes) b bytes target common.
Proof.
  split.
  - intros Run f base (pid & p & st & Found & Live & -> & Same).
    destruct (Run _ _ _ Found Live) as (At & m & Import & Inj).
    rewrite Same in Import. split; [exact At|]. now exists m.
  - intros Pool pid p st Found Live. exact (Pool _ _ (raw_member j w b bytes pid p st Found Live)).
Qed.

Lemma updated_running_pool j w b bytes next target common :
  projected_pool (running_family j w b bytes) b next target common ->
  running_views_project j w (shared_view b next) target common.
Proof. intros Pool pid p st Found Live. exact (Pool _ _ (raw_member j w b bytes pid p st Found Live)). Qed.
