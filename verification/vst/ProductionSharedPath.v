From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From compcert Require Import Clight Events Memdata Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProductionControl ProductionExecution
  ProductionLockedView ProductionWorkerBound.
From SemFlow Require ClightLocal ProcessLinuxFile ProductionComposition ProductionDiagnostics ProgramLink
  SharedProjection SharedStoreView.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* Every update is confined to the mapping. The predicate on values is
   retained so the same path can be projected through a memory injection. *)
Definition mapped_edit b n (allowed : val -> Prop) (m m' : mem) :=
  m = m' \/ exists ch ofs v, 0 <= ofs /\ ofs + size_chunk ch <= n /\ allowed v /\ Mem.store ch m b ofs v = Some m'.
Definition mapped_path ge b n allowed := clos_refl_trans_1n state
  (fun s t => ClightLocal.ordinary_step ge s t /\ mapped_edit b (Z.min n 788) allowed (state_mem s) (state_mem t)).

(* Mirror each actual scalar write at displacement zero. Pointers need
   only be related when they are values written by this call. *)
Theorem mapped_path_inject ge b n allowed s t f target common :
  mapped_path ge b n allowed s t -> Mem.inject f (state_mem s) common -> f b = Some (target, 0) ->
  (forall v, allowed v -> exists v', Val.inject f v v') ->
  exists next, Mem.inject f (state_mem t) next /\
    clos_refl_trans_1n mem (mapped_edit target n (fun v' => exists v, allowed v /\ Val.inject f v v')) common next.
Proof.
  intros Path. revert common. induction Path as [s|s mid t (Step & Edit) Tail IH]; intros common Inj Shared Values.
  - exists common. split; [exact Inj|constructor].
  - destruct Edit as [Same|(ch & ofs & v & From & Within & Permit & Store)].
    + rewrite Same in Inj. exact (IH common Inj Shared Values).
    + destruct (Values v Permit) as (v' & Rel).
      destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ Inj Store Shared Rel) as (after & Write & Match).
      rewrite Z.add_0_r in Write. destruct (IH after Match Shared Values) as (next & Last & More).
      exists next. split; [exact Last|]. eapply rt1n_trans; [|exact More]. right. exists ch, ofs, v'.
      exact (conj From (conj (Z.le_trans _ _ _ Within (Z.le_min_l _ _)) (conj (ex_intro _ v (conj Permit Rel)) Write))).
Qed.

Lemma unchanged_mapped_path ge b n allowed s t :
  ProcessLinuxFile.unchanged_c_steps ge s t -> mapped_path ge b n allowed s t.
Proof.
  induction 1 as [s|s mid t (Step & Same) Tail IH]; [constructor|].
  eapply rt1n_trans; [exact (conj Step (or_introl Same))|exact IH].
Qed.

Lemma mapped_edit_backing b bytes raw m m' allowed :
  import_shared (backing b bytes) raw = Some m -> mapped_edit b (Z.of_nat (length bytes)) allowed m m' ->
  exists next, length next = length bytes /\ export_shared (backing b bytes) m' = Some (backing b next) /\
    import_shared (backing b next) raw = Some m'.
Proof.
  intros Imported [<-|(ch & ofs & v & From & Within & Permit & Store)].
  - exists bytes. exact (conj eq_refl (conj (shared_snapshot_round_trip _ _ _ Imported) Imported)).
  - destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ Imported Store)
      as ([peer next] & Export & Current & Block & Size). cbn [shared_block shared_bytes] in Block, Size. subst peer.
    exists next. refine (conj Size (conj Export _)).
    destruct (SharedProjection.import_new_backing _ _ _ _ _ (eq_sym Size) Imported) as (fresh & Direct & Refresh).
    assert (Same : import_shared (backing b next) m' = Some fresh).
    { eapply SharedProjection.refresh_after_patch; [exact From| |eapply SharedProjection.store_as_storebytes; exact Store|exact Refresh].
      rewrite encode_val_length, <- size_chunk_conv. change (ofs + size_chunk ch <= Z.of_nat (length next)). now rewrite Size. }
    congruence.
Qed.

Theorem mapped_path_view ge b n allowed s t raw bytes :
  mapped_path ge b n allowed s t -> Z.of_nat (length bytes) = n ->
  import_shared (backing b bytes) raw = Some (state_mem s) ->
  exists next, length next = length bytes /\ import_shared (backing b next) raw = Some (state_mem t) /\
    Smallstep.star framed_view_step ge (s, backing b bytes) E0 (t, backing b next).
Proof.
  intro Path. revert bytes. induction Path as [s|s mid t (Step & Edit) Tail IH]; intros bytes Len Import.
  - exists bytes. repeat split; [exact Import|apply Smallstep.star_refl].
  - assert (Wide : mapped_edit b (Z.of_nat (length bytes)) allowed (state_mem s) (state_mem mid)).
    { destruct Edit as [Same|(ch & ofs & v & Lo & Hi & Allow & Store)]; [now left|].
      right. exists ch, ofs, v. split; [exact Lo|]. split; [lia|exact (conj Allow Store)]. }
    destruct (mapped_edit_backing _ _ _ _ _ _ Import Wide) as (current & Same & Export & Direct).
    destruct (IH current ltac:(now rewrite Same) Direct) as (next & Size & Last & More).
    exists next. refine (conj (eq_trans Size Same) (conj Last _)).
    eapply Smallstep.star_left with (t1 := E0); [|exact More|reflexivity].
    split.
    2: { cbn [fst snd]. intros fresh Sync a Stack whole Different.
         destruct (SharedProjection.import_new_backing _ _ bytes _ _ eq_refl Import) as (m & Orig & Current).
         assert (fresh = state_mem s) as -> by congruence.
         destruct Edit as [SameMem|(ch & ofs & val & _ & Hi & _ & Store)].
         - rewrite SameMem. apply Mem.unchanged_on_refl.
         - eapply Mem.store_unchanged_on; [exact Store|]. intros off Bound [Eq [All|Range]]; [subst a|lia]. exact (Different All bytes eq_refl). }
    eapply OrdinaryViewStep with (synchronized := state_mem s); [| |exact Export].
    + destruct (SharedProjection.import_new_backing _ _ bytes _ _ eq_refl Import) as (m & Orig & Current). congruence.
    + replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
Qed.

Theorem deadline_mapped_call points program call run n stop pid parent ep b base c bytes synced last after allowed :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> protected_view run pid n stop ->
  at_control pid parent ep b base c (at_state run n) -> visible_mapping (at_state run n) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) base = Some synced -> memory_parametric c -> memory_parametric last ->
  (forall m, c m <> last after) ->
  mapped_path (globalenv program) b (Z.of_nat (length bytes)) allowed (c synced) (last after) ->
  exists t next, (n < t <= stop)%nat /\ local_interval run pid n t /\ length next = length bytes /\
    visible_mapping (at_state run t) (Some pid) = backing b next /\ import_shared (backing b next) base = Some after /\
    at_control pid parent ep b base last (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Stable Start Map Import Entry Exit Diff Path.
  destruct (mapped_path_view _ _ _ _ _ _ base bytes Path eq_refl ltac:(rewrite (proj1 (Entry synced)); exact Import))
    as (next & Size & Direct & Steps). rewrite (proj1 (Exit after)) in Direct.
  destruct (progress_locked_call _ _ _ _ n (fun j => (j <= stop)%nat) _ _ _ _ _ _ _ _ (last after, backing b next) Linked Exec Healthy Time
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_guarded_view _ _ _ _ Stable) Start Map Import Entry Diff Steps) as (t & Bounds & Cut & Local & Found & Idle & Visible).
  exists t, next. split; [lia|]. refine (conj Local (conj Size (conj Visible (conj Direct _)))).
  exists next, next, after. exact (conj Found (conj Idle (conj Visible (conj eq_refl Direct)))).
Qed.

Theorem bounded_mapped_call points program call run n stop pid parent ep b base c bytes synced last after allowed :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid n stop ->
  at_control pid parent ep b base c (at_state run n) -> visible_mapping (at_state run n) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) base = Some synced -> memory_parametric c -> memory_parametric last ->
  (forall m, c m <> last after) ->
  mapped_path (globalenv program) b (Z.of_nat (length bytes)) allowed (c synced) (last after) ->
  exists t next, (n < t < stop)%nat /\ local_interval run pid n t /\ length next = length bytes /\
    visible_mapping (at_state run t) (Some pid) = backing b next /\ import_shared (backing b next) base = Some after /\
    at_control pid parent ep b base last (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Stable Start Map Import Entry Exit Diff Path.
  destruct (deadline_mapped_call points program call run n stop pid parent ep b base c bytes synced last after allowed
    Linked Exec Healthy ltac:(lia) (or_introl End) Stable Start Map Import Entry Exit Diff Path)
    as (t & next & Bounds & Post).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 Post))))).
  exists t,next. split; [lia|exact Post].
Qed.
