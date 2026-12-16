From Coq Require Import Lia List ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import AST Integers Memory Values.
From SemFlow Require Import ProductionDecodeNames ProductionDecodeRow ProductionPutSource ProductionPublicRows
  ProductionTaskImage ProductionTaskLoads ProductionTraceFields ProductionWorkerDispatch.
From SemFlow Require Buffer ConfigActors ConfigLibc ConfigOwned ConfigTask ConfigTaskRefinement ConfigWords Input Protocol.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.

(* IDs point at distinct strdup allocations. A search from the first
   configuration slot therefore stops in the initialized prefix. *)
Fixpoint find_slot m cfg id j fuel := match fuel with
  | O => j
  | S k => match Mem.load Mint64 m cfg (task_pos j + 0) with
    | Some (Vptr a _) => if Pos.eq_dec a id then j else find_slot m cfg id (j+1) k
    | _ => j end end.
Definition read_task m actor id := match actor,id with
  | Vptr cfg _,Vptr a _ =>
    let z := task_pos (find_slot m cfg a 0 100) in
    let field ch pos := match Mem.load ch m cfg pos with Some v => v | None => Vundef end in
    let kind := if Z.eqb (unsigned (field Mint32 (z+8))) 0 then Protocol.A else Protocol.B in
    let owner := match field Mint64 (z+16) with Vlong v => Int64.unsigned v | _ => 0 end in
    Input.task (read_id m id) kind (Input.ordinal (read_actor m (actor_at cfg owner))) (signed (field Mint32 (z+12)))
  | _,_ => Input.task 0 Protocol.A 0 0 end.

Definition config_reads m cfg actors tasks conf :=
  (forall i, 0 <= i < Zlength actors -> ConfigLibc.dry_cstring m (actor_at cfg i)
    (ConfigWords.bytes (Input.actor_name (ConfigActors.actor_key (Znth i actors))))) /\
  forall j, 0 <= j < Zlength tasks -> let e := Znth j tasks in
    ConfigLibc.dry_cstring m (task_text tasks j) (ConfigTask.key e) /\
    Mem.load Mint64 m cfg (task_pos j + 0) = Some (task_text tasks j) /\
    forall job, ConfigTaskRefinement.entry_matches (Input.pa_count conf) e job ->
      task_image m cfg (task_pos j) (id_of e) (Buffer.lane_index (lane_bit (Input.task_kind job)))
        (Input.task_value job) (assigned_index (Input.pa_count conf) job).

Lemma slot_identified m cfg actors tasks conf j : config_reads m cfg actors tasks conf ->
  NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  0 <= j < Zlength tasks -> forall k fuel, 0 <= k <= j -> j < k + Z.of_nat fuel ->
  find_slot m cfg (id_of (Znth j tasks)) k fuel = j.
Proof.
  intros (_ & Cells) Unique Index k fuel. unfold ConfigTask.known_allocations in Unique. rewrite map_map in Unique.
  revert k. induction fuel as [|fuel IH]; intros k Start Fit; [lia|].
  destruct (Cells k ltac:(lia)) as (_ & Ptr & _). cbn [find_slot]. rewrite Ptr.
  unfold task_text, ConfigOwned.id_pointer. destruct (Pos.eq_dec _ _) as [Same|Ne].
  - eapply NoDup_Znth_inj with (l := map (fun e => id_of e) tasks); [exact Unique| | |];
      rewrite ?Zlength_map, ?Znth_map by lia; try lia; exact Same.
  - apply IH; [|lia]. assert (k <> j) by (intro Eq; subst k; exact (Ne eq_refl)). lia.
Qed.

Theorem task_read m cfg actors tasks conf cell j job : config_reads m cfg actors tasks conf ->
  NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) -> Zlength tasks <= 100 ->
  0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
  0 <= assigned_index (Input.pa_count conf) job < 32 ->
  Input.ordinal (read_actor m (actor_at cfg (assigned_index (Input.pa_count conf) job))) = Input.producer job ->
  Int.min_signed <= Input.task_value job <= Int.max_signed ->
  read_task m (actor_at cfg cell) (task_text tasks j) = job.
Proof.
  intros Reads Unique Len Range Match Owner Producer Value.
  pose proof (slot_identified _ _ _ _ _ _ Reads Unique Range 0 100%nat ltac:(lia) ltac:(lia)) as Find.
  destruct Reads as (_ & Cells). destruct (Cells j Range) as (Text & _ & Data).
  destruct (Data _ Match) as (_ & K & V & O).
  pose proof (id_read _ _ _ _ (proj1 (proj2 Match)) Text) as Id.
  change (read_id m (Vptr (id_of (Znth j tasks)) Ptrofs.zero) = Input.task_id job) in Id.
  change (read_task m (actor_at cfg cell) (Vptr (id_of (Znth j tasks)) Ptrofs.zero) = job).
  unfold actor_at at 1. unfold read_task. rewrite Find, K, V, O, Id. cbn [unsigned signed].
  rewrite Int.signed_repr by exact Value. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Producer. destruct job as [n kind p v]. destruct kind; reflexivity.
Qed.
