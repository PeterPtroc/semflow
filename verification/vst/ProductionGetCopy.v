From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ClightStackPrivate ProductionCFrame ProductionLockedView BufferClight BufferCheckExecution ProcessCore ProcessSequential
  ProductionBufferAppend ProductionBufferCheck ProductionBufferGet ProductionBufferOps ProductionBufferScan
  ProductionConsumerTask ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer ProcessPrivateStore WorkerGet.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* Read-only scans can discard the empty write relation. For the private
   copy each actual store retains the consumer's suspended stack. *)
Lemma private_mapped_view ge x n allowed s t b bytes k :
  x <> b -> (forall a, apart_cont below_main a k -> x <> a) -> copy_path ge x n allowed k s t ->
  import_shared (backing b bytes) (state_mem s) = Some (state_mem s) ->
  import_shared (backing b bytes) (state_mem t) = Some (state_mem t) /\
  Smallstep.star framed_view_step ge (s, backing b bytes) E0 (t, backing b bytes).
Proof.
  intros Apart Protected Path. induction Path as [s|s mid t (Step & Edit) Tail IH]; intro Import.
  - split; [exact Import|apply Smallstep.star_refl].
  - assert (Mid : import_shared (backing b bytes) (state_mem mid) = Some (state_mem mid)).
    { destruct Edit as [<-|[_ [<-|(ch & ofs & v & _ & _ & Permit & Store)]]]; try exact Import.
      exact (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Apart Store). }
    destruct (IH Mid) as (Last & More). split; [exact Last|].
    eapply Smallstep.star_left with (t1 := E0); [|exact More|reflexivity]. split.
    + eapply OrdinaryViewStep with (synchronized := state_mem s);
        [exact Import| |exact (shared_snapshot_round_trip _ _ _ Mid)].
      replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
    + cbn [fst snd]. intros fresh Sync a Safe whole _. rewrite Import in Sync. injection Sync as <-.
      destruct Edit as [<-|[Outer [<-|(ch & ofs & v & _ & _ & Permit & Store)]]]; try apply Mem.unchanged_on_refl.
      replace (with_mem s (state_mem s)) with s in Safe by now destruct s.
      eapply Mem.store_unchanged_on; [exact Store|]. intros off Bound [Eq _]. exact (Protected a (Outer a Safe) Eq).
Qed.

Lemma scan_view ge b n s t bytes : mapped_path ge b n (fun _ => False) s t ->
  import_shared (backing b bytes) (state_mem s) = Some (state_mem s) ->
  Smallstep.star framed_view_step ge (s, backing b bytes) E0 (t, backing b bytes).
Proof.
  intros Path. apply unchanged_view_path. induction Path as [s|s mid t [Step Edit] Tail IH]; [constructor|].
  econstructor 2; [split; [exact Step|]|exact IH]. destruct Edit as [Same|(? & ? & ? & _ & _ & Bad & _)]; tauto.
Qed.

Definition copied_item m x j after := exists id, Buffer.item_id j = ptr id /\
  task_stores m x 0 id (Buffer.lane_index (Buffer.item_b j)) (Int.signed (Buffer.item_value j))
    (Int64.unsigned (Buffer.item_owner j)) after.

Theorem mapped_get_copy ge k te jm b lane x total i live cap na nb F bytes :
  copy_layout ge -> x <> b -> (forall a, apart_cont below_main a k -> x <> a) -> scan_regs te b lane x total i -> 0 <= i < Zlength live -> Zlength live <= 32 ->
  buffer_words (m_dry jm) b cap na nb -> live_image (m_dry jm) b live ->
  import_shared (backing b bytes) (m_dry jm) = Some (m_dry jm) ->
  (memory_block Tsh 24 (ptr x) * F)%logic (m_phi jm) -> exists out,
    copied_item (m_dry jm) x (Znth i live) (m_dry out) /\ (local_task x (Znth i live) * F)%logic (m_phi out) /\
    buffer_words (m_dry out) b cap na nb /\ live_image (m_dry out) b live /\
    import_shared (backing b bytes) (m_dry out) = Some (m_dry out) /\
    Smallstep.star framed_view_step ge (get_copy k te (m_dry jm), backing b bytes) E0
      (get_copied k te (m_dry out), backing b bytes).
Proof.
  intros Layout Apart Protected ((Buf & Typ & Task) & Total & Ix) Range Limit (Cap & Na & Nb) Slots Import Own.
  destruct (Slots i Range) as (id & Id & Cells).
  destruct (store_local_task jm x id (Znth i live) F Id Own) as (out & Copy & Frame).
  destruct (task_stores_effect _ _ _ _ _ _ _ _ Copy) as (_ & Keep & _).
  exists out. refine (conj (ex_intro _ id (conj Id Copy)) (conj Frame _)). split.
  { repeat split; (eapply Mem.load_unchanged_on; [exact Keep|intros; left; congruence|assumption]). }
  split.
  { intros r R. destruct (Slots r R) as (other & Eq & Image). exists other. split; [exact Eq|].
    eapply keep_task_image; [exact Keep|intros; left; congruence|exact Image]. }
  apply (private_mapped_view ge x 24 (copy_values id) (get_copy k te (m_dry jm)) (get_copied k te (m_dry out)) b bytes
    (Kcall None WorkerGet.scoped_get empty_env te (Kseq get_after_copy k)));
    [exact Apart|intros a [_ Outer]; exact (Protected a Outer)| |exact Import].
  unfold get_copy, get_copied.
  eapply stack_copy_call with (src := b) (x := slot_pos i) (y := 0);
    [exact Layout|unfold slot_pos; lia|unfold slot_pos; rep_lia|lia|rep_lia|lia|left; congruence
    |exact Cells|exact Copy|reflexivity|reflexivity|apply eval_Etempvar; exact Task|].
  eapply eval_slot; [exact Layout|exact Buf|reflexivity|lia|now apply eval_Etempvar].
Qed.
