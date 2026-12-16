From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionClosedImages ProductionControl ProductionExecution
  ProductionInitialPool ProductionIntervalPool ProductionPublicImage ProductionPublicText ProductionPutSource
  ProductionQueuePool ProductionRootKernel ProductionRunningPool ProductionSpawn ScalarImage.
From SemFlow Require Input ProductionComposition SharedInit.

Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Theorem public_input_image program b cfg tasks ep m :
  scalar_image m b -> ProductionMainChildren.mapped_inputs program b cfg tasks ep m -> Mem.inject (public_image program b cfg tasks) m m.
Proof.
  intros Back (before & (_ & (Valid & Cells) & Dash & Text) & Publish & _).
  apply closed_images_inject. intros a Selected.
  apply public_selected in Selected as [<-|Read]; [now apply scalar_closed_block|].
  apply Publish; [apply public_selected; now left|].
  apply public_member in Read as [->|[D|(e & Member & ->)]]; [|now apply Dash|now apply Text].
  split; [exact Valid|]. intros z a ofs q i Perm Cell. specialize (Cells _ _ _ _ _ Perm Cell).
  destruct (in_dec _ _ _) as [Inside|]; [|discriminate Cells]. apply public_selected. right.
  apply public_member. right. right. apply in_map_iff in Inside as (e & <- & InTask). exists e. now split.
Qed.

(* Take the closure witness from the actual root control. This pins the
   common memory to the same snapshot used for the initialized queue. *)
Theorem public_origin program call conf records tasks cfg s b sid :
  ProductionComposition.valid_invocation call conf records -> pool_origin call conf records s b sid ->
  (forall ep st, current_process s (root_pid call) = Some (process None ep (Running st)) ->
    ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st)) ->
  initial_pool conf records tasks s b sid /\ exists bytes common,
    Z.of_nat (length bytes) = SharedInit.shared_size /\
    queue_view conf tasks b bytes (Input.capacity conf) 0 0 [] /\
    projected_state (public_pool program b cfg tasks) b bytes b common s /\
    import_shared (backing b bytes) common = Some common /\
    Mem.inject (public_image program b cfg tasks) common common.
Proof.
  intros Valid Origin Inputs. pose proof (origin_initial_pool _ _ _ tasks _ _ _ Valid Origin) as Initial.
  split; [exact Initial|]. destruct Origin as (Full & Sem & Lock & bytes & jm & ep & st & Only & Memory & Map & Import & Image & Owned).
  assert (Root : current_process s (root_pid call) = Some (process None ep (Running st))).
  { unfold current_process. unfold root_alone in Only. now rewrite Only, PTree.gss. }
  specialize (Inputs _ _ Root). rewrite Memory in Inputs.
  pose proof (public_input_image _ b _ _ _ _ Image Inputs) as Inj.
  destruct Initial as (_ & _ & _ & old & m & View & Size & _ & Queue & _). rewrite Map in View. injection View as <-.
  exists bytes, (m_dry jm). refine (conj Size (conj Queue (conj _ (conj Import Inj)))).
  destruct Full as (Attached & _ & Rights). refine (conj Attached (conj Map (conj _ _))); [now rewrite Size|].
  intros who p src Found Run. destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found) as [_ ->].
  cbn [life] in Run. injection Run as <-. split; [apply public_backing|]. exists (m_dry jm). now rewrite Memory.
Qed.

Lemma projected_control j b bytes target common s pid parent ep base c synced :
  projected_state j b bytes target common s -> at_control pid parent ep b base c s ->
  (forall m, state_mem (c m) = m) -> import_shared (backing b bytes) base = Some synced ->
  Mem.inject (j pid) synced common.
Proof.
  intros (Attached & Map & Rights & Images) At Mem Import.
  assert (View : visible_mapping s (Some pid) = backing b bytes) by
    (unfold visible_mapping, uses_shared_view; now rewrite Attached).
  destruct (control_import _ _ _ _ _ _ _ _ _ At Mem View Import) as (p & st & Found & Live & Read).
  destruct (Images _ _ _ Found Live) as (_ & m & Sync & Inj). rewrite Read in Sync. now injection Sync as <-.
Qed.

Theorem projected_allocation j b bytes target common s pid parent ep base c synced lo hi after x :
  projected_state j b bytes target common s -> at_control pid parent ep b base c s ->
  (forall m, state_mem (c m) = m) -> import_shared (backing b bytes) base = Some synced ->
  Mem.alloc synced lo hi = (after,x) -> j pid x = None.
Proof.
  intros State At Mem Import Alloc. pose proof (projected_control _ _ _ _ _ _ _ _ _ _ _ _ State At Mem Import) as Inj.
  exact (Mem.mi_freeblocks _ _ _ Inj x (Mem.fresh_block_alloc _ _ _ _ _ Alloc)).
Qed.
