From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto unfold_data_at.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ConfigActors ProductionCollectFinish ProductionCollectLoop ProductionCsvRecord
  ProductionFairCollection ProductionFormat ProductionFormatLiterals ProductionMainChildren ProductionMainHeader
  ProductionPublicRows ProductionPublicText ProductionTraceStorage ProductionWorkerDispatch.
From SemFlow Require ConfigLibc ConfigReadPrefix ConfigTask ConfigWords ProcessFork ProductionConfigStorage
  ProgramLink TraceClight WritevMemory.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Open Scope logic_derives.

Local Lemma room : (TT * TT)%logic = (TT : mpred).
Proof. apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). Qed.

Lemma actor_name_read jm cfg actors i R : 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  valid_actor (Znth i actors) -> (actor_table actors (Vptr cfg Ptrofs.zero) * R)%logic (m_phi jm) ->
  ConfigLibc.dry_cstring (m_dry jm) (actor_at cfg i) (actor_bytes (Znth i actors)).
Proof.
  intros Index Size Valid Own. unfold actor_table in Own. rewrite (expose_actor _ _ _ Index),
    (ProductionConfigStorage.vacant_actor_address cfg i ltac:(lia)) in Own.
  set (current := Znth i actors) in *. set (ap := actor_at cfg i).
  assert (Field : data_at Tsh t_actor (actor_rep current) ap |--
      (field_at Tsh t_actor name_path (map Vubyte (actor_name_bytes current ++ [Byte.zero])) ap * TT)%logic).
  { unfold_data_at (data_at Tsh t_actor (actor_rep current) ap).
    unfold name_path. cbn [actor_rep fst snd].
    rewrite SeparationLogic.derives_eq. intros phi (left & right & Joined & Name & Rest).
    exists left,right. exact (conj Joined (conj Name I)). }
  assert (Names : (field_at Tsh t_actor name_path (map Vubyte (actor_name_bytes current ++ [Byte.zero])) ap * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    change (Vptr cfg (Ptrofs.repr (40 + 20 * i))) with ap. sep_apply Field. rewrite <- room at 2. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh t_actor name_path _ _) Names)
    as (name_part & name_rest & _ & [NameFit _] & _).
  rewrite actor_name_as_cstring in Names by exact Valid.
  unfold name_pointer in Names. rewrite field_compatible_field_address in Names by exact NameFit.
  change (nested_field_offset t_actor name_path) with 0 in Names.
  unfold ap,actor_at in Names. rewrite offset_val_zero_Vptr in Names.
  exact (ConfigLibc.owned_cstring_load jm _ _ _ _ readable_share_top Names).
Qed.

Definition format_inputs program cfg actors tasks m :=
  (forall i, 0 <= i < Zlength actors -> ConfigLibc.dry_cstring m (actor_at cfg i) (actor_bytes (Znth i actors))) /\
  (forall id key, id_source program tasks id key -> ConfigLibc.dry_cstring m id key).

Theorem main_format_inputs program call run conf records c start finish n sid actors tasks ids jm F :
  ProgramLink.linked = Some program -> launched program call run conf records c start finish n sid actors tasks ids ->
  (main_frame c sid conf actors tasks * F)%logic (m_phi jm) ->
  format_inputs program (config_addr c) actors tasks (m_dry jm).
Proof.
  intros Link Launch Own.
  pose proof (main_trace_image _ _ _ _ _ _ jm _ Link Own) as Image.
  unfold main_frame,caller_post,workload_resources in Own.
  destruct (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as (Tokens & Listed & _ & Order & _).
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [[_ Size] Valid].
  split.
  - intros i Index. apply actor_name_read with (R := TT); [exact Index|exact Size|now apply Forall_Znth|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - intros id key [(j & Range & -> & ->)|(d & Found & -> & ->)].
    + assert (Text : (ConfigTask.task_texts tasks * TT)%logic (m_phi jm)).
      { rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
      exact (proj1 (Forall_Znth _ _) (ProcessFork.task_texts_in_memory jm _ _ Text) j Range).
    + destruct (trace_literal _ _ _ TraceClight.___stringlit_1 [dash] Link Image (or_introl eq_refl)) as [At Read].
      unfold dash_symbol in Found. rewrite Found in At. injection At as Eq. rewrite Eq. exact Read.
Qed.
