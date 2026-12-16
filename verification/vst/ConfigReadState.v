From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigActors ConfigDelay ConfigInit ConfigTask ConfigDispatch
  ConfigReadPrefix ConfigReadFields ConfigReadAssembly ConfigReadCommit.
From SemFlow Require ConfigWords ConfigId Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Definition phase_capacity prefix := match prefix with
  | BeforeHeader => vord 0 | AfterHeader conf _ _ _ => vord (Input.capacity conf) end.
Definition phase_counts prefix := match prefix with
  | BeforeHeader => [] | AfterHeader conf _ _ _ => configuration_counts conf end.
Definition phase_actors prefix := match prefix with
  | BeforeHeader => [] | AfterHeader _ _ actors _ => actors end.
Definition phase_tasks prefix := match prefix with
  | BeforeHeader => [] | AfterHeader _ _ _ entries => entries end.
Definition phase_ids prefix := known_allocations (phase_tasks prefix).
Definition phase_ledger prefix base saved := (base ++ map storage saved) ++ phase_ids prefix.

Definition invalid_config gv := literal_text gv ___stringlit_14 "invalid CONFIG"%string.
Definition invalid_delay gv := literal_text gv ___stringlit_15 "invalid DELAY"%string.
Definition parser_literals gv := [setup_literals gv; type_literals gv; ConfigId.id_literals gv;
                                   task_diagnostics gv; invalid_config gv; invalid_delay gv].
Definition config_cells cfg k counts actors tasks :=
  [capacity_field cfg k; counts_field counts cfg; actor_table actors cfg; vacant_actors (Zlength actors) cfg;
   task_table tasks cfg; task_texts tasks].
Definition phase_cells cfg gv prefix :=
  config_cells cfg (phase_capacity prefix) (phase_counts prefix) (phase_actors prefix) (phase_tasks prefix)
  ++ parser_literals gv.

(* Each dispatch arm borrows a different set of Config fields. These are
   the disjoint pieces held by the reader across that call. *)
Definition record_frame cfg gv prefix req := match req with
  | Setup _ _ _ _ _ _ => [task_table (phase_tasks prefix) cfg; task_texts (phase_tasks prefix);
                         type_literals gv; ConfigId.id_literals gv; task_diagnostics gv; invalid_delay gv]
  | SetDelay _ _ _ _ _ => [capacity_field cfg (phase_capacity prefix); counts_field (phase_counts prefix) cfg;
                          vacant_actors (Zlength (phase_actors prefix)) cfg;
                          task_table (phase_tasks prefix) cfg; task_texts (phase_tasks prefix);
                          setup_literals gv; type_literals gv; ConfigId.id_literals gv; task_diagnostics gv; invalid_config gv]
  | AddTask _ _ _ _ _ _ _ _ => [capacity_field cfg (phase_capacity prefix); actor_table (phase_actors prefix) cfg;
                                vacant_actors (Zlength (phase_actors prefix)) cfg;
                                setup_literals gv; invalid_config gv; invalid_delay gv]
  end.
Definition dispatch_base prefix req base := match req with
  | AddTask _ _ _ _ _ _ _ _ => base | _ => base ++ phase_ids prefix end.

Lemma counts_field_for_task conf cfg : counts_field (configuration_counts conf) cfg =
  group_counts (pa conf) (pb conf) (ca conf) (cb conf) cfg.
Proof. reflexivity. Qed.

Lemma before_record_heap base saved known :
  heap_ids ((base ++ map storage saved) ++ known) = heap_ids ((base ++ known) ++ map storage saved).
Proof. apply heap_ids_permutation. rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_comm. Qed.

Theorem record_partition_from_phase cfg gv prefix req base saved :
  reader_request prefix req -> task_other_matches req (base ++ map storage saved) ->
  (fold_right_sepcon (phase_cells cfg gv prefix) * heap_ids (phase_ledger prefix base saved))%logic =
  fold_right_sepcon (record_state cfg gv req ++ diagnostic gv req ++
    caller_heap req (dispatch_base prefix req base ++ map storage saved) ++ record_frame cfg gv prefix req).
Proof.
  intros Request Heap. destruct Request; cbn [task_other_matches] in Heap.
  all: unfold phase_cells, phase_ledger, phase_ids, config_cells, parser_literals, invalid_config, invalid_delay.
  all: cbn [phase_capacity phase_counts phase_actors phase_tasks dispatch_base record_state diagnostic caller_heap record_frame].
  all: unfold building, task_state, invalid_config, invalid_delay.
  - change (known_allocations []) with (@nil IdAllocation). repeat rewrite app_nil_r.
    cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - rewrite before_record_heap. cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - rewrite Heap, counts_field_for_task. cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
Qed.

Definition reply_updates_phase prior reply next := match prior, reply with
  | BeforeHeader, SetupReply (Some conf) _ _ => next = AfterHeader conf [] (init_actors 0 (configuration_counts conf)) []
  | AfterHeader conf history actors entries, DelayReply (Some (i, start, work)) =>
      next = AfterHeader conf (history ++ [Input.DelayOf (actor_key (Znth i actors)) (Input.delay start work)])
              (delay_actors actors (Some (i, start, work))) entries
  | AfterHeader conf history actors entries, TaskReply (Added new_entry) =>
      exists j, next = AfterHeader conf (history ++ [Input.Assigned j]) actors (entries ++ [new_entry])
  | _, _ => False
  end.

Theorem successful_dispatch_updates_phase gv accepted prefix req reply :
  reader_request prefix req -> record_reply_ok req reply -> record_report gv reply = None ->
  reply_refines_prefix accepted prefix req reply ->
  exists next, reply_updates_phase prefix reply next /\ configured next = true /\
    prefix_matches (accepted ++ record_words req) next.
Proof.
  intros Request Reply Report [Refines _]. destruct Request.
  all: destruct reply as [[returned_conf |] cap_value counts | [[[changed_index updated_start] updated_work] |] | [why | | task]];
       cbn [record_reply_ok record_report] in *; try contradiction; try discriminate.
  - eexists; split; [reflexivity | exact (conj eq_refl Refines)].
  - eexists; split; [reflexivity | exact (conj eq_refl Refines)].
  - destruct Refines as (j & Next). eexists; split; [exists j; reflexivity | exact (conj eq_refl Next)].
Qed.

Theorem record_partition_after_success cfg gv prefix req reply next base :
  reader_request prefix req -> record_reply_ok req reply -> reply_updates_phase prefix reply next ->
  fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req ++ record_frame cfg gv prefix req) =
    fold_right_sepcon (phase_cells cfg gv next) /\
  dispatch_base prefix req base ++ committed_ids req reply = base ++ phase_ids next.
Proof.
  intros Request Reply Next. destruct Request.
  all: destruct reply as [[returned_conf |] cap_value counts | [[[changed_index updated_start] updated_work] |] | [why | | task]];
       cbn [reply_updates_phase record_reply_ok] in *; try contradiction.
  - destruct Reply as (_ & -> & ->). subst next.
    unfold phase_cells, phase_ids, config_cells, record_after_cell, parser_literals, final_record_state, building,
      invalid_config, invalid_delay. cbn [diagnostic record_frame dispatch_base phase_actors phase_capacity phase_counts
        phase_tasks committed_ids].
    split; [cbn [app fold_right_sepcon]; apply pred_ext; cancel; apply derives_refl | now rewrite app_nil_r].
  - assert (Zlength (delay_actors actors (Some (changed_index, updated_start, updated_work))) = Zlength actors) as Length.
    { cbn [delay_actors]. apply Zlength_upd_Znth. }
    subst next. unfold phase_cells, phase_ids, config_cells, record_after_cell, parser_literals, final_record_state,
      invalid_config, invalid_delay. cbn [diagnostic record_frame dispatch_base phase_actors phase_capacity phase_counts
        phase_tasks committed_ids].
    split; [rewrite Length; cbn [app fold_right_sepcon]; apply pred_ext; cancel; apply derives_refl | now rewrite app_nil_r].
  - destruct Next as (j & ->). unfold phase_cells, phase_ids, config_cells, record_after_cell,
      parser_literals, task_without_ledger.
    cbn [diagnostic record_frame dispatch_base phase_actors phase_capacity phase_counts phase_tasks committed_ids reply_tasks].
    split; [rewrite counts_field_for_task; cbn [app fold_right_sepcon]; apply pred_ext; cancel; apply derives_refl | reflexivity].
Qed.

(* CONFIG can have initialized a strict prefix of its actors before a
   malformed field is discovered. The task table is still unchanged. *)
Definition setup_rejected_cells cfg prefix reply := match prefix, reply with
  | BeforeHeader, SetupReply None k counts => config_cells cfg k counts (init_actors 0 counts) []
  | _, _ => config_cells cfg (phase_capacity prefix) (phase_counts prefix) (phase_actors prefix) (phase_tasks prefix)
  end.

Definition rejects_record reply := grammar_rejection reply \/ reply = TaskReply NoMemory.

Theorem record_partition_after_rejection cfg gv prefix req reply base saved :
  reader_request prefix req -> record_reply_ok req reply -> record_report gv reply <> None ->
  rejects_record reply /\
  fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req ++ record_frame cfg gv prefix req) =
    fold_right_sepcon (setup_rejected_cells cfg prefix reply ++ parser_literals gv) /\
  heap_ids ((dispatch_base prefix req base ++ map storage saved) ++ committed_ids req reply) =
    heap_ids (phase_ledger prefix base saved).
Proof.
  intros Request Reply Rejected. destruct Request.
  all: destruct reply as [[returned_conf |] cap_value counts | [[[changed_index updated_start] updated_work] |] | [why | | task]];
       cbn [record_reply_ok record_report] in *; try contradiction.
  all: try solve [exfalso; apply Rejected; reflexivity].
  all: unfold rejects_record, phase_ledger, phase_ids, config_cells, parser_literals, record_after_cell,
      final_record_state, task_without_ledger, building, invalid_config, invalid_delay;
    cbn [grammar_rejection setup_rejected_cells diagnostic record_frame dispatch_base phase_actors phase_capacity
         phase_counts phase_tasks committed_ids delay_actors reply_tasks].
  all: unfold config_cells, invalid_config, invalid_delay.

  all: split; [auto | split].
  - cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - now rewrite !app_nil_r.
  - cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - rewrite app_nil_r. symmetry; apply before_record_heap.
  - rewrite counts_field_for_task. cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - reflexivity.
  - rewrite counts_field_for_task. cbn [app fold_right_sepcon]. apply pred_ext; cancel; apply derives_refl.
  - reflexivity.
Qed.
