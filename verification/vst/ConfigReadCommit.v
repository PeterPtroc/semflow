From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigDispatch ConfigReadStart ConfigReadFields ConfigReadRecords
  ConfigReadPrefix ConfigReadAssembly ConfigReadClose ConfigReadAdvance ConfigReadInvariant.
From SemFlow Require ConfigInit ConfigTask ConfigWords ConfigNumber ConfigId ConfigActors Input.
Import ConfigTask (TaskEntry, known_allocations, reply_tasks, word_at, task_table, task_texts, group_counts, type_literals, task_diagnostics).
#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Lemma fields_in_advance_context : tycontext_sub fields_context advance_context.
Proof.
  unfold advance_context, advance_specs, fields_context.
  change ([ConfigTask.strdup_spec; malloc_free_spec] ++ select_record_specs) with
    ([ConfigTask.strdup_spec] ++ ([malloc_free_spec] ++ select_record_specs)).
  eapply tycontext_sub_trans with
    (Delta2 := func_tycontext f_config_read ConfigWords.Vprog ([malloc_free_spec] ++ select_record_specs) nil).
  - apply tycontext_sub_Gprog_app1.
    + constructor; [cbn; tauto | constructor].
    + apply ids_distinct_norepet. vm_compute. reflexivity.
  - apply tycontext_sub_Gprog_app2; [|exact advance_names].
    apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

(* The record parser itself owns the heap table on the TASK branch. On
   CONFIG and DELAY the caller frames it across the parser call. *)
Definition caller_heap req ids := match req with
  | AddTask _ _ _ _ _ _ _ _ => [] | _ => [heap_ids ids] end.
Definition task_other_matches req ids := match req with
  | AddTask _ _ other _ _ _ _ _ => other = ids | _ => True end.

Definition committed_ids req reply := match req, reply with
  | AddTask _ tasks _ _ _ _ _ _, TaskReply r => known_allocations (reply_tasks tasks r)
  | _, _ => [] end.

Definition task_without_ledger cfg gv conf entries :=
  [task_table entries cfg; task_texts entries;
   group_counts (pa conf) (pb conf) (ca conf) (cb conf) cfg;
   type_literals gv; ConfigId.id_literals gv; task_diagnostics gv].

Definition record_after_cell cfg gv req reply := match req, reply with
  | AddTask conf tasks _ _ _ _ _ _, TaskReply r => task_without_ledger cfg gv conf (reply_tasks tasks r)
  | _, _ => final_record_state cfg gv req reply end.

Definition diagnostic_bytes text := ConfigWords.bytes text.
Definition record_report (gv : globals) reply := match reply with
  | SetupReply None _ _ => Some (gv ___stringlit_14, diagnostic_bytes "invalid CONFIG"%string)
  | DelayReply None => Some (gv ___stringlit_15, diagnostic_bytes "invalid DELAY"%string)
  | TaskReply ConfigTask.NoMemory => Some (gv ___stringlit_10, diagnostic_bytes "cannot allocate task ID"%string)
  | TaskReply (ConfigTask.Reject why) => Some (gv (ConfigTask.rejection_literal why), diagnostic_bytes
      (match why with ConfigTask.TooMany => "too many tasks"%string
          | ConfigTask.BadType => "invalid task type"%string
          | ConfigTask.BadNumbers => "invalid producer or value"%string
          | ConfigTask.BadId => "task ID must be a positive decimal integer"%string
          | ConfigTask.Duplicate => "duplicate task ID"%string end))
  | _ => None end.

Lemma record_report_pointer gv reply : report_pointer (record_report gv reply) = record_result gv reply.
Proof. destruct reply as [[? |] ? ? | [? |] | []]; reflexivity. Qed.

Definition saved_slots p saved tail := data_at Tsh field_array (field_slots (map storage saved) tail) p.

Lemma request_array saved req tail p : words req = map saved_word saved ->
  full_fields Tsh p req tail = saved_slots p saved tail.
Proof. unfold full_fields, saved_slots, field_slots. intro Words. now rewrite Words, word_addresses_are_allocations. Qed.

Lemma request_string_resources saved req : words req = map saved_word saved ->
  fold_right_sepcon (map (word_at Tsh) (words req)) = saved_texts saved.
Proof. unfold saved_texts. intro Words. now rewrite Words, map_map. Qed.

Lemma saved_field_sizes saved : Forall saved_extent saved -> Forall (fun a => 0 < id_size a) (map storage saved).
Proof. induction 1; cbn [map]; constructor; auto. unfold saved_extent in H. rewrite H. pose proof (Zlength_nonneg (ConfigNumber.token_bytes (text x))); lia. Qed.

Lemma parser_ledger_separated cfg gv req reply all :
  task_other_matches req all -> record_reply_ok req reply ->
  fold_right_sepcon (final_record_state cfg gv req reply ++ caller_heap req all) =
  (fold_right_sepcon (record_after_cell cfg gv req reply) * heap_ids (all ++ committed_ids req reply))%logic.
Proof.
  destruct req; destruct reply; cbn [task_other_matches record_reply_ok] in *; intros Own Reply; try contradiction;
    cbn [record_after_cell committed_ids caller_heap]; rewrite fold_right_sepcon_app.
  - rewrite app_nil_r. cbn [fold_right_sepcon]. now rewrite sepcon_emp.
  - rewrite app_nil_r. cbn [fold_right_sepcon]. now rewrite sepcon_emp.
  - unfold final_record_state, task_state, task_without_ledger. rewrite Own.
    cbn [fold_right_sepcon]. apply pred_ext; cancel.
Qed.

Lemma report_partition cfg gv req reply : record_reply_ok req reply ->
  exists rest : mpred,
    fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req) =
    (report_string (record_report gv reply) * rest)%logic.
Proof.
  destruct req; destruct reply as [[returned_conf |] cap_value counts | [delay_result |] | [why | | task]];
    cbn [record_reply_ok] in *; intro Reply; try contradiction.
  all: try solve [eexists _; change (report_string (record_report gv _)) with emp; now rewrite emp_sepcon].
  all: try destruct why.
  all: cbn [record_after_cell final_record_state record_report diagnostic task_without_ledger report_string
             task_diagnostics ConfigTask.rejection_literal fold_right_sepcon app].
  all: unfold diagnostic_bytes, ConfigTask.literal_text.
  all: eexists _; apply pred_ext; cancel; apply derives_refl.
Qed.

Definition call_ledger cfg p gv ep e req reply saved tail base :=
  [saved_slots p saved tail; ConfigNumber.errno_at ep e; saved_texts saved;
   fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req);
   heap_ids ((base ++ map storage saved) ++ committed_ids req reply)].

Definition record_handler := Ssequence commit_record after_record_statement.

Definition finish_guard (x : statement * statement * statement * statement * statement) :=
  let '(_, _, _, _, finish) := x in finish.
Theorem record_handler_generated :
  finish_guard (hd (Sskip, Sskip, Sskip, Sskip, Sskip) (find_advance_block (fn_body f_config_read))) =
  Sifthenelse count_expr record_handler Sskip.
Proof. reflexivity. Qed.

Definition handler_normal cfg p gv ep accepted prefix req saved tail base :=
  (EX reply : RecordReply, EX e : int,
    PROP (record_report gv reply = None; record_reply_ok req reply; reply_refines_prefix accepted prefix req reply)
    LOCAL (temp _error nullval; temp _count (size_word 0); temp _has_config (Val.of_bool true))
    SEP (saved_slots p saved tail; ConfigNumber.errno_at ep e;
         fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req);
         heap_ids (base ++ committed_ids req reply)))%assert.

Definition handler_break cfg p gv ep accepted prefix req saved tail base :=
  (EX reply : RecordReply, EX e : int,
    PROP (record_report gv reply <> None; record_reply_ok req reply; reply_refines_prefix accepted prefix req reply)
    LOCAL (temp _error (record_result gv reply); temp _count (size_word (Zlength saved)))
    SEP (saved_slots p saved tail; ConfigNumber.errno_at ep e;
         fold_right_sepcon (record_after_cell cfg gv req reply ++ diagnostic gv req);
         heap_ids ((base ++ map storage saved) ++ committed_ids req reply); owned (map storage saved)))%assert.

Definition handler_pre cfg p gv ep e req saved tail base :=
  (PROP () LOCAL (lvar _fields field_array p; temp _config cfg; temp _count (size_word (width req)); gvars gv)
   (SEPx (full_fields Tsh p req tail :: record_state cfg gv req ++ ConfigNumber.errno_at ep e ::
      map (word_at Tsh) (words req) ++ diagnostic gv req ++ caller_heap req (base ++ map storage saved))))%assert.

Theorem config_read_commits_and_handles_result {Espec : OracleKind} cfg p gv ep err accepted prefix req saved tail base :
  Zlength tail = 6 - width req -> words req = map saved_word saved ->
  prefix_matches accepted prefix -> reader_request prefix req -> Forall no_space (words req) ->
  Forall saved_extent saved -> task_other_matches req (base ++ map storage saved) ->
  semax advance_context (handler_pre cfg p gv ep err req saved tail base) record_handler
    {| RA_normal := handler_normal cfg p gv ep accepted prefix req saved tail base;
       RA_break := handler_break cfg p gv ep accepted prefix req saved tail base;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros Tail Words Prefix Request Spacing Sizes Other.
  assert (Count : Zlength saved = width req) by (rewrite <- record_width_matches_words, Words, Zlength_map; reflexivity).
  assert (Slots : Zlength (field_slots (map storage saved) tail) = 6).
  { unfold field_slots. rewrite Zlength_app, !Zlength_map. lia. }
  unfold record_handler.
  eapply semax_seq with (Q := (EX reply : RecordReply, EX e : int,
    PROP (record_reply_ok req reply; reply_refines_prefix accepted prefix req reply)
    LOCAL (temp _error (record_result gv reply); lvar _fields field_array p; temp _count (size_word (Zlength saved)))
    (SEPx (call_ledger cfg p gv ep e req reply saved tail base)))%assert).
  - pose proof (@config_read_commit_refines Espec cfg p Tsh ep err gv accepted prefix req tail Tail Prefix Request Spacing) as Commit.
    rewrite record_calls_generated in Commit. cbn [nth] in Commit.
    eapply semax_Delta_subsumption in Commit; [|exact records_in_advance_context].
    set (Qf := @nil localdef). set (Rf := caller_heap req (base ++ map storage saved)).
    assert (Closed : closed_wrt_modvars commit_record (LOCALx Qf (SEPx Rf)))
      by (unfold commit_record, Qf; auto 50 with closed).
    pose proof (semax_frame _ _ _ _ _ Closed Commit) as CommitFramed.
    eapply semax_pre_post; [| | | | |exact CommitFramed].
    + rewrite <- frame_locals_and_resources. unfold Qf, Rf, handler_pre. rewrite app_nil_r.
      repeat (progress cbn [app] || rewrite <- app_assoc). entailer!.
    + cbn [overridePost RA_normal frame_ret_assert normal_ret_assert]. rewrite !exp_sepcon1.
      Intros reply e. rewrite <- frame_locals_and_resources. Exists reply e.
      unfold Qf, Rf, call_ledger. rewrite app_nil_r.
      (* Expose the record, field strings, diagnostic and heap as separate
         groups. The groups survive the same call on all three branches. *)
      rewrite <- Count, (request_array saved req tail p Words).
      cbn [app]. entailer!.
      eapply derives_trans with (Q := (fold_right_sepcon
        (final_record_state cfg gv req reply ++ caller_heap req (base ++ map storage saved)) *
        ConfigNumber.errno_at ep e * saved_texts saved * fold_right_sepcon (diagnostic gv req))%logic).
      * repeat (progress cbn [fold_right_sepcon] || rewrite fold_right_sepcon_app).
        rewrite (request_string_resources saved req Words). cancel.
      * rewrite (parser_ledger_separated cfg gv req reply _ Other ltac:(assumption)).
        rewrite !fold_right_sepcon_app. cancel.
    + cbn [overridePost RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [overridePost RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro u. cbn [overridePost RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - Intros reply e. Intros.
    pose proof (@config_read_releases_accepted_record Espec p (map storage saved) tail base (committed_ids req reply)
      (record_report gv reply) Slots (saved_field_sizes saved Sizes)) as Handle.
    cbn zeta in Handle. rewrite after_record_generated, Zlength_map in Handle. cbn [hd] in Handle.
    eapply semax_Delta_subsumption in Handle; [|exact fields_in_advance_context].
    destruct (report_partition cfg gv req reply ltac:(assumption)) as [rest Diagnostic].
    set (Qf := @nil localdef). set (Rf := [ConfigNumber.errno_at ep e; rest]).
    assert (Closed : closed_wrt_modvars after_record_statement (LOCALx Qf (SEPx Rf)))
      by (unfold after_record_statement, check_record, accept_record, field_cleanup, Qf; auto 50 with closed).
    pose proof (semax_frame _ _ _ _ _ Closed Handle) as HandleFramed.
    eapply semax_pre_post; [| | | | |exact HandleFramed].
    + rewrite <- frame_locals_and_resources. unfold Qf, Rf, call_ledger, saved_slots.
      rewrite app_nil_r, Diagnostic, record_report_pointer. cbn [app]. repeat progress flatten_sepcon_in_SEP. entailer!.
      sep_apply (saved_texts_can_be_released saved Sizes). cancel.
    + cbn [RA_normal frame_ret_assert]. rewrite <- frame_locals_and_resources. unfold Qf, Rf.
      unfold handler_normal, saved_slots. cbn [app]. Intros. Exists reply e.
      rewrite Diagnostic. match goal with Eq : record_report _ _ = None |- _ => rewrite Eq end. cbn [report_string]. rewrite emp_sepcon. entailer!.
    + cbn [RA_break frame_ret_assert]. rewrite <- frame_locals_and_resources. unfold Qf, Rf.
      unfold handler_break, saved_slots. cbn [app]. Intros. Exists reply e.
      rewrite Diagnostic, record_report_pointer. repeat progress flatten_sepcon_in_SEP. entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro u. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
