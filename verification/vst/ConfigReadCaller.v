From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadStart ConfigReadExit
  ConfigReadPrefix ConfigReadReject ConfigReadState ConfigReadEOF ConfigReadIO ConfigReadFields
  ConfigScan ConfigReadAssembly ConfigReadAdvance ConfigReadWord ConfigTokenizer ConfigDispatch ConfigOwned ConfigTask.
From SemFlow Require ConfigWords ConfigNumber ConfigInit ConfigActors Input.

#[local] Existing Instance ConfigWords.CompSpecs.

Lemma reader_prefix_task_table_bounds tokens phase :
  prefix_matches tokens phase ->
  0 <= Zlength (phase_tasks phase) <= 100 /\ Forall entry_extent (phase_tasks phase).
Proof.
  intro Prefix.
  destruct phase as [|conf records actors entries]; cbn [phase_tasks prefix_matches] in *.
  - rewrite Zlength_nil. split; [lia | constructor].
  - destruct Prefix as (Grammar & _ & _ & _ & Entries & Extents).
    pose proof (configuration_bounds _ _ _ Grammar) as [_ Bound].
    apply Forall2_length in Entries. rewrite Zlength_correct, Entries. split; [lia | exact Extents].
Qed.

Theorem reader_exit_task_table_bounds gv initial state phase saved reason :
  reader_exit_evidence gv initial state phase saved reason ->
  0 <= Zlength (phase_tasks phase) <= 100 /\ Forall entry_extent (phase_tasks phase).
Proof. intro Exit. destruct Exit; eauto using reader_prefix_task_table_bounds. Qed.

Lemma split_config_task_cells cfg capacity counts actors tasks tail :
  exists frame : mpred, fold_right_sepcon (config_cells cfg capacity counts actors tasks ++ tail) =
    (task_table tasks cfg * (task_texts tasks * frame))%logic.
Proof.
  eexists (fold_right_sepcon [ConfigInit.capacity_field cfg capacity; ConfigInit.counts_field counts cfg;
    ConfigActors.actor_table actors cfg; ConfigInit.vacant_actors (Zlength actors) cfg; fold_right_sepcon tail]).
  unfold config_cells. cbn [app fold_right_sepcon]. apply pred_ext; cancel.
Qed.

(* Even a rejected CONFIG that initialized only some actor fields retains
   the same task table and ID ownership. *)
Lemma stopped_parser_task_cells cfg gv phase reason :
  exists frame : mpred, fold_right_sepcon (stopped_config cfg gv phase reason) =
    (task_table (phase_tasks phase) cfg * (task_texts (phase_tasks phase) * frame))%logic.
Proof.
  destruct reason as [why | | [fail raw | req reply]];
    cbn [stopped_config rejection_phase_cells];
    try (unfold phase_cells; apply split_config_task_cells).
  destruct phase; destruct reply as [[[] |] k counts | changed | task];
    cbn [setup_rejected_cells phase_tasks]; apply split_config_task_cells.
Qed.

Section CallerFrame.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation) (initial : InputStream).

Definition reader_caller_receipt v : assert :=
  (EX state : InputStream, EX phase : ReaderPrefix, EX saved : list SavedField, EX reason : ReaderStop,
   EX e : int, EX log : list DiagnosticAttempt, EX frame : mpred,
   !! (reader_exit_evidence gv initial state phase saved reason /\ v = Some (Vint (stopped_result reason))) &&
   SEPx [task_table (phase_tasks phase) cfg; task_texts (phase_tasks phase); heap_ids (base ++ phase_ids phase);
         stream_at f state; diagnostics_at stderr log; ConfigNumber.errno_at ep e; frame])%logic.

Theorem reader_returned_exposes_caller_resources v :
  reader_returned stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial v |-- reader_caller_receipt v.
Proof.
  unfold reader_returned, reader_caller_receipt. Intros state phase saved slots buffer reason start e log context.
  assert (Exit : reader_exit_evidence gv initial state phase saved reason) by assumption.
  assert (Reply : v = Some (Vint (stopped_result reason))) by assumption.
  destruct (stopped_parser_task_cells cfg gv phase reason) as (cells & Split).
  Exists state phase saved reason e log.
  Exists (fold_right_sepcon [data_at Tsh field_array (field_slots (map storage saved) slots) ptr;
    data_at Tsh uchar_ptr (buffer_pointer buffer) line; data_at Tsh tulong (buffer_capacity buffer) cap;
    context_at ctx context; embedded_nul_literal gv; cells; delimiters_at (gv _whitespace); alloc_message_at gv;
    fold_right_sepcon (keyword_resources gv); stderr_cell gv stderr; fold_right_sepcon (end_literals gv)]).
  apply andp_right; [apply prop_right; auto |].
  unfold reader_exit_frame, diagnostic_resources. rewrite Split, <- frame_locals_and_resources.
  go_lowerx. cancel.
Qed.
End CallerFrame.

Definition destroy_resources cfg (tasks : list TaskFields) : mpred :=
  (!! (0 <= Zlength tasks <= 100 /\ Forall (fun t => 0 < id_size (id_storage t)) tasks) &&
   (task_count Tsh (Zlength tasks) cfg * task_array Tsh tasks cfg *
    heap_ids (map id_storage tasks) * owned (map id_storage tasks)))%logic.

(* At the entry to main's input phase the application has no prior ID
   allocations. The same destruction precondition holds after parsing
   succeeds, rejects a record, or runs out of line/field/ID storage. *)
Theorem reader_prefix_allows_config_destroy tokens phase cfg R :
  prefix_matches tokens phase ->
  (task_table (phase_tasks phase) cfg * task_texts (phase_tasks phase) * heap_ids (phase_ids phase) * R |--
   destroy_resources cfg (map slot (phase_tasks phase)) * (table_unused (phase_tasks phase) cfg * R))%logic.
Proof.
  intro Prefix.
  destruct (reader_prefix_task_table_bounds _ _ Prefix) as (Bounds & Extent).
  pose proof (task_texts_can_be_freed _ Extent) as Reclaim.
  assert (Positive : Forall (fun t => 0 < id_size (id_storage t)) (map slot (phase_tasks phase))).
  { apply Forall_map. eapply Forall_impl; [|exact Extent].
    intros x Size. change (0 < id_size (entry_location x)). rewrite (Size : entry_extent x).
    pose proof (Zlength_nonneg (key x)). lia. }
  unfold destroy_resources, phase_ids, known_allocations, task_table, table_used.
  rewrite Zlength_map, map_map.
  rewrite prop_true_andp by tauto.
  sep_apply Reclaim. unfold known_allocations, entry_location. cancel.
Qed.

Theorem reader_exit_allows_config_destroy gv initial state phase saved reason cfg R :
  reader_exit_evidence gv initial state phase saved reason ->
  (task_table (phase_tasks phase) cfg * task_texts (phase_tasks phase) * heap_ids (phase_ids phase) * R |--
   destroy_resources cfg (map slot (phase_tasks phase)) * (table_unused (phase_tasks phase) cfg * R))%logic.
Proof. intro Exit. destruct Exit; eauto using reader_prefix_allows_config_destroy. Qed.
