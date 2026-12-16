From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceWriteAll
  TraceWriteHeaderEntry TraceWriteHeaderCall WriteAllEntry WriteAllComplete WritevMemory.
From SemFlow Require ClightLocal IpcMutexComposition MainCleanupTrace ProcessLinuxFile ProgramLink.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition at_trace_rows caller shared fd head text parts m :=
  State MainCleanupTrace.trace_write_func after_header_check caller (trace_write_env head text parts)
    (PTree.set _t'1 (Vint Int.zero) (trace_write_regs shared fd)) m.

Theorem linked_trace_write_passes_header_check ge caller shared fd head text parts m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint Int.zero) (write_header_cont caller shared fd head text parts) m)
    (at_trace_rows caller shared fd head text parts m).
Proof.
  unfold write_header_cont, at_trace_rows.
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_returnstate | reflexivity] |].
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
  eapply Relation_Operators.rt1n_trans; [split |].
  - eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero).
    + eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone).
      * apply eval_Etempvar, PTree.gss.
      * eapply eval_Eunop; [constructor | reflexivity].
      * reflexivity.
    + reflexivity.
  - reflexivity.
  - eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] | apply Relation_Operators.rt1n_refl].
Qed.

(* The pathname and earlier output are handled by the file host. The body
   appends the production header to those bytes, then reaches trace_count. *)
Theorem scheduled_trace_write_full_header program w now sleeps out p caller shared jm view global sh e F :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let header := header_vector global sh in
  let payload_mem := payload_at (vector_payload header) in
  let final_out := output_file pid fd (file_contents out ++ csv_header_bytes) in
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) header_symbol = Some global ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (trace_write_entry caller shared fd (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> readable_share sh ->
  app_pred (payload_mem * (errno_word (errno_cell p) e * F))%logic (m_phi jm) ->
  exists head text parts final request reply,
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileWritev (Transferred 40%nat)) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host
        (update_life w pid p (Running (at_trace_rows caller shared fd head text parts (m_dry final)))) now sleeps) final_out) /\
    head <> shared_block view /\ text <> shared_block view /\ parts <> shared_block view /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (descriptors (Vptr head Ptrofs.zero) [header] *
      (payload_mem * (errno_word (errno_cell p) e * (trace_rows_at text parts * F))))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Symbol Idle Found At Mapped Valid Current Readable Owned.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (header := header_vector global sh) in *.
  set (payload_mem := payload_at (vector_payload header)) in *.
  destruct (linked_trace_write_allocates_header_and_rows program caller shared fd jm view _ Linked Valid Current Owned)
    as (head & text & parts & allocated & Entry & _ & _ & _ & HeadPrivate & TextPrivate & PartsPrivate & AllocSync & AllocGhost & Stack).
  set (keep := (errno_word (errno_cell p) e * (trace_rows_at text parts * F))%logic).
  assert (HeaderFrame : app_pred (trace_head_at head * (payload_mem * keep))%logic (m_phi allocated)).
  { eapply use_derives; [|exact Stack]. unfold keep. cancel. }
  destruct (linked_trace_write_passes_csv_header program caller shared fd head text parts allocated view global sh keep
    Linked Symbol HeadPrivate AllocSync Readable HeaderFrame)
    as (final & Header & Synced & HeaderGhost & HeaderOk & HeaderBytes & HeaderOwned).
  fold header payload_mem in HeaderOk, HeaderBytes, HeaderOwned.
  set (write_caller := write_header_cont caller shared fd head text parts).
  set (call := at_header_write_all caller shared fd head text parts (m_dry final)).
  set (table := Vptr head Ptrofs.zero).
  set (w_call := update_life w pid p (Running call)).
  set (p_call := process (parent_pid p) (errno_cell p) (Running call)).
  assert (TracePrefix : Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
    (trace_write_entry caller shared fd (m_dry jm), Some view) E0 (call, Some view)).
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Entry | exact Header | reflexivity]. }
  pose proof (IpcMutexComposition.schedule_in_view program pid w p _ _ view now sleeps out
    Linked Idle Found At Mapped TracePrefix) as Before.
  assert (Caller : is_call_cont write_caller) by exact I.
  assert (AtCall : life p_call = Running (at_write_all write_caller fd (cursor table [])
      (Int.repr (Zlength [header])) (m_dry final))).
  { rewrite cursor_nil by exact I. reflexivity. }
  assert (Count : 1 <= Zlength [header] <= 1024) by (rewrite Zlength_cons, Zlength_nil; lia).
  assert (Cursor : cursor_ok [vector_payload header] [] [header]) by (split; [reflexivity | constructor; auto]).
  assert (Bytes : 0 < Zlength (flatten [header]) <= Int64.max_signed).
  { rewrite HeaderBytes. change (0 < 40 <= Int64.max_signed). rep_lia. }
  assert (Vectors : vectors_frame table [] [header] [vector_payload header] (errno_cell p_call) e
    (trace_rows_at text parts * F)%logic (m_phi final)).
  { unfold vectors_frame, keep in *. rewrite cursor_nil by exact I. cbn [descriptors payloads fold_right_sepcon map errno_cell].
    eapply use_derives; [|exact HeaderOwned].
    unfold table, payload_mem, p_call. cbn [descriptors errno_cell]. cancel. }
  destruct (scheduled_write_all_full_transfer_returns program w_call now sleeps out p_call write_caller final view table []
    [header] [vector_payload header] e _ Linked Caller Idle (PTree.gss _ _ _) AtCall Mapped Synced I Count Cursor Bytes Vectors)
    as (request & reply & Request & Transfer & Continue).
  cbn zeta in Transfer, Continue. rewrite HeaderBytes in Transfer, Continue.
  change (List.length csv_header_bytes) with 40%nat in Transfer.
  set (ret := Returnstate (Vint Int.zero) write_caller (m_dry final)) in *.
  set (final_out := output_file pid fd (file_contents out ++ csv_header_bytes)) in *.
  unfold w_call, p_call, update_life, replace_processes in Continue. cbn in Continue. rewrite PTree.set2 in Continue.
  pose proof (linked_trace_write_passes_header_check (globalenv program) caller shared fd head text parts (m_dry final)) as Check.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Check Synced) as CheckView.
  set (w_ret := update_life w pid p (Running ret)).
  set (p_ret := process (parent_pid p) (errno_cell p) (Running ret)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w_ret p_ret _ _ view now sleeps final_out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped CheckView) as Rows.
  unfold w_ret, p_ret, update_life, replace_processes in Rows. cbn in Rows. rewrite PTree.set2 in Rows.
  exists head, text, parts, final, request, reply. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Before | exact Request].
  - split; [exact Transfer |]. split.
    + apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Continue | exact Rows].
    + repeat split; try assumption. now rewrite HeaderGhost, AllocGhost.
Qed.
