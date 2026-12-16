From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.msl Require Import predicates_hered.
From compcert Require Import Maps.
From SemFlow Require Import ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigOwned
  ConfigHeapCalls ConfigEndDiagnostics ProcessCore ProcessDiagnostics ProcessInput ConfigReadReport.

Local Transparent mpred Nveric Sveric.

(* On the pinned ABI the pointer and size_t cells identify the incoming
   allocation uniquely. The extent excludes wraparound of the size word. *)
Local Lemma getline_buffer_from_cells left right :
  buffer_extent left -> buffer_extent right ->
  buffer_pointer left = buffer_pointer right -> buffer_capacity left = buffer_capacity right -> left = right.
Proof.
  destruct left as [x | [l n]], right as [y | [r m]];
    cbn [buffer_extent buffer_pointer buffer_capacity id_pointer id_size id_block size_word] in *;
    intros Left Right Pointer Capacity; try discriminate Pointer.
  - now injection Capacity as ->.
  - injection Pointer as ->. injection Capacity as Capacity.
    change (Int64.unsigned (Int64.repr n) = Int64.unsigned (Int64.repr m)) in Capacity.
    change (0 < n < Int64.modulus) in Left. change (0 < m < Int64.modulus) in Right.
    rewrite !Int64.unsigned_repr in Capacity by (unfold Int64.max_unsigned; lia).
    now subst m.
Qed.

Definition input_event_pid action := match action with
  | InputDiagnostic (DiagnosticCore pid _) | InputDiagnostic (DiagnosticLine pid _)
  | InputDiagnostic (DiagnosticEnd pid _ _) | InputLine pid _ _ | InputIndicator pid _ _ | InputMemory pid _ => pid
  end.

Local Lemma kernel_cannot_return_getline (ge : Clight.genv) w pid p line cap f k m event after :
  mapping w = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (getline_request line cap f k m) ->
  ~ schedule clight_internal_step ge w pid event after.
Proof.
  intros Map At Live Step. inversion Step as
      [host changed who proc state dry op lifetime region Current RunningState Imported Reduced Exported]; subst.
  rewrite At in Current. injection Current as <-. rewrite Live in RunningState. injection RunningState as <-.
  unfold import_shared in Imported. rewrite Map in Imported. injection Imported as <-.
  cbn [with_mem getline_request state_mem] in Reduced.
  inversion Reduced; subst; contradiction || discriminate.
Qed.

(* Characterize all steps of the reader at the pending call. In particular,
   the scheduler cannot choose a different old buffer that happens to
   encode to the same size word, or return via a different libc rule. *)
Theorem pending_getline_step_realizes_contract ge w log pid p line cap f k jm slot before stream old other R event after :
  mapping w = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (getline_request line cap f k (m_dry jm)) ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f slot before stream old other R (m_phi jm) ->
  input_event_pid event = pid -> input_step ge (input_host (diagnostic_host w log) pid f stream (line_heap before other)) event after ->
  exists reply status buffer state current jm',
    event = InputLine pid reply status /\
    after = replace_input_life w log pid p f state (line_heap buffer other) (Clight.Returnstate (getline_value reply) k (m_dry jm')) /\
    libc_getline p line cap f before stream old (getline_request line cap f k (m_dry jm))
      reply status buffer state current (Clight.Returnstate (getline_value reply) k (m_dry jm')) /\
    getline_effect stream reply state status /\ getline_errno status old current /\
    buffer_extent buffer /\ getline_buffer_fits reply buffer /\ heap_matches (line_heap buffer other) jm' /\
    getline_return_frame p line cap f slot buffer state current other reply R (m_phi jm').
Proof.
  intros Map At Live Extent Heap Owned Who Step.
  pose proof (getline_owned_arguments _ _ _ _ _ _ _ _ _ _ _ Owned) as (Line & Cap & Err).
  revert Who.
  inversion Step as
    [h h' owner fp input allocations action Diagnostic
    |host log' owner fp input proc line' cap' before' k' m old' reply status buffer state current returned others
      Unmapped Current Pending Size Called
    |host log' owner fp input proc indicator k' m allocations Unmapped Current Pending
    |host log' owner fp input proc kind pending returned allocations allocations' Unmapped Current Pending Called Ledger]; subst; intro Who.
  - revert Who.
    inversion Diagnostic as
      [wk wk' diagnostic caller op Scheduled
      | wk diagnostic proc fmt number ptr k' m returned emitted Unmapped Current pending Pending Called
      | wk diagnostic proc kind ptr k' m returned attempt emitted Unmapped Current pending Pending Called]; subst; intro Who.
    + cbn [input_event_pid] in Who. subst caller. exfalso. eapply kernel_cannot_return_getline; eassumption.
    + cbn [input_event_pid] in Who. rewrite <- Who in At.
      change (PTree.get (stderr_owner log) (processes w) = Some proc) in Current.
      rewrite At in Current. injection Current as <-.
      unfold pending in Pending. rewrite Live in Pending. discriminate Pending.
    + cbn [input_event_pid] in Who. rewrite <- Who in At.
      rewrite At in Current. injection Current as <-.
      unfold pending in Pending. rewrite Live in Pending. destruct kind; discriminate Pending.
  - rewrite At in Current. injection Current as <-.
    rewrite Live in Pending. unfold getline_request in Pending. injection Pending as <- <- <- <-.
    assert (ReadCells : before = before' /\ old = old').
    { inversion Called; subst. split; [eapply getline_buffer_from_cells; eauto; congruence | congruence]. }
    destruct ReadCells as [<- <-].
    assert (SameLedgerTail : others = other).
    { unfold line_heap in *.
      match goal with
      | Eq : buffer_members before ++ _ = buffer_members before ++ _ |- _ =>
          apply app_inv_head in Eq; congruence
      end. }
    subst others.
    destruct (getline_call_realizes_contract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Extent Heap Owned Called)
      as (jm' & Returns & Effect & Errno & Valid & Fit & NewHeap & Post).
    exists reply, status, buffer, state, current, jm'. unfold replace_input_life.
    rewrite Returns in Called |- *. exact (conj eq_refl (conj eq_refl (conj Called (conj Effect (conj Errno (conj Valid (conj Fit (conj NewHeap Post)))))))).
  - rewrite At in Current. injection Current as <-. rewrite Live in Pending. discriminate Pending.
  - rewrite At in Current. injection Current as <-. rewrite Live in Pending. injection Pending as <-.
    destruct kind; inversion Called.
Qed.
