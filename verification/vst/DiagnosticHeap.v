From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Maps.
From SemFlow Require Import ConfigEndDiagnostics ConfigReadReport ConfigReadReportIO ProcessCore ProcessDiagnostics ConfigOwned
  ConfigHeapCalls StdioToken StdioHeapToken.
From SemFlow Require ConfigLibc ConfigNumber WritevMemory.

Local Transparent mpred Nveric Sveric.

Local Lemma report_errno_nextblock p m error m' :
  report_errno p m error m' -> Mem.nextblock m' = Mem.nextblock m.
Proof.
  destruct error as [err |]; cbn [report_errno]; intros Store; [|now subst m'].
  unfold set_errno, Mem.storev in Store. destruct (errno_cell p); try discriminate.
  eapply Mem.nextblock_store; eassumption.
Qed.

Local Lemma advance_report_resources jm written slot log (log' : DiagnosticStream) ids frame :
  heap_matches ids jm -> compcert_rmaps.RML.R.ghost_of (m_phi written) = compcert_rmaps.RML.R.ghost_of (m_phi jm) ->
  Mem.nextblock (m_dry written) = Mem.nextblock (m_dry jm) ->
  (stdio_at slot (stderr_pointer log) log * (heap_ids ids * frame))%logic (m_phi written) ->
  exists after, m_dry after = m_dry written /\ heap_matches ids after /\
    (stdio_at slot (stderr_pointer log) log' * (heap_ids ids * frame))%logic (m_phi after).
Proof.
  intros (Head & Live & Distinct) Ghost Blocks Update. rewrite <- Ghost in Head.
  destruct (stdio_update_preserves_heap_oracle written slot (stderr_pointer log) log log'
    (heap_members ids) frame Head Update) as (after & (Dry & _ & _) & NewHead & Post).
  exists after. split; [exact Dry | split; [|exact Post]].
  unfold heap_matches. split; [exact NewHead | split; [|exact Distinct]].
  unfold ConfigLibc.live_id_blocks, Mem.valid_block in *. now rewrite Dry, Blocks.
Qed.

Theorem report_errno_realizes_heap jm p error m' slot log (log' : DiagnosticStream) ids old R :
  heap_matches ids jm ->
  (ConfigNumber.errno_at (errno_cell p) old * (stdio_at slot (stderr_pointer log) log * (heap_ids ids * R)))%logic
    (m_phi jm) ->
  report_errno p (m_dry jm) error m' ->
  exists after,
    m_dry after = m' /\ heap_matches ids after /\
    (ConfigNumber.errno_at (errno_cell p) (match error with None => old | Some e => Int.repr e end) *
      (stdio_at slot (stderr_pointer log) log' * (heap_ids ids * R)))%logic (m_phi after).
Proof.
  intros Heap Owned Reply. pose proof (report_errno_nextblock _ _ _ _ Reply) as Blocks.
  set (value := match error with None => old | Some e => Int.repr e end).
  assert (Write : exists written, m_dry written = m' /\
    compcert_rmaps.RML.R.ghost_of (m_phi written) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    (ConfigNumber.errno_at (errno_cell p) value * (stdio_at slot (stderr_pointer log) log * (heap_ids ids * R)))%logic
      (m_phi written)).
  { unfold value. destruct error; cbn [report_errno] in Reply.
    - eapply WritevMemory.errno_mapsto_store_frame_and_ghost; eassumption.
    - exists jm. now subst m'. }
  destruct Write as (written & Dry & Ghost & Framed).
  set (frame := (ConfigNumber.errno_at (errno_cell p) value * R)%logic).
  assert (Update : (stdio_at slot (stderr_pointer log) log * (heap_ids ids * frame))%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Framed]. unfold frame. cancel. }
  destruct (advance_report_resources jm written slot log log' ids frame Heap Ghost ltac:(congruence) Update)
    as (after & Dry' & Kept & Post).
  exists after. split; [congruence|]. split; [exact Kept|].
  eapply WritevMemory.use_derives; [|exact Post]. unfold frame. cancel.
Qed.

Definition diagnostic_heap_frame sh p slot log kind msg old ids R :=
  end_report_frame_at sh p kind msg old (stdio_at slot (stderr_pointer log) log * (heap_ids ids * R))%logic.

(* The dry report only changes errno in application memory. Updating the
   stderr token carries the same allocation oracle and caller frame. *)
Theorem end_report_realizes_heap sh p slot log kind msg old ids R jm k attempt emitted returned :
  heap_matches ids jm -> diagnostic_heap_frame sh p slot log kind msg old ids R (m_phi jm) ->
  libc_end_report p (stderr_pointer log) (stderr_error_text log) kind
    (end_report_request kind (stderr_pointer log) msg k (m_dry jm)) attempt emitted returned ->
  exists ret error after,
    attempt = end_report_attempt kind old /\
    returned = Clight.Returnstate (end_report_result kind ret) k (m_dry after) /\
    report_effect (end_report_bytes (stderr_error_text log) kind old) ret error emitted /\
    heap_matches ids after /\
    diagnostic_heap_frame sh p slot (after_end_report log attempt emitted) kind msg
      (match error with None => old | Some e => Int.repr e end) ids R (m_phi after).
Proof.
  intros Heap Owned Called.
  destruct (end_report_realizes_call_at sh jm p kind (stderr_pointer log) (stderr_error_text log) msg old _ k attempt emitted returned
    Owned Called) as (ret & error & written & Attempt & Returned & Effect & Ghost & Written).
  assert (Blocks : Mem.nextblock (m_dry written) = Mem.nextblock (m_dry jm)).
  { rewrite Returned in Called. destruct kind; inversion Called; subst;
      eapply report_errno_nextblock; eassumption. }
  set (final := match error with None => old | Some e => Int.repr e end) in *.
  set (frame := (end_report_frame_at sh p kind msg final R)%logic).
  assert (Update : (stdio_at slot (stderr_pointer log) log * (heap_ids ids * frame))%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Written]. unfold frame, end_report_frame_at. cancel. }
  destruct (advance_report_resources jm written slot log (after_end_report log attempt emitted) ids frame
    Heap Ghost Blocks Update) as (after & Dry & NewHeap & Post).
  exists ret, error, after. split; [exact Attempt | split; [now rewrite Dry | split; [exact Effect |]]].
  split; [exact NewHeap |].
  unfold diagnostic_heap_frame, frame, end_report_frame_at in *. cbn [after_end_report stderr_pointer].
  eapply WritevMemory.use_derives; [|exact Post]. unfold final. cancel.
Qed.

Theorem end_report_scheduled_with_heap ge w log sh p slot kind msg old ids R jm k attempt emitted returned :
  let pid := stderr_owner log in
  let pending := end_report_request kind (stderr_pointer log) msg k (m_dry jm) in
  mapping w = None -> heap_matches ids jm -> diagnostic_heap_frame sh p slot log kind msg old ids R (m_phi jm) ->
  libc_end_report p (stderr_pointer log) (stderr_error_text log) kind pending attempt emitted returned ->
  exists ret error after,
    let log' := after_end_report log attempt emitted in
    diagnostic_step ge (diagnostic_host (update_life w pid p (Running pending)) log) (DiagnosticEnd pid attempt emitted)
      (diagnostic_host (update_life w pid p (Running (Clight.Returnstate (end_report_result kind ret) k (m_dry after)))) log') /\
    attempt = end_report_attempt kind old /\
    report_effect (end_report_bytes (stderr_error_text log) kind old) ret error emitted /\
    heap_matches ids after /\ diagnostic_heap_frame sh p slot log' kind msg
      (match error with None => old | Some e => Int.repr e end) ids R (m_phi after).
Proof.
  cbn zeta. intros Map Heap Owned Called.
  destruct (end_report_realizes_heap sh p slot log kind msg old ids R jm k attempt emitted returned Heap Owned Called)
    as (ret & error & after & Attempt & Returned & Effect & NewHeap & Post).
  exists ret, error, after. cbn zeta. split; [|tauto].
  set (pid := stderr_owner log).
  set (pending := end_report_request kind (stderr_pointer log) msg k (m_dry jm)) in *.
  rewrite <- Returned, <- (replace_current_life w pid p (Running pending) (Running returned)).
  unfold pending, pid. eapply ScheduledEndReport; cbn; try exact Map; try apply PTree.gss; try reflexivity.
  unfold pending in Called. destruct kind; inversion Called; subst; econstructor; cbn; eassumption.
Qed.

Definition line_report_heap_frame sh p slot log fmt msg text old ids R :=
  (report_strings fmt sh msg text * (ConfigNumber.errno_at (errno_cell p) old *
   (stdio_at slot (stderr_pointer log) log * (heap_ids ids * R))))%logic.

Theorem line_report_realizes_heap sh p slot log fmt msg text number old ids R jm k returned emitted :
  heap_matches ids jm -> readable_share sh -> line_report_heap_frame sh p slot log fmt msg text old ids R (m_phi jm) ->
  libc_line_report p (stderr_pointer log) (stderr_bytes log)
    (Clight.Callstate report_external [stderr_pointer log; fmt; Vlong number; msg] k (m_dry jm))
    returned (stderr_bytes log ++ emitted) ->
  exists ret error after,
    returned = Clight.Returnstate (Vint ret) k (m_dry after) /\
    report_effect (report_bytes number text) ret error emitted /\ heap_matches ids after /\
    line_report_heap_frame sh p slot (after_line_report log number emitted) fmt msg text
      (match error with None => old | Some e => Int.repr e end) ids R (m_phi after).
Proof.
  intros Heap Readable Owned Called.
  destruct (line_report_realizes_call_with_ghost jm p (stderr_pointer log) fmt sh msg number text
    (stderr_bytes log) old _ k returned (stderr_bytes log ++ emitted) Readable Owned Called)
    as (ret & error & output & written & Returned & Bytes & Effect & Ghost & Written).
  apply app_inv_head in Bytes. subst output.
  assert (Blocks : Mem.nextblock (m_dry written) = Mem.nextblock (m_dry jm)).
  { rewrite Returned in Called. inversion Called; subst.
    (* The observed report effect also identifies the errno write when it
       fails, but the nextblock result holds for any selected write. *)
    eapply report_errno_nextblock; eassumption. }
  set (final := match error with None => old | Some e => Int.repr e end) in *.
  set (frame := (report_strings fmt sh msg text * (ConfigNumber.errno_at (errno_cell p) final * R))%logic).
  assert (Update : (stdio_at slot (stderr_pointer log) log * (heap_ids ids * frame))%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Written]. unfold frame. cancel. }
  destruct (advance_report_resources jm written slot log (after_line_report log number emitted) ids frame
    Heap Ghost Blocks Update) as (after & Dry & NewHeap & Post).
  exists ret, error, after. split; [now rewrite Dry | split; [exact Effect | split; [exact NewHeap |]]].
  unfold line_report_heap_frame, frame in *. cbn [after_line_report stderr_pointer].
  eapply WritevMemory.use_derives; [|exact Post]. unfold final. cancel.
Qed.

Theorem line_report_scheduled_with_heap ge w log p slot fmt sh msg number text old ids R jm k returned emitted :
  let pid := stderr_owner log in
  let pending := Clight.Callstate report_external [stderr_pointer log; fmt; Vlong number; msg] k (m_dry jm) in
  mapping w = None -> heap_matches ids jm -> readable_share sh ->
  line_report_heap_frame sh p slot log fmt msg text old ids R (m_phi jm) ->
  libc_line_report p (stderr_pointer log) (stderr_bytes log) pending returned (stderr_bytes log ++ emitted) ->
  exists ret error after,
    let log' := after_line_report log number emitted in
    diagnostic_step ge (diagnostic_host (update_life w pid p (Running pending)) log)
      (DiagnosticLine pid (line_attempt number emitted))
      (diagnostic_host (update_life w pid p (Running (Clight.Returnstate (Vint ret) k (m_dry after)))) log') /\
    report_effect (report_bytes number text) ret error emitted /\ heap_matches ids after /\
    line_report_heap_frame sh p slot log' fmt msg text
      (match error with None => old | Some e => Int.repr e end) ids R (m_phi after).
Proof.
  cbn zeta. intros Map Heap Readable Owned Called.
  destruct (line_report_realizes_heap sh p slot log fmt msg text number old ids R jm k returned emitted Heap Readable Owned Called)
    as (ret & error & after & Returned & Effect & NewHeap & Post).
  exists ret, error, after. cbn zeta. split; [|tauto].
  set (pid := stderr_owner log).
  set (pending := Clight.Callstate report_external [stderr_pointer log; fmt; Vlong number; msg] k (m_dry jm)) in *.
  rewrite <- Returned, <- (replace_current_life w pid p (Running pending) (Running returned)).
  unfold pid, pending. eapply ScheduledLineReport; cbn; try exact Map; try apply PTree.gss; try reflexivity.
  unfold pending in Called. inversion Called; subst. econstructor; eassumption.
Qed.
