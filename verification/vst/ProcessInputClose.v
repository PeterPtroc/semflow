From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Maps.
From SemFlow Require Import ConfigLineInput ConfigGetlineCall ConfigOwned ConfigHeapCalls ConfigReadReportIO
  StdioToken StdioHeapToken MainReadParser ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ConfigLibc ConfigNumber ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Inductive CloseReply := CloseSucceeded (errno_change : option Z) | CloseFailed (errno : Z).
Definition close_code reply := match reply with CloseSucceeded _ => Int.zero | CloseFailed _ => Int.mone end.
Definition close_errno_change reply := match reply with CloseSucceeded err => err | CloseFailed err => Some err end.
Definition close_errno_after reply old := match close_errno_change reply with None => old | Some err => Int.repr err end.
Definition close_errno_valid reply := match reply with CloseSucceeded _ => True | CloseFailed err => 0 < err <= Int.max_signed end.
Definition close_request f k m := Clight.Callstate close_stream_external [f] k m.

(* The application sees the FILE as consumed on either reply. The rest of
   libc's stdio storage is out of the application's memory footprint. *)
Inductive libc_fclose p f : Clight.state -> CloseReply -> Clight.state -> Prop :=
| RunFclose k m m' reply :
    isptr f -> close_errno_valid reply -> report_errno p m (close_errno_change reply) m' ->
    libc_fclose p f (close_request f k m) reply (Clight.Returnstate (Vint (close_code reply)) k m').

Inductive ReaderSession :=
| ReadingInput (source : InputHost)
| ClosedInput (host : DiagnosticHost) (allocations : list IdAllocation).

Inductive ReaderEvent :=
| ReaderInput (action : InputEvent)
| ReaderFclose (pid : positive) (reply : CloseReply)
| ReaderAfterClose (action : DiagnosticEvent).

Inductive reader_session_step ge : ReaderSession -> ReaderEvent -> ReaderSession -> Prop :=
| SessionRead before after action :
    input_step ge before action after -> reader_session_step ge (ReadingInput before) (ReaderInput action) (ReadingInput after)
| SessionClose w log pid p f state ids pending returned reply :
    mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running pending ->
    libc_fclose p f pending reply returned ->
    reader_session_step ge (ReadingInput (input_host (diagnostic_host w log) pid f state ids)) (ReaderFclose pid reply)
      (ClosedInput (diagnostic_host (update_life w pid p (Running returned)) log) ids)
| SessionClosedStep before after ids action :
    diagnostic_step ge before action after ->
    reader_session_step ge (ClosedInput before ids) (ReaderAfterClose action) (ClosedInput after ids).

Lemma reader_closed_steps_stay_closed ge before ids event after :
  reader_session_step ge (ClosedInput before ids) event after ->
  exists host action, event = ReaderAfterClose action /\ after = ClosedInput host ids.
Proof. inversion 1; subst; eauto. Qed.

Definition closed_input_at slot (state : InputStream) := stdio_at slot nullval state.
Definition close_input_frame p slot f state old ids R :=
  (input_stream_at slot f state * (heap_ids ids * (ConfigNumber.errno_at (errno_cell p) old * R)))%logic.
Definition closed_input_frame p slot state final ids R :=
  (closed_input_at slot state * (heap_ids ids * (ConfigNumber.errno_at (errno_cell p) final * R)))%logic.

Local Lemma fclose_writes_only_errno p f slot state old ids R jm k reply returned :
  heap_matches ids jm -> close_input_frame p slot f state old ids R (m_phi jm) ->
  libc_fclose p f (close_request f k (m_dry jm)) reply returned ->
  exists after,
    returned = Clight.Returnstate (Vint (close_code reply)) k (m_dry after) /\
    heap_matches ids after /\ close_input_frame p slot f state (close_errno_after reply old) ids R (m_phi after).
Proof.
  intros (Head & Live & Distinct) Owned Called. inversion Called; subst.
  destruct (close_errno_change reply) as [err |] eqn:Change.
  - cbn [report_errno] in *. unfold close_input_frame in Owned.
    assert (StoreFrame : (ConfigNumber.errno_at (errno_cell p) old * (input_stream_at slot f state * heap_ids ids * R))%logic
      (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
    destruct (WritevMemory.errno_mapsto_store_frame_and_ghost _ _ _ _ _ _ StoreFrame ltac:(eassumption))
      as (after & Dry & Ghost & Updated).
    exists after. rewrite Dry. split; [reflexivity |]. split.
    + unfold heap_matches. rewrite Ghost, Dry. split; [exact Head | split; [|exact Distinct]].
      unfold ConfigLibc.live_id_blocks, Mem.valid_block in *.
      eapply Forall_impl; [|exact Live]. intros a Valid.
      match goal with Store : set_errno _ _ _ = Some _ |- _ =>
        unfold set_errno, Mem.storev in Store; destruct (errno_cell p); try discriminate;
        erewrite Mem.nextblock_store by exact Store; exact Valid
      end.
    + unfold close_errno_after, close_input_frame. rewrite Change.
      eapply WritevMemory.use_derives; [|exact Updated]. cancel.
  - cbn [report_errno] in *. subst. exists jm.
    unfold close_errno_after. rewrite Change. exact (conj eq_refl (conj (conj Head (conj Live Distinct)) Owned)).
Qed.

(* Rebind the exclusive stdio slot to the closed marker. The authoritative
   heap entry stays at index zero and the configuration remains framed. *)
Theorem fclose_realizes_contract p f slot state old ids R jm k reply returned :
  heap_matches ids jm -> close_input_frame p slot f state old ids R (m_phi jm) ->
  libc_fclose p f (close_request f k (m_dry jm)) reply returned ->
  exists after,
    returned = Clight.Returnstate (Vint (close_code reply)) k (m_dry after) /\
    heap_matches ids after /\ closed_input_frame p slot state (close_errno_after reply old) ids R (m_phi after).
Proof.
  intros Heap Owned Called.
  destruct (fclose_writes_only_errno p f slot state old ids R jm k reply returned Heap Owned Called)
    as (written & Returned & (Head & Live & Distinct) & Framed).
  destruct (stdio_rebind_preserves_heap_oracle written slot f nullval state state (heap_members ids)
    (ConfigNumber.errno_at (errno_cell p) (close_errno_after reply old) * R)%logic Head Framed)
    as (after & (Dry & _ & _) & NewHead & Closed).
  exists after. split; [now rewrite Dry | split; [|exact Closed]].
  unfold heap_matches. rewrite Dry. exact (conj NewHead (conj Live Distinct)).
Qed.

Theorem input_fclose_scheduled ge w log pid p f state ids jm k slot old R reply returned :
  mapping w = None -> heap_matches ids jm -> close_input_frame p slot f state old ids R (m_phi jm) ->
  libc_fclose p f (close_request f k (m_dry jm)) reply returned ->
  exists after,
    reader_session_step ge
      (ReadingInput (replace_input_life w log pid p f state ids (close_request f k (m_dry jm))))
      (ReaderFclose pid reply)
      (ClosedInput (diagnostic_host (update_life w pid p (Running (Clight.Returnstate (Vint (close_code reply)) k (m_dry after)))) log) ids) /\
    heap_matches ids after /\ closed_input_frame p slot state (close_errno_after reply old) ids R (m_phi after).
Proof.
  intros Map Heap Owned Called.
  destruct (fclose_realizes_contract p f slot state old ids R jm k reply returned Heap Owned Called)
    as (after & Returned & Consistent & Resources).
  exists after. split; [|auto]. rewrite <- Returned. unfold replace_input_life.
  set (pending := close_request f k (m_dry jm)) in *.
  rewrite <- (replace_current_life w pid p (Running pending) (Running returned)).
  eapply SessionClose; [exact Map | apply PTree.gss | reflexivity |].
  inversion Called; subst; constructor; assumption.
Qed.
