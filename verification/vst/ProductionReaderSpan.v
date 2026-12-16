From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigCompareMemory ConfigSpanMemory ProcessCore ProcessDiagnostics ProcessInput
  ProductionExecution ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ConfigNumber ProgramLink ProductionDiagnostics.

Import ListNotations.
Local Transparent mpred Nveric Sveric.

Local Lemma memory_reply_at_strspn p kind a b k m returned :
  input_memory_call p kind (strspn_request a b k m) returned ->
  kind = SpanReaderString /\ strspn_call (strspn_request a b k m) returned.
Proof. destruct kind; cbn [input_memory_call]; try solve [inversion 1]. auto. Qed.

Theorem fair_reader_strspn_reply points program call run ep opened log ids jm a b k sh1 sh2 xs accept R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> readable_share sh1 -> readable_share sh2 ->
  compare_resources sh1 sh2 a b (ConfigNumber.token_bytes xs) (ConfigNumber.token_bytes accept) R (m_phi jm) ->
  single_root call ep (strspn_request a b k (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log ids ->
  exists j, (n < j)%nat /\
    single_root call ep (Clight.Returnstate (span_word accept xs) k (m_dry jm)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j [InputMemory (root_pid call) SpanReaderString].
Proof.
  intros Linked Exec Fairly Owner Read1 Read2 Owned Root (Handle & Open & Log & Ledger).
  destruct (strspn_enabled jm sh1 sh2 a b xs accept R k Read1 Read2 Owned) as (enabled & CanSpan).
  destruct (fair_reader_memory_reply points program call run ep opened log "strspn"%string _ _ _ _ _ k (m_dry jm) n
    Linked Exec Fairly eq_refl Root Handle Open Owner Log)
    as (reply & kind & ids' & returned & code & Later & Seen & Class & Called & Heaps & Returned
      & ReplyOpen & ReplyLog & ReplyLedger & In & Out & ReplyHandle).
  { exists SpanReaderString, ids, enabled. exact (conj CanSpan Ledger). }
  destruct (memory_reply_at_strspn _ _ _ _ _ _ _ Called) as (-> & Actual).
  cbn [input_memory_heaps] in Heaps. rewrite Ledger in Heaps. subst ids'.
  cbn in Class. injection Class as <-.
  pose proof (strspn_realizes_contract jm sh1 sh2 a b xs accept R k returned Read1 Read2 Owned Actual) as Result.
  subst returned. exists (S reply). split; [lia |].
  refine (conj Returned (conj (conj ReplyHandle (conj ReplyOpen (conj ReplyLog ReplyLedger))) (conj In (conj Out _)))).
  eapply ReaderEventsCons with (at_reply := reply); [lia | reflexivity | exact Seen | constructor].
Qed.
