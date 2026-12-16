From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigCompareMemory ProcessCore ProcessDiagnostics ProcessInput
  ProductionExecution ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ProgramLink ProductionDiagnostics.

Import ListNotations.
Local Transparent mpred Nveric Sveric.

Local Lemma memory_reply_at_strcmp p kind a b k m returned :
  input_memory_call p kind (strcmp_request a b k m) returned ->
  kind = CompareReaderStrings /\ strcmp_call (strcmp_request a b k m) returned.
Proof. destruct kind; cbn [input_memory_call]; try solve [inversion 1]. auto. Qed.

(* The selected call's integer may vary when the names differ. Only the
   zero test is fixed. Keep the actual integer for the C continuation. *)
Theorem fair_reader_strcmp_reply points program call run ep opened log ids jm a b k sh1 sh2 xs ys R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call ->
  readable_share sh1 -> readable_share sh2 -> compare_resources sh1 sh2 a b xs ys R (m_phi jm) ->
  single_root call ep (strcmp_request a b k (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log ids ->
  exists j comparison,
    (n < j)%nat /\ single_root call ep (Returnstate (Vint comparison) k (m_dry jm)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j [InputMemory (root_pid call) CompareReaderStrings] /\
    (comparison = Int.zero <-> xs = ys).
Proof.
  intros Linked Exec Fairly Owner Read1 Read2 Owned Root (Handle & Open & Log & Ledger).
  destruct (strcmp_enabled jm sh1 sh2 a b xs ys R k Read1 Read2 Owned) as (enabled & CanCompare).
  destruct (fair_reader_memory_reply points program call run ep opened log "strcmp"%string _ _ _ _ _ k (m_dry jm) n
    Linked Exec Fairly eq_refl Root Handle Open Owner Log)
    as (reply & kind & ids' & returned & code & Later & Seen & Class & Called & Heaps & Returned
      & ReplyOpen & ReplyLog & ReplyLedger & In & Out & ReplyHandle).
  { exists CompareReaderStrings, ids, enabled. exact (conj CanCompare Ledger). }
  destruct (memory_reply_at_strcmp _ _ _ _ _ _ _ Called) as (-> & Actual).
  cbn [input_memory_heaps] in Heaps. rewrite Ledger in Heaps. subst ids'.
  cbn in Class. injection Class as <-.
  destruct (strcmp_realizes_contract jm sh1 sh2 a b xs ys R k returned Read1 Read2 Owned Actual) as (r & Result & ->).
  exists (S reply), r. split; [lia |]. split; [exact Returned |].
  split; [exact (conj ReplyHandle (conj ReplyOpen (conj ReplyLog ReplyLedger))) |].
  split; [exact In |]. split; [exact Out |]. split; [|exact Result].
  eapply ReaderEventsCons with (at_reply := reply); [lia | reflexivity | exact Seen | constructor].
Qed.
