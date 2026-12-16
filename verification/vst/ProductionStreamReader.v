From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessDiagnostics ProcessInput ProcessInputClose ProductionExecution ProductionInput
  ProductionStreamStack ProductionStreamHeap.
From SemFlow Require ConfigReadReportIO ConfigEndDiagnostics.

Definition protected b pid w ids := forall p st, PTree.get pid (processes w) = Some p ->
  life p = Running st -> guarded b st ids.
Definition stream_at b pid s := protected b pid (host_of s) (allocations (libc s)).
Lemma publish b pid w p st ids : guarded b st ids ->
  protected b pid (update_life w pid p (Running st)) ids.
Proof.
  intros OK who where_ At Live. cbn [update_life replace_processes processes] in At.
  rewrite PTree.gss in At. injection At as <-. injection Live as <-. exact OK.
Qed.
Lemma report_live b p m err m' : ConfigReadReportIO.report_errno p m err m' -> live b m -> live b m'.
Proof. destruct err; cbn [ConfigReadReportIO.report_errno]; [intros E; eapply after_store; exact E|now intros ->]. Qed.
Lemma end_message b p ptr text kind pending attempt emitted returned ids :
  ConfigEndDiagnostics.libc_end_report p ptr text kind pending attempt emitted returned ->
  guarded b pending ids -> guarded b returned ids.
Proof.
  destruct 1 as [kind msg k m m' old ret error emitted _ _ _ _ Err].
  destruct kind; intros [[L Stack] Heap]; exact (conj (conj (report_live _ _ _ _ _ Err L) Stack) Heap).
Qed.
Local Definition session_guard b pid session := match session with
 | ReadingInput h => protected b pid (diagnostic_processes (input_diagnostics h)) (input_heap h)
 | ClosedInput d ids => protected b pid (diagnostic_processes d) ids end.
Local Lemma diagnostic_guard b pid ge dh evt dh' ids reply : diagnostic_step ge dh evt dh' ->
  reader_reply (ReaderAfterClose evt) = Some (pid,reply) ->
  protected b pid (diagnostic_processes dh) ids -> protected b pid (diagnostic_processes dh') ids.
Proof.
  destruct 1 as [|w log p fmt number pointer k m returned emitted _ At pending Life Step|
    w log p kind msg k m returned attempt emitted _ At pending Life Step]; [discriminate| |];
    intros Eq; injection Eq as <- <-; intros Before; apply publish; specialize (Before _ _ At Life).
  - unfold pending in *. inversion Step; subst. destruct Before as [[L Stack] Heap].
    split; [split; [eapply report_live; eassumption|exact Stack]|exact Heap].
  - exact (end_message _ _ _ _ _ _ _ _ _ _ Step Before).
Qed.
Local Lemma session_preserves b pid ge session event next reply : reader_session_step ge session event next ->
  reader_reply event = Some (pid,reply) -> session_guard b pid session -> session_guard b pid next.
Proof.
  destruct 1 as [h h' action Step |w log who p f state ids pending returned code _ At Life Step|dh dh' ids evt Step].
  - destruct Step as [dh dh' who f state ids action Step|
      w log who f state p line cap before k m old answer status buffer state' current returned other _ At Life Extent Step|
      w log who f state p indicator k m ids _ At Life|
      w log who f state p kind pending returned ids ids' _ At Life Step Heap].
    + exact (diagnostic_guard _ _ _ _ _ _ _ _ Step).
    + intros Eq. destruct status; injection Eq as <- <-; intro Guard; apply publish;
        exact (getline_preserves_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step (Guard _ _ At Life)).
    + intros Eq. injection Eq as <- <-. intro Guard. apply publish. exact (Guard _ _ At Life).
    + intros Eq. assert (pid = who) as ->.
      { destruct kind; try destruct reply0; inversion Eq; reflexivity. }
      intro Guard. apply publish. exact (input_memory_preserves_stream _ _ _ _ _ _ _ Step Heap (Guard _ _ At Life)).
  - intros Eq. assert (pid = who) as -> by (destruct code; inversion Eq; reflexivity).
    intro Guard. apply publish. specialize (Guard _ _ At Life). destruct Step as [k m m' code _ _ Err].
    destruct Guard as [[L Stack] Heap]. exact (conj (conj (report_live _ _ _ _ _ Err L) Stack) Heap).
  - exact (diagnostic_guard _ _ _ _ _ _ _ _ Step).
Qed.
Theorem reader_preserves_stream b program pid reply s s' :
  reader_external program pid reply s s' -> stream_at b pid s -> stream_at b pid s'.
Proof.
  destruct 1 as [s session event next pid reply Active Step Class Visible]. intro Guard.
  assert (Before : session_guard b pid session).
  { unfold reader_of,input_host_of in Active. destruct (input_stream (libc s)), (diagnostics (libc s));
      inversion Active; exact Guard. }
  pose proof (session_preserves _ _ _ _ _ _ _ Step Class Before) as After. destruct next; exact After.
Qed.
