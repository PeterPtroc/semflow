From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionStreamStack ProductionStreamHeap ProductionStreamReader.
From SemFlow Require ProductionDiagnostics ProductionFileOpen ProductionKill ProductionSignalSetup ProductionLibc
  ProductionOutputFile ProductionUnmap ProductionFormat.

Lemma stat_live b program attr m ptr m' : ProductionFileOpen.store_stat program attr m ptr m' -> live b m -> live b m'.
Proof.
  destruct 1 as [m m0 m1 m2 m' slot ofs size device inode mode bytes _ _ Fill A B C]. intro L.
  eapply Mem.perm_store_1; [exact C|]. eapply Mem.perm_store_1; [exact B|].
  eapply Mem.perm_store_1; [exact A|]. eapply Mem.perm_storebytes_1; eassumption.
Qed.
Local Ltac propagate :=
  repeat first [assumption
   | match goal with
     | E : ProductionFileOpen.errno_reply _ _ _ ?dst |- live _ ?dst => eapply report_live; [exact (proj2 E)|]
     | E : set_errno _ _ _ = Some ?dst |- live _ ?dst => eapply after_store; [exact E|]
     | E : Mem.store _ _ _ _ _ = Some ?dst |- live _ ?dst => eapply Mem.perm_store_1; [exact E|]
     | E : Mem.storebytes _ _ _ _ = Some ?dst |- live _ ?dst => eapply Mem.perm_storebytes_1; [exact E|]
     | E : Mem.alloc _ _ _ = (?dst,_) |- live _ ?dst => eapply Mem.perm_alloc_1; [exact E|]
     | E : ProductionFileOpen.store_stat _ _ _ _ ?dst |- live _ ?dst => eapply stat_live; [exact E|]
     end].
Local Lemma file_input b program pid reply s s' : ProductionFileOpen.input_management program pid reply s s' ->
  stream_at b pid s -> stream_at b pid s'.
Proof.
  destruct 1; intro G; apply publish;
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running _ |- _ =>
      destruct (G _ _ At Life) as [[L Stack] Heap] end;
    (split; [split; [|exact Stack]|exact Heap]; propagate).
Qed.
Local Lemma file_output b program s pid p before reply returned effects :
  ProductionOutputFile.output_reply program s pid p before reply returned effects -> held b before -> held b returned.
Proof. destruct 1; intros [L Stack]; (split; [|exact Stack]; propagate). Qed.
Local Lemma diagnostic b s pid p before reply after updated :
  ProductionDiagnostics.diagnostic_reply s pid p before reply after updated ->
  guarded b before (allocations (libc s)) -> guarded b after (allocations updated).
Proof.
  destruct 1; intros [[L Stack] Heap]; (split; [split; [|exact Stack]|exact Heap]).
  - eapply report_live; eassumption.
  - match goal with Txt : ProductionDiagnostics.readonly_text _ _ _ _ |- _ =>
      destruct Txt as [allocated slot initialized final A Store Drop] end.
    destruct (after_alloc _ _ _ _ _ _ A L) as [L' Apart].
    eapply Mem.perm_drop_3; [exact Drop|left;congruence|]. eapply Mem.perm_storebytes_1; eassumption.
Qed.
Local Lemma libc_live b s pid p before after updated : ProductionLibc.libc_reply s pid p before after updated ->
  guarded b before (allocations (libc s)) -> guarded b after (allocations updated).
Proof.
  destruct 1 as [before after rest _ Free|before after log label attempt emitted _ _ Report|before after Format].
  - exact (after_free _ _ _ _ _ Free).
  - exact (end_message _ _ _ _ _ _ _ _ _ _ Report).
  - destruct Format; intros [[L Stack] Heap]; (split; [split; [|exact Stack]|exact Heap]; propagate).
Qed.
Local Lemma kill_live b s pid p child before reply after pending :
  ProductionKill.kill_reply s pid p child before reply after pending -> held b before -> held b after.
Proof. destruct 1; intros [L Stack]; (split; [|exact Stack]; propagate). Qed.
Local Lemma signal_live b p config before reply after config' :
  ProductionSignalSetup.signal_setup_reply p config before reply after config' -> held b before -> held b after.
Proof. destruct 1; intros [L Stack]; (split; [|exact Stack]; propagate). Qed.

Local Lemma visible_self s pid st m : mapping (host_of s) = None ->
  import_shared (visible_mapping s (Some pid)) (state_mem st) = Some m -> with_mem st m = st.
Proof.
  unfold visible_mapping. intros Map. rewrite Map. destruct (uses_shared_view s (Some pid));
    intros [= <-]; destruct st; reflexivity.
Qed.
Theorem external_preserves_stream b points program pid reply s s' : mapping (host_of s) = None ->
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  stream_at b pid s -> stream_at b pid s'.
Proof.
  intros Map [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]] G.
  - destruct Print as [s pid p before imported reply after view updated At Life Import Reply Export].
    rewrite (visible_self _ _ _ _ Map Import) in Reply.
    apply publish. exact (diagnostic _ _ _ _ _ _ _ _ Reply (G _ _ At Life)).
  - destruct Unmap; congruence.
  - destruct Kill as [s pid p child before imported reply after view pending _ _ _ At Life Import Reply Export].
    rewrite (visible_self _ _ _ _ Map Import) in Reply. destruct (G _ _ At Life) as [L Heap].
    apply publish. exact (conj (kill_live _ _ _ _ _ _ _ _ _ Reply L) Heap).
  - destruct Signal as [s pid p before imported reply after view configured _ At Life Import Reply Export].
    rewrite (visible_self _ _ _ _ Map Import) in Reply. destruct (G _ _ At Life) as [L Heap].
    apply publish. exact (conj (signal_live _ _ _ _ _ _ _ Reply L) Heap).
  - destruct Libc as [s pid p before imported after view updated At Life Import Reply Export].
    rewrite (visible_self _ _ _ _ Map Import) in Reply.
    apply publish. exact (libc_live _ _ _ _ _ _ _ Reply (G _ _ At Life)).
  - destruct Output as [s pid reply p before imported returned view effects At Life Import Reply Export].
    rewrite (visible_self _ _ _ _ Map Import) in Reply. destruct (G _ _ At Life) as [L Heap].
    apply publish. exact (conj (file_output _ _ _ _ _ _ _ _ _ Reply L) Heap).
  - exact (file_input _ _ _ _ _ _ Input G).
  - exact (reader_preserves_stream _ _ _ _ _ _ Reader G).
  - contradiction.
Qed.
