From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRecordImage ProductionRowFrame
  ProductionRowPreservation ProductionRound ProductionTraceRecord ProductionTraceRelease TraceRecordProof.
Local Open Scope Z_scope.
Local Notation view run t := (mapping (host_of (at_state run t))).

Definition retained run b r start stop := forall a d p e v k x y,
  shared_row (view run start) b r a d p e v k x y -> shared_row (view run stop) b r a d p e v k x y.

Definition receipt run b event stop i :=
  0 <= i < trace_cap /\ (exists pid jm, trace_publication run event pid b i jm) /\ retained run b i (S event) stop.

Definition row_progress run b first event stop i := receipt run b event stop i /\
  forall r, 0 <= r < i -> retained run b r first stop.

Lemma retained_move run b r start t stop : retained run b r start t -> view run stop = view run t ->
  retained run b r start stop.
Proof. unfold retained. intros Keep Map. now rewrite Map. Qed.

Lemma receipt_move run b event t stop i : receipt run b event t i -> view run stop = view run t -> receipt run b event stop i.
Proof. intros (Range & Write & Keep) Map. exact (conj Range (conj Write (retained_move _ _ _ _ _ _ Keep Map))). Qed.

Lemma progress_before run b first t event stop i : row_progress run b t event stop i -> view run t = view run first ->
  row_progress run b first event stop i.
Proof. unfold row_progress, retained. intros Move Map. rewrite Map in Move. exact Move. Qed.

Lemma receipt_pair run b d w s r t u i : receipt run b d w i -> view run s = view run w ->
  row_progress run b s r t (i+1) -> view run u = view run t -> receipt run b d u i /\ receipt run b r u (i+1).
Proof.
  intros (Range & Write & Keep) Pre (Row & Next) Post. split; [|exact (receipt_move _ _ _ _ _ _ Row Post)].
  split; [exact Range|]. split; [exact Write|]. eapply retained_move; [|exact Post].
  intros a x p e v k na nb H. apply (Next i ltac:(lia)). rewrite Pre. exact (Keep _ _ _ _ _ _ _ _ H).
Qed.

Theorem progress_written run b first t event stop i pid actor id jm :
  0 <= i < trace_cap -> trace_publication run event pid b i jm -> row_write_at run t event pid b i actor id jm ->
  view run t = view run first -> view run stop = view run (S event) -> row_progress run b first event stop i.
Proof.
  intros Space Publish (base & bytes & synced & next & _ & Map & Import & _ & Size & Effect & After & Len & Direct) Pre Post.
  split.
  - split; [exact Space|]. split; [now exists pid,jm|]. unfold retained. now rewrite Post.
  - intros r Range a d p e v k x y Old bs raw peer View To.
    rewrite Post, After in View. injection View as <-.
    change (792 + i*32 + 32 <= Z.of_nat (length bytes)) in Size.
    eapply image_import; [exact Direct|exact To|lia|rewrite Len; unfold row_offset; lia|].
    eapply suffix_image; [eapply rows_store; [exact Space|exact Effect|constructor]|exact Range|].
    eapply (Old bytes base synced); [rewrite <- Pre; exact (ProductionQueuePool.visible_backing _ _ _ _ Map)|exact Import].
Qed.
