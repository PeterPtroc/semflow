From Coq Require Import List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import ghost predicates_hered.
From VST.veric Require Import ghosts juicy_base juicy_mem own.
From SemFlow Require Import InitialMemoryFrame.
From SemFlow Require ConfigGetlineCall ConfigHeapCalls ConfigLineInput ConfigOwned HeapOracle
  ProcessDiagnostics StdioToken.

Import ListNotations.
Local Transparent mpred Nveric Sveric.

Local Definition stream_entry {A} (handle : val) (state : A) :=
  Some (existT (fun g : Ghost => {a : @G g | valid a}) (exclusive_PCM (val * A))
    (exist _ (Some (handle, state)) I), NoneP).

(* VST's external oracle occupies slot zero. The input and diagnostic
   streams use distinct slots beyond it. *)
Definition reader_initial_ghost f (stream : ConfigLineInput.InputStream) log : ghost :=
  [HeapOracle.oracle_entry (ConfigOwned.heap_members []);
   stream_entry f stream; stream_entry (ProcessDiagnostics.stderr_pointer log) log].

Local Lemma reader_initial_ghost_resources f stream log :
  Own (reader_initial_ghost f stream log) |-- ConfigOwned.heap_ids [] *
    (ConfigGetlineCall.input_stream_at 0 f stream *
     StdioToken.stdio_at 1 (ProcessDiagnostics.stderr_pointer log) log).
Proof.
  set (heap := HeapOracle.oracle_entry (ConfigOwned.heap_members [])).
  set (input := stream_entry f stream).
  set (err := stream_entry (ProcessDiagnostics.stderr_pointer log) log).
  unfold reader_initial_ghost. fold heap input err.
  assert (Heap : join [heap] [None; input; err] [heap; input; err]).
  { constructor; constructor. }
  assert (Stdio : join [None; input] [None; None; err] [None; input; err]).
  { constructor; [constructor|]. constructor; constructor. }
  rewrite (Own_op _ _ _ Heap), (Own_op _ _ _ Stdio).
  unfold heap. rewrite <- HeapOracle.oracle_ownership.
  unfold ConfigOwned.heap_ids. apply sepcon_derives; [apply derives_refl|].
  unfold ConfigGetlineCall.input_stream_at, StdioToken.stdio_at, excl, own.
  apply sepcon_derives; apply exp_right with (x := I); apply derives_refl.
Qed.

Theorem dry_memory_with_reader_tokens m level_number f stream log :
  exists jm, m_dry jm = m /\ level (m_phi jm) = level_number /\ ConfigHeapCalls.heap_matches [] jm /\
    ghost_of (m_phi jm) = reader_initial_ghost f stream log /\
    forall sh p b ofs size, slice_permission p sh ->
      Mem.range_perm m b ofs (ofs + size) Cur p -> owns_slice m (m_phi jm) sh (b, ofs) size.
Proof.
  destruct (initial_memory_with_ghost m level_number (reader_initial_ghost f stream log) eq_refl)
    as (jm & Dry & Level & Ghost & Slices).
  exists jm. refine (conj Dry (conj Level (conj _ (conj Ghost Slices)))).
  unfold ConfigHeapCalls.heap_matches. rewrite Ghost. repeat split; constructor.
Qed.

Theorem reader_tokens_separate w f stream log :
  ghost_of w = reader_initial_ghost f stream log ->
  exists tokens frame, join tokens frame w /\
    (ConfigOwned.heap_ids [] * (ConfigGetlineCall.input_stream_at 0 f stream *
      StdioToken.stdio_at 1 (ProcessDiagnostics.stderr_pointer log) log))%logic tokens.
Proof.
  intro Ghost. destruct (split_ghost_resources w) as (tokens & frame & Joined & Owned).
  exists tokens, frame. split; [exact Joined|].
  rewrite Ghost in Owned. exact (reader_initial_ghost_resources _ _ _ _ Owned).
Qed.
