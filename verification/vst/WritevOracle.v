From Coq Require Import Strings.String.
From VST.msl Require Import predicates_hered.

From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem juicy_extspec.
From SemFlow Require Import ProcessCore ProcessWritev TraceWriteAll WritevMemory HeapOracle.

Local Transparent mpred Nveric Sveric.

Definition output_oracle_at jm (fd : int) (bytes : list byte) :=
  hd_error (compcert_rmaps.R.ghost_of (m_phi jm)) = Some (oracle_entry (fd, bytes : list byte)).

(* The file token in writev_spec advances with the modeled regular-file
   bytes, including short transfers and errors. The caller retains its frame. *)
Theorem writev_call_realizes_contract jm pr fd table pre rem original old out R sg args cc k result returned out' :
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  output_oracle_at jm fd out ->
  vectors_frame table pre rem original (errno_cell pr) old (file_bytes fd out * R)%logic (m_phi jm) ->
  regular_file_writev pr fd out
    (syscall "writev"%string sg args tlong cc [Vint fd; cursor table pre; count_val rem] k (m_dry jm))
    result returned out' ->
  exists n e jm',
    returned = Clight.Returnstate (word64 n) k (m_dry jm') /\
    (n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem))) /\
    out' = out ++ firstn (Z.to_nat n) (flatten rem) /\
    output_oracle_at jm' fd out' /\
    vectors_frame table pre rem original (errno_cell pr) e (file_bytes fd out' * R)%logic (m_phi jm').
Proof.
  intros Table Count Good Oracle Own Call.
  destruct (writev_call_memory jm pr fd table pre rem original old out (file_bytes fd out * R)%logic
      sg args cc k result returned out' Table Count Good Own Call)
    as (n & e & jm1 & Returned & Result & After & Ghost & Bytes).
  assert (AtOne : output_oracle_at jm1 fd out) by (unfold output_oracle_at in *; now rewrite Ghost).
  assert (OracleFrame : (has_ext (fd, out) * vectors_frame table pre rem original (errno_cell pr) e R)%logic
                       (m_phi jm1)).
  { eapply use_derives; [|exact After]. unfold vectors_frame, file_bytes. cancel. }
  destruct (replace_oracle_preserves_frame (fd, out) (fd, out') jm1 _ AtOne OracleFrame)
    as (jm' & Dry & _ & _ & Ghost' & Own').
  exists n, e, jm'. rewrite Dry. split; [exact Returned |]. split; [exact Result |]. split; [exact Bytes |].
  split.
  - unfold output_oracle_at. now rewrite Ghost'.
  - eapply use_derives; [|exact Own']. unfold vectors_frame, file_bytes. cancel.
Qed.
