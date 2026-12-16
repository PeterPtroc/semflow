From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigLex.
From SemFlow Require Input.

Record InputStream := input_stream {
  unread : list ascii;
  at_eof : bool;
  has_error : bool
}.

(* Logical file position and the sticky stdio indicators for a fixed input.
   A final unterminated line may be returned successfully with EOF set. *)
Inductive normal_read : InputStream -> option (list ascii) -> InputStream -> Prop :=
| ReadThroughNewline front rest : ~ In lf front ->
    normal_read (input_stream (front ++ lf :: rest) false false) (Some (front ++ [lf]))
      (input_stream rest false false)
| ReadFinalLine line : line <> [] -> ~ In lf line ->
    normal_read (input_stream line false false) (Some line) (input_stream [] true false)
| ReadCleanEOF eof : normal_read (input_stream [] eof false) None (input_stream [] true false).

Definition ssize_line (line : list ascii) := 0 < Zlength line < Int64.max_signed.
Definition reply_fits reply := match reply with Some line => ssize_line line | None => True end.

Inductive ReadFailure := StreamIO | BufferAllocation | LengthOverflow.
Inductive ReadStatus := CleanRead | ReadFailed (why : ReadFailure) | ErrorAlreadySet.

(* Calls may allocate and consume a prefix before failing. In particular,
   glibc can return a positive count after an I/O fault on a partial line.
   The error indicator must then stay set, including on the next call. *)
Inductive getline_effect : InputStream -> option (list ascii) -> InputStream -> ReadStatus -> Prop :=
| ReadNormally before reply after : normal_read before reply after -> reply_fits reply ->
    getline_effect before reply after CleanRead
| ReadPartial prefix rest : ~ In lf prefix -> ssize_line prefix ->
    getline_effect (input_stream (prefix ++ rest) false false) (Some prefix)
      (input_stream rest false true) (ReadFailed StreamIO)
| ReadIOFailure rest :
    getline_effect (input_stream rest false false) None (input_stream rest false true) (ReadFailed StreamIO)
| ReadAllocationFailure prefix rest eof : ~ In lf prefix ->
    (eof = true -> prefix = [] /\ rest = []) ->
    getline_effect (input_stream (prefix ++ rest) eof false) None
      (input_stream rest eof true) (ReadFailed BufferAllocation)
| ReadLengthOverflow prefix rest payload after : ~ In lf prefix ->
    normal_read (input_stream (prefix ++ rest) false false) (Some payload) after ->
    Int64.max_signed <= Zlength payload ->
    getline_effect (input_stream (prefix ++ rest) false false) None
      (input_stream rest false true) (ReadFailed LengthOverflow)
| ReadOnErroredStream rest eof :
    getline_effect (input_stream rest eof true) None (input_stream rest eof true) ErrorAlreadySet.

Definition getline_count (reply : option (list ascii)) :=
  match reply with Some line => Zlength line | None => -1 end.
Definition getline_value reply := Vlong (Int64.repr (getline_count reply)).

Theorem getline_effect_fits s reply s' status : getline_effect s reply s' status -> reply_fits reply.
Proof. intro Read. inversion Read; subst; simpl; auto. Qed.

Theorem getline_count_signed reply : reply_fits reply ->
  Int64.signed (Int64.repr (getline_count reply)) = getline_count reply.
Proof.
  intro Fit. apply Int64.signed_repr. destruct reply as [line |].
  - change (0 < Zlength line < Int64.max_signed) in Fit.
    change (-9223372036854775808 <= Zlength line <= Int64.max_signed). lia.
  - vm_compute. intuition discriminate.
Qed.

Theorem getline_error_is_sticky s reply s' status : getline_effect s reply s' status ->
  has_error s = true -> reply = None /\ has_error s' = true.
Proof.
  intros Read Already. inversion Read; subst; try discriminate; auto.
  match goal with H : normal_read _ _ _ |- _ => destruct H; discriminate end.
Qed.

Theorem getline_only_clean_eof s s' status : getline_effect s None s' status ->
  (at_eof s' = true /\ has_error s' = false) <-> unread s = [] /\ status = CleanRead.
Proof.
  intro Read. inversion Read; subst; cbn [at_eof has_error unread]; try (intuition discriminate).
  match goal with H : normal_read _ None _ |- _ => inversion H; subst; cbn; tauto end.
Qed.

Lemma nonempty_normal_read_decreases s line s' : normal_read s (Some line) s' ->
  (Datatypes.length (unread s') < Datatypes.length (unread s))%nat.
Proof.
  intro Read. inversion Read; subst; cbn [unread].
  - rewrite app_length; simpl; lia.
  - destruct line; simpl in *; [contradiction | lia].
Qed.

Inductive normal_file_reads : InputStream -> list (list ascii) -> Prop :=
| FileReadEnd s last : normal_read s None last -> normal_file_reads s []
| FileReadLine s line middle lines : normal_read s (Some line) middle ->
    normal_file_reads middle lines -> normal_file_reads s (line :: lines).

Lemma normal_read_nonempty s line s' : normal_read s (Some line) s' -> unread s <> [].
Proof.
  intro Read. pose proof (nonempty_normal_read_decreases _ _ _ Read). intro Empty. rewrite Empty in H. simpl in H. lia.
Qed.

Lemma no_normal_reads_after_empty s lines : normal_file_reads s lines -> unread s = [] -> lines = [].
Proof.
  intros Reads Empty. destruct Reads; [reflexivity |]. exfalso. eapply normal_read_nonempty; eassumption.
Qed.

Theorem normal_file_reads_refine_lines s lines : normal_file_reads s lines -> normal_lines (unread s) lines.
Proof.
  intro Reads. induction Reads as [s last Finished | s line middle lines Chunk More IH].
  - inversion Finished; constructor.
  - inversion Chunk; subst; cbn [unread] in *.
    + now constructor.
    + assert (lines = []) as -> by (eapply no_normal_reads_after_empty; [exact More | reflexivity]).
      now constructor.
Qed.

Theorem normal_file_reads_lex s lines : normal_file_reads s lines ->
  Input.lex [] (unread s) = concat (map (Input.lex []) lines).
Proof. intro Reads. apply lex_normal_lines. now apply normal_file_reads_refine_lines. Qed.

Theorem normal_read_exists remaining eof : (eof = true -> remaining = []) ->
  exists reply after, normal_read (input_stream remaining eof false) reply after.
Proof.
  intro Coherent. destruct eof.
  { specialize (Coherent eq_refl); subst remaining. do 2 eexists. constructor. }
  destruct (split_run (fun c => negb (Ascii.eqb c lf)) remaining) as (prefix & [|nl rest] & Read & Prefix & Stop).
  all: assert (~ In lf prefix) as NoLF by
    (intro Inside; rewrite Forall_forall in Prefix; specialize (Prefix lf Inside);
     rewrite Ascii.eqb_refl in Prefix; discriminate).
  - rewrite Read, app_nil_r. destruct prefix as [|c prefix].
    + do 2 eexists. apply ReadCleanEOF.
    + do 2 eexists. apply ReadFinalLine; [discriminate | exact NoLF].
  - apply Bool.negb_false_iff, Ascii.eqb_eq in Stop. subst nl. rewrite Read.
    do 2 eexists. now apply ReadThroughNewline.
Qed.
