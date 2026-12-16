From Coq Require Import Lia List ZArith Strings.String.
From VST.zlist Require Import sublist.
From compcert Require Import Integers Values.
From SemFlow Require Import ProductionCsvLine ProductionDecimal ProductionFormat ProductionFormatBounds ProductionLoggedRow
  ProductionPublicRows ProductionPublicText ProductionResultWord.
From SemFlow Require ConfigActors ConfigTask ConfigTaskRefinement ConfigWords Input Observation.
Import ListNotations.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition event_name (code : Z) := ConfigWords.bytes
  (match code with 0 => "REQ_PUT" | 1 => "PUT" | 2 => "REQ_GET" | 3 => "GET" | 4 => "DONE" | _ => "REAP" end)%string.
Definition actor_bytes a := ConfigWords.bytes (Input.actor_name (ConfigActors.actor_key a)).
Definition row_prefix seq code a pid := prefix seq (event_name code) (actor_bytes a) pid.
Definition counts_case code := (Z.eqb code 1 || Z.eqb code 3)%bool.
Definition value_case code := (Z.eqb code 4 || Z.eqb code 5)%bool.
Definition row_suffix code kind x y result :=
  if counts_case code then suffix kind (number x) (number y) [dash]
  else if value_case code then suffix kind [dash] [dash] (number (Int.signed result))
  else suffix kind [dash] [dash] [dash].
Definition id_source program tasks id text :=
  (exists j, 0 <= j < Zlength tasks /\ id = task_text tasks j /\ text = ConfigTask.key (Znth j tasks)) \/
  (exists d, dash_symbol program = Some d /\ id = Vptr d Ptrofs.zero /\ text = [dash]).

Lemma prefix_limit seq code a pid : 0 <= seq <= Int.max_unsigned -> 0 <= code <= 5 -> 0 <= pid <= Int.max_signed ->
  Zlength (row_prefix seq code a pid) < 96.
Proof.
  intros Seq Code Pid. apply prefix_fits; [exact Seq| | |change (0 <= pid <= 2147483647) in Pid; change (0 <= pid <= 4294967295); lia].
  - assert (code=0 \/ code=1 \/ code=2 \/ code=3 \/ code=4 \/ code=5) by lia.
    destruct H as [->|[->|[->|[->|[->| ->]]]]]; vm_compute; intro E; discriminate E.
  - unfold actor_bytes, Input.actor_name. destruct (Input.role _), (Input.kind _); change (3 <= 3); lia.
Qed.

Lemma suffix_limit code kind x y result : 0 <= x <= 32 -> 0 <= y <= 32 ->
  Zlength (row_suffix code kind x y result) < 48.
Proof.
  intros X Y. unfold row_suffix. destruct (counts_case code).
  - apply suffix_fits; [apply unsigned_width|apply unsigned_width|change (1 <= 11)]; change Int.max_unsigned with 4294967295; lia.
  - destruct (value_case code); apply suffix_fits; first [apply signed_width, Int.signed_range | rewrite Zlength_cons, Zlength_nil; lia].
Qed.

Local Lemma job_source program conf tasks id job :
  (exists j, 0 <= j < Zlength tasks /\ ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job /\ id = task_text tasks j) ->
  id_source program tasks id (number (Input.task_id job)).
Proof.
  intros (j & Bound & (_ & Key & _) & Eq). left. exists j. split; [exact Bound|]. split; [exact Eq|].
  symmetry. exact (canonical_task_bytes _ _ Key).
Qed.

Theorem record_pieces program conf tasks a e seq id x y :
  Observation.who e = ConfigActors.actor_key a -> result_word (Observation.event e) ->
  encoded program conf tasks a (Observation.event e) id x y ->
  let op := Observation.event e in let code := log_code op in
  exists text, id_source program tasks id text /\ csv_pieces seq e
    (row_prefix (Z.of_nat seq) code a (Observation.pid e)) text
    (row_suffix code (log_kind a op) x y (log_value op)).
Proof.
  intros Who Word (Text & (X & Y & Counts) & Status & Code & Kind). cbn zeta.
  unfold csv_pieces, Observation.csv_fields. rewrite Who.
  destruct (Observation.event e) as [|j|j u v| | |j u v| |j v|z|z];
    try solve [change (0 <= -1 <= 5) in Code; lia].
  all: cbn [log_text] in Text; cbn [result_word] in Word;
    try (destruct Counts as [U V]; subst u v); try (change (z=0) in Status; subst z).
  all: eexists; split; [first [exact (job_source program conf tasks id j Text) |
    (right; destruct Text as (d & D & Eq); exists d; exact (conj D (conj Eq eq_refl)))]|].
  all: do 6 eexists; match type of Kind with context [log_kind ?actor ?op] => exists (log_kind actor op) end; split; [reflexivity|]; split.
  all: try solve [unfold log_kind; first [destruct (Input.task_kind j) | destruct (Input.kind (ConfigActors.actor_key a))]; reflexivity].
  all: split; [reflexivity|]; split; [reflexivity|]; unfold row_suffix;
    cbn [counts_case value_case log_code Z.eqb Pos.eqb orb log_value];
    rewrite ?Z2Nat.id by lia; try rewrite Int.signed_repr by exact Word; reflexivity.
Qed.
