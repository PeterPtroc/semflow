From Coq Require Import List.
From VST.floyd Require Import proofauto.
From compcert Require Import Globalenvs.
From SemFlow Require Import ConfigClight ConfigReadEndStep ConfigReadErrorStep ConfigReadOpen
  ConfigReadCopyStep ConfigReadStack ConfigRecordDispatchStep MainReadClose ProcessDiagnostics ProductionReaderEnd
  ProductionReaderLine ProductionReaderWidth ProductionReaderCommit ProductionReaderTaskReturn.
From SemFlow Require MainClight ProgramLink ConfigTask.
Import ListNotations.

(* The parser uses the original translation unit's identifiers in its
   VST predicates and the renamed identifiers in linked Clight. Use one
   address interpretation for all literals and for stderr. *)
Definition parser_globals (program : Clight.program) : globals :=
  fun id => match Genv.find_symbol (Clight.globalenv program) (config_global id) with
            | Some b => Vptr b Ptrofs.zero | None => Vundef end.

Lemma parser_literal_address program id b :
  Genv.find_symbol (Clight.globalenv program) (config_global id) = Some b ->
  return_address_matches (Clight.globalenv program) (parser_globals program) id.
Proof. intro Found. exists b. split; [exact Found | unfold parser_globals; now rewrite Found]. Qed.

Definition parser_symbol_bundle (program : Clight.program) :=
  let ge := Clight.globalenv program in let gv := parser_globals program in
  exists wb label fmt close cell,
    ReaderLineSymbols ge gv wb label fmt /\ reader_end_symbols ge gv /\
    return_address_matches ge gv ___stringlit_19 /\
    gv _whitespace = Vptr wb Ptrofs.zero /\ gv ___stringlit_22 = Vptr label Ptrofs.zero /\
    gv ___stringlit_23 = Vptr fmt Ptrofs.zero /\ Genv.find_symbol ge read_close_label = Some close /\
    Genv.find_symbol ge _stderr = Some cell /\ gv _stderr = Vptr cell Ptrofs.zero.

Definition parser_global_ids :=
  [_whitespace; _roles; _types; ___stringlit_1; ___stringlit_2; ___stringlit_3; ___stringlit_4; ___stringlit_5;
   ___stringlit_6; ___stringlit_7; ___stringlit_8; ___stringlit_9; ___stringlit_10; ___stringlit_11;
   ___stringlit_12; ___stringlit_13; ___stringlit_14; ___stringlit_15; ___stringlit_16; ___stringlit_17;
   ___stringlit_18; ___stringlit_19; ___stringlit_20; ___stringlit_21; ___stringlit_22; ___stringlit_23; _stderr].

Definition parser_linked_globals := read_close_label :: map config_global parser_global_ids.

(* Compute the linked global environment once, checking only which
   required symbol lookups are present. *)
Local Lemma parser_symbols_linked :
  match ProgramLink.linked with
  | Some p => let ge := Clight.globalenv p in
      forallb (fun id => match Genv.find_symbol ge id with Some _ => true | None => false end) parser_linked_globals = true
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem linked_parser_symbol_bundle program :
  ProgramLink.linked = Some program -> parser_symbol_bundle program.
Proof.
  intro Linked. pose proof parser_symbols_linked as Checked. rewrite Linked in Checked.
  cbn zeta in Checked.
  pose proof (proj1 (forallb_forall _ _) Checked) as Present.
  assert (Find : forall id, In id parser_linked_globals -> exists b, Genv.find_symbol (Clight.globalenv program) id = Some b).
  { intros id Inside. specialize (Present id Inside).
    cbn beta in Present.
    destruct (Genv.find_symbol (Clight.globalenv program) id) as [b |] eqn:Symbol; [now exists b|discriminate Present]. }
  assert (ConfigFind : forall id, In id parser_global_ids ->
      return_address_matches (Clight.globalenv program) (parser_globals program) id).
  { intros id Known.
    destruct (Find (config_global id)) as (b & B); [unfold parser_linked_globals; right; now apply in_map|].
    now apply (parser_literal_address _ _ b). }
  set (ge := Clight.globalenv program) in *.
  set (gv := parser_globals program) in *.
  destruct (ConfigFind _whitespace ltac:(cbn [parser_global_ids In]; tauto)) as (wb & White & WhiteAddr).
  destruct (ConfigFind ___stringlit_22 ltac:(cbn [parser_global_ids In]; tauto)) as (label & Copy & CopyAddr).
  destruct (ConfigFind ___stringlit_23 ltac:(cbn [parser_global_ids In]; tauto)) as (fmt & Format & FormatAddr).
  destruct (ConfigFind _stderr ltac:(cbn [parser_global_ids In]; tauto)) as (cell & Stderr & StderrAddr).
  destruct (Find read_close_label ltac:(unfold parser_linked_globals; now left)) as (close & Close).
  exists wb, label, fmt, close, cell. split.
  - constructor; [exact White | exact Copy | | | |exact Format].
    + unfold width_literal_symbols. repeat split; apply ConfigFind; cbn [parser_global_ids In]; tauto.
    + intro has. destruct has; apply ConfigFind; cbn [parser_global_ids In bad_keyword_symbol]; tauto.
    + unfold reader_handler_symbols, task_handler_symbols.
      repeat split; try (apply ConfigFind; cbn [parser_global_ids In]; tauto).
      intro why. destruct why; apply ConfigFind; cbn [parser_global_ids In ConfigTask.rejection_literal]; tauto.
  - split.
    + unfold reader_end_symbols. repeat split; apply ConfigFind; cbn [parser_global_ids In]; tauto.
    + split.
      * apply ConfigFind. cbn [parser_global_ids In]; tauto.
      * exact (conj WhiteAddr (conj CopyAddr (conj FormatAddr (conj Close (conj Stderr StderrAddr))))).
Qed.

Lemma parser_stderr_binds_report program file_log fmt cell :
  Genv.find_symbol (Clight.globalenv program) _stderr = Some cell ->
  parser_globals program _stderr = Vptr cell Ptrofs.zero ->
  Genv.find_symbol (Clight.globalenv program) linked_report_fmt = Some fmt ->
  isptr (stderr_pointer file_log) ->
  reader_report_bindings (Clight.globalenv program) (parser_globals program) file_log fmt.
Proof.
  intros Cell Addr Format Pointer. destruct (stderr_pointer file_log) as [| | | | |b ofs] eqn:Ptr; try contradiction.
  exists cell, b, ofs. exact (conj Ptr (conj Cell (conj Addr Format))).
Qed.
