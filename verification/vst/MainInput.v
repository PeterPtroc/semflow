From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require ConfigLineInput ConfigReadEOF ConfigWords Input.

#[local] Existing Instance MainWait.CompSpecs.
Local Close Scope string_scope.

Definition t_file := Tstruct __IO_FILE noattr.
Definition t_config := Tstruct _Config noattr.
Definition t_stat := Tstruct _stat noattr.
Definition path_type := tptr tuchar.

Record InputFile := input_file {
  file_contents : list ascii;
  file_metadata : reptype t_stat
}.

Definition fresh_input file := ConfigLineInput.input_stream (file_contents file) false false.
Definition result_code (ok : bool) := if ok then Int.zero else Int.mone.
Definition opened_pointer (opened : option (val * int)) :=
  match opened with Some (f, _) => f | None => nullval end.
Definition opened_valid (opened : option (val * int)) :=
  match opened with Some (f, fd) => isptr f /\ 0 <= Int.signed fd | None => True end.
Definition input_stat info file (ok : bool) :=
  if ok then data_at Tsh t_stat (file_metadata file) info else data_at_ Tsh t_stat info.

Definition mode_text := ConfigWords.bytes "r"%string.
Definition stat_error := ConfigWords.bytes "stat input"%string.
Definition close_error := ConfigWords.bytes "close input"%string.
Definition read_literals gv := (cstring Ers mode_text (gv ___stringlit_1) *
  cstring Ers stat_error (gv ___stringlit_2) * cstring Ers close_error (gv ___stringlit_3))%logic.

Theorem read_input_literals_generated :
  map (@gvar_init type) [v___stringlit_1; v___stringlit_2; v___stringlit_3] =
  map ConfigReadEOF.literal_bytes ["r"%string; "stat input"%string; "close input"%string].
Proof. reflexivity. Qed.

Inductive ReadReceipt := OpenFailed | ClosedInput (parsed : option bool) (closed_normally : bool).
Definition attempted_parse receipt := match receipt with
  | OpenFailed => None | ClosedInput parsed _ => parsed
  end.
Definition has_file_stat receipt := match attempted_parse receipt with Some _ => true | None => false end.
Definition read_ok receipt := match receipt with ClosedInput (Some true) true => true | _ => false end.
Definition accepted file parsed := parsed = Some true ->
  exists conf records, Input.valid_input (file_contents file) conf records.

Section InputCalls.
Context (source_at : val -> InputFile -> mpred).
Context (file_at : val -> int -> InputFile -> ConfigLineInput.InputStream -> mpred).
Context (config_at : val -> InputFile -> option bool -> mpred).
Context (diagnostics_at : list (list byte * int) -> mpred).

Definition fopen_read_spec := DECLARE _fopen
  WITH sh : share, path : val, text : list byte, mode : val, file : InputFile, ep : val, err : int
  PRE [ path_type, path_type ] PROP (readable_share sh) PARAMS (path; mode)
    SEP (cstring sh text path; cstring Ers mode_text mode; source_at path file; errno_at ep err)
  POST [ tptr t_file ] EX opened : option (val * int), EX e : int,
    PROP (opened_valid opened) RETURN (opened_pointer opened)
    SEP (cstring sh text path; cstring Ers mode_text mode; source_at path file; errno_at ep e;
         match opened with Some (stream, fd) => file_at stream fd file (fresh_input file) | None => emp end).

Definition fileno_read_spec := DECLARE _fileno
  WITH stream : val, fd : int, file : InputFile
  PRE [ tptr t_file ] PROP (0 <= Int.signed fd) PARAMS (stream)
    SEP (file_at stream fd file (fresh_input file))
  POST [ tint ] PROP () RETURN (Vint fd) SEP (file_at stream fd file (fresh_input file)).

Definition fstat_read_spec := DECLARE _fstat
  WITH stream : val, fd : int, file : InputFile, info : val, ep : val, err : int
  PRE [ tint, tptr t_stat ] PROP () PARAMS (Vint fd; info)
    SEP (file_at stream fd file (fresh_input file); data_at_ Tsh t_stat info; errno_at ep err)
  POST [ tint ] EX ok : bool, EX e : int, PROP () RETURN (Vint (result_code ok))
    SEP (file_at stream fd file (fresh_input file); input_stat info file ok; errno_at ep e).

(* The callable cross-unit parser contract remains an import here. *)
Definition input_parser_spec := DECLARE _config_read
  WITH stream : val, fd : int, file : InputFile, cfg : val, ep : val, err : int,
       log : list (list byte * int)
  PRE [ tptr t_file, tptr t_config ] PROP () PARAMS (stream; cfg)
    SEP (file_at stream fd file (fresh_input file); config_at cfg file None; errno_at ep err; diagnostics_at log)
  POST [ tint ] EX ok : bool, EX state : ConfigLineInput.InputStream, EX e : int, EX emitted : list (list byte * int),
    PROP (accepted file (Some ok)) RETURN (Vint (result_code ok))
    SEP (file_at stream fd file state; config_at cfg file (Some ok); errno_at ep e;
         diagnostics_at (log ++ emitted)).

(* The Linux stdio wrapper consumes the FILE token even when it returns EOF.
   No later caller can reuse that stream or its borrowed descriptor. *)
Definition fclose_read_spec := DECLARE _fclose
  WITH stream : val, fd : int, file : InputFile, state : ConfigLineInput.InputStream, ep : val, err : int
  PRE [ tptr t_file ] PROP () PARAMS (stream) SEP (file_at stream fd file state; errno_at ep err)
  POST [ tint ] EX ok : bool, EX e : int, PROP () RETURN (Vint (result_code ok)) SEP (errno_at ep e).

Definition perror_input_spec := DECLARE _perror
  WITH sh : share, p : val, text : list byte, ep : val, err : int, log : list (list byte * int)
  PRE [ path_type ] PROP (readable_share sh) PARAMS (p)
    SEP (cstring sh text p; errno_at ep err; diagnostics_at log)
  POST [ tvoid ] EX e : int, PROP () RETURN ()
    SEP (cstring sh text p; errno_at ep e; diagnostics_at (log ++ [(text, err)])).

Definition read_input_spec := DECLARE _read_input
  WITH sh : share, path : val, text : list byte, file : InputFile, cfg : val, info : val,
       gv : globals, ep : val, err : int, log : list (list byte * int)
  PRE [ path_type, tptr t_config, tptr t_stat ]
    PROP (readable_share sh; isptr cfg) PARAMS (path; cfg; info) GLOBALS (gv)
    SEP (cstring sh text path; source_at path file; data_at_ Tsh t_stat info; config_at cfg file None;
         read_literals gv; errno_at ep err; diagnostics_at log)
  POST [ tint ] EX receipt : ReadReceipt, EX e : int, EX history : list (list byte * int),
    PROP (accepted file (attempted_parse receipt)) RETURN (Vint (result_code (read_ok receipt)))
    SEP (cstring sh text path; source_at path file; input_stat info file (has_file_stat receipt);
         config_at cfg file (attempted_parse receipt); read_literals gv; errno_at ep e; diagnostics_at history).

Definition input_Gprog : funspecs := ltac:(with_library prog [fopen_read_spec; fileno_read_spec;
  fstat_read_spec; input_parser_spec; fclose_read_spec; perror_input_spec; read_input_spec]).

Theorem body_read_input :
  (forall stream fd file state, file_at stream fd file state |-- weak_valid_pointer stream) ->
  semax_body Vprog input_Gprog f_read_input read_input_spec.
Proof.
  intro LiveStream. start_function. unfold read_literals. repeat progress flatten_sepcon_in_SEP.
  forward_call (sh, path, text, gv ___stringlit_1, file, ep, err).
  Intros opened_reply. destruct opened_reply as [opened e]. cbn [fst snd] in *.
  forward_if
    (EX stream : val, EX fd : int,
     PROP (isptr stream; 0 <= Int.signed fd)
     LOCAL (temp _input stream; temp _path path; temp _config cfg; temp _info info; gvars gv)
     SEP (file_at stream fd file (fresh_input file); cstring sh text path; source_at path file;
          data_at_ Tsh t_stat info; config_at cfg file None; cstring Ers mode_text (gv ___stringlit_1);
          cstring Ers stat_error (gv ___stringlit_2); cstring Ers close_error (gv ___stringlit_3);
          errno_at ep e; diagnostics_at log))%assert.
  - destruct opened as [[stream fd] |]; cbn [opened_pointer opened_valid] in *.
    + assert (Ptr : isptr stream) by tauto.
      destruct stream as [| | | | |b ofs]; try contradiction.
      change (denote_tc_test_eq (Vptr b ofs) (Vlong (Int64.repr 0))) with
        ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (Vptr b ofs))%logic).
      apply andp_right; [apply prop_right; reflexivity |].
      eapply derives_trans with (Q := (file_at (Vptr b ofs) fd file (fresh_input file) * TT)%logic).
      * cancel.
      * apply sepcon_weak_valid_pointer1, LiveStream.
    + change (denote_tc_test_eq nullval (Vlong (Int64.repr 0))) with
        ((!! (Int64.zero = Int64.zero) && !! (Int64.repr 0 = Int64.zero))%logic).
      apply andp_right; apply prop_right; reflexivity.
  - destruct opened as [[stream fd] |]; cbn [opened_pointer opened_valid] in *.
    + exfalso. destruct stream; intuition discriminate.
    + forward_call (sh, path, text, ep, e, log).
      Intros e'. forward.
      Exists OpenFailed e' (log ++ [(text, e)]). unfold read_literals. entailer!. unfold accepted. discriminate.
  - destruct opened as [[stream fd] |]; cbn [opened_pointer opened_valid] in *.
    + forward. Exists stream fd. entailer!; tauto.
    + contradiction.
  - Intros stream fd. forward.
    forward_call (stream, fd, file). forward_call (stream, fd, file, info, ep, e).
    Intros stat_reply. destruct stat_reply as [has_stat stat_errno]. cbn [fst snd] in *.
    forward_if
      (EX parsed : option bool, EX state : ConfigLineInput.InputStream, EX last_errno : int, EX past : list (list byte * int),
       PROP (accepted file parsed)
       LOCAL (temp _input stream; temp _result (Vint (result_code (match parsed with Some ok => ok | None => false end))); gvars gv)
       SEP (file_at stream fd file state; cstring sh text path; source_at path file;
            input_stat info file (match parsed with Some _ => true | None => false end); config_at cfg file parsed;
            cstring Ers mode_text (gv ___stringlit_1); cstring Ers stat_error (gv ___stringlit_2);
            cstring Ers close_error (gv ___stringlit_3); errno_at ep last_errno; diagnostics_at past))%assert.
    + destruct has_stat; cbn [result_code] in *.
      { exfalso. match goal with H : Int.zero = _ |- _ => vm_compute in H; discriminate end. }
      forward_call (Ers, gv ___stringlit_2, stat_error, ep, stat_errno, log).
      Intros e'. Exists (@None bool) (fresh_input file) e' (log ++ [(stat_error, stat_errno)]).
      unfold accepted. entailer!.
    + destruct has_stat; cbn [result_code] in *.
      2: { exfalso. match goal with H : Int.mone <> _ |- _ => apply H; reflexivity end. }
      forward_call (stream, fd, file, cfg, ep, stat_errno, log).
      Intros parse_reply. destruct parse_reply as [[[parsed state] call_errno] emitted]. cbn [fst snd] in *.
      forward. Exists (Some parsed) state call_errno (log ++ emitted). entailer!.
    + Intros parsed state last_errno past.
      forward_call (stream, fd, file, state, ep, last_errno).
      Intros close_reply. destruct close_reply as [closed close_errno]. cbn [fst snd] in *.
      forward_if
        (EX final_errno : int, EX final_log : list (list byte * int),
         PROP () LOCAL (temp _result (Vint (result_code (read_ok (ClosedInput parsed closed)))))
         SEP (cstring sh text path; source_at path file; input_stat info file (has_file_stat (ClosedInput parsed closed));
              config_at cfg file parsed; read_literals gv; errno_at ep final_errno; diagnostics_at final_log))%assert.
      * destruct closed; cbn [result_code] in *.
        { exfalso. match goal with H : Int.zero = _ |- _ => vm_compute in H; discriminate end. }
        forward_call (Ers, gv ___stringlit_3, close_error, ep, close_errno, past).
        Intros e'. forward. Exists e' (past ++ [(close_error, close_errno)]).
        unfold read_literals. destruct parsed as [[|] |]; entailer!; apply derives_refl.
      * destruct closed; cbn [result_code] in *.
        2: { exfalso. match goal with H : Int.mone <> _ |- _ => apply H; reflexivity end. }
        forward. Exists close_errno past. unfold read_literals. destruct parsed as [[|] |]; entailer!; apply derives_refl.
      * Intros final_errno final_log. forward.
        Exists (ClosedInput parsed closed) final_errno final_log. entailer!; first [assumption | apply derives_refl].
Qed.
End InputCalls.

Theorem successful_read_input file receipt : accepted file (attempted_parse receipt) -> read_ok receipt = true ->
  receipt = ClosedInput (Some true) true /\
  exists conf records, Input.valid_input (file_contents file) conf records.
Proof.
  destruct receipt as [|[[|] |] []]; cbn [read_ok attempted_parse]; intros Parsed Ok; try discriminate.
  split; [reflexivity | apply Parsed; reflexivity].
Qed.
