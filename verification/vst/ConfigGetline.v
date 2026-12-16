From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigOwned ConfigReadStart.
From SemFlow Require ConfigAllocation ConfigId ConfigLex ConfigWords ConfigNumber ConfigScan ConfigTokenizer WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition t_file := Tstruct __IO_FILE noattr.

Inductive LineBuffer :=
| NoBuffer (capacity_word : int64)
| LiveBuffer (allocation : IdAllocation).

Definition buffer_pointer buffer := match buffer with
  | NoBuffer _ => nullval
  | LiveBuffer a => id_pointer a
  end.
Definition buffer_capacity buffer := match buffer with
  | NoBuffer n => Vlong n
  | LiveBuffer a => size_word (id_size a)
  end.
Definition buffer_members buffer := match buffer with
  | NoBuffer _ => []
  | LiveBuffer a => [a]
  end.
Definition buffer_extent buffer := match buffer with
  | NoBuffer _ => True
  | LiveBuffer a => 0 < id_size a < Ptrofs.modulus
  end.
Definition buffer_at buffer : mpred := match buffer with
  | NoBuffer _ => emp
  | LiveBuffer a => allocation_at a
  end.

Definition line_bytes line := ConfigNumber.token_bytes line ++ [Byte.zero].
Definition line_slack line a :=
  memory_block Tsh (id_size a - Zlength (line_bytes line)) (offset_val (Zlength (line_bytes line)) (id_pointer a)).
Definition line_window line a :=
  (WritevMemory.byte_array Tsh (line_bytes line) (id_pointer a) * line_slack line a)%logic.
Definition getline_buffer_at reply buffer := match reply, buffer with
  | None, _ => buffer_at buffer
  | Some line, LiveBuffer a => line_window line a
  | Some _, NoBuffer _ => FF
  end.
Definition getline_buffer_fits reply buffer := match reply, buffer with
  | None, _ => True
  | Some line, LiveBuffer a => Zlength (line_bytes line) <= id_size a
  | Some _, NoBuffer _ => False
  end.

Lemma line_bytes_size line : Zlength (line_bytes line) = Zlength line + 1.
Proof. unfold line_bytes, ConfigNumber.token_bytes. now rewrite Zlength_app, Zlength_map. Qed.

Theorem getline_payload_for_scan line a :
  Zlength (line_bytes line) <= id_size a < Ptrofs.modulus ->
  line_window line a =
  (WritevMemory.byte_array Tsh (ConfigNumber.token_bytes line) (id_pointer a) *
   (data_at Tsh tuchar (Vubyte Byte.zero) (offset_val (Zlength line) (id_pointer a)) * line_slack line a))%logic.
Proof.
  intro Fit. unfold line_window, WritevMemory.byte_array at 1. unfold line_bytes at 1 2.
  rewrite map_app. cbn [map].
  rewrite (split2_data_at_Tarray_app (Zlength (ConfigNumber.token_bytes line)))
    by (rewrite ?Zlength_app, ?Zlength_map, ?Zlength_cons, ?Zlength_nil; lia).
  rewrite field_address0_offset.
  2: { eapply field_compatible0_cons_Tarray; try reflexivity.
       - apply ConfigAllocation.byte_array_compatible; [apply Zlength_nonneg |].
         rewrite Ptrofs.unsigned_zero, Z.add_0_l.
         change (Zlength (line_bytes line) < Ptrofs.modulus). lia.
       - rewrite Zlength_app. pose proof (Zlength_nonneg (ConfigNumber.token_bytes line)).
         change (Zlength [Byte.zero]) with 1. lia. }
  rewrite Zlength_app, !ConfigId.token_length. change (Zlength [Byte.zero]) with 1.
  replace (Zlength line + 1 - Zlength line) with 1 by lia.
  replace (nested_field_offset (tarray tuchar (Zlength line + 1)) [ArraySubsc (Zlength line)])
    with (Zlength line) by (change (Zlength line = 1 * Zlength line); lia).
  rewrite data_at_tuchar_singleton_array_eq, sepcon_assoc.
  unfold WritevMemory.byte_array. now rewrite ConfigId.token_length.
Qed.

Theorem getline_payload_for_tokenizer line a : ~ In ConfigLex.nul line ->
  line_window line a = (ConfigTokenizer.text_at line (id_pointer a) * line_slack line a)%logic.
Proof.
  intro NoNul. unfold line_window, ConfigTokenizer.text_at, ConfigId.text_at, cstring.
  rewrite data_at_tarray_tschar_tuchar.
  rewrite prop_true_andp by (now rewrite ConfigScan.zero_in_line_bytes).
  unfold WritevMemory.byte_array, line_bytes. rewrite Zlength_app. reflexivity.
Qed.

Theorem line_window_can_be_released line a :
  Zlength (line_bytes line) <= id_size a < Ptrofs.modulus ->
  line_window line a |-- allocation_at a.
Proof.
  intro Fit. unfold line_window, WritevMemory.byte_array, line_slack, allocation_at, id_pointer.
  eapply derives_trans; [apply sepcon_derives; [apply data_at_memory_block | apply derives_refl] |].
  change (sizeof (tarray tuchar (Zlength (line_bytes line)))) with (1 * Z.max 0 (Zlength (line_bytes line))).
  rewrite Z.mul_1_l, Z.max_r by apply Zlength_nonneg.
  change Ptrofs.zero with (Ptrofs.repr 0).
  cbn [offset_val]. rewrite Ptrofs.add_zero_l.
  pose proof (Zlength_nonneg (line_bytes line)).
  rewrite <- memory_block_split by lia.
  replace (Zlength (line_bytes line) + (id_size a - Zlength (line_bytes line))) with (id_size a) by lia.
  apply derives_refl.
Qed.

Definition length_test := Ebinop Olt (Etempvar _length tlong) (Econst_int Int.zero tint) tint.

Fixpoint find_length_guards (s : statement) : list expr :=
  match s with
  | Sifthenelse (Ebinop Olt (Etempvar id _) _ _ as e) p q =>
      if Pos.eqb id _length then [e] else find_length_guards p ++ find_length_guards q
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_length_guards p ++ find_length_guards q
  | _ => []
  end.

Theorem length_test_generated : find_length_guards (fn_body f_config_read) = [length_test].
Proof. reflexivity. Qed.

Theorem getline_length_comparison reply : reply_fits reply ->
  force_val (sem_binary_operation' Olt tlong tint (getline_value reply) (Vint Int.zero)) =
  Val.of_bool (match reply with None => true | Some _ => false end).
Proof.
  intro Fit.
  change (bool2val (Int64.lt (Int64.repr (getline_count reply)) Int64.zero) =
          Val.of_bool (match reply with None => true | Some _ => false end)).
  unfold Int64.lt. rewrite getline_count_signed by exact Fit.
  change (Int64.signed Int64.zero) with 0. destruct reply as [line |]; [|reflexivity].
  change (0 < Zlength line < Int64.max_signed) in Fit.
  cbn [getline_count]. destruct (zlt (Zlength line) 0) as [Neg | _]; [lia | reflexivity].
Qed.

(* getdelim may set errno even when it returns a positive partial line.
   A stream with a pre-existing error returns without reading again. *)
Definition getline_errno (status : ReadStatus) (old current : int) : Prop :=
  match status with
  | CleanRead => True
  | ErrorAlreadySet => current = old
  | ReadFailed StreamIO => 0 < Int.signed current
  | ReadFailed BufferAllocation => current = Int.repr 12
  | ReadFailed LengthOverflow => current = Int.repr 75
  end.

Section StdioContracts.
Context (stream_at : val -> InputStream -> mpred).

(* FILE and its libc-owned buffers are opaque to the C parser. The stream
   predicate is supplied by the file semantics when the external contract
   is composed with the process step. *)
Definition getline_spec := DECLARE _getline
  WITH line : val, capacity : val, f : val, state : InputStream, buffer : LineBuffer, other : list IdAllocation,
       ep : val, old : int
  PRE [ tptr uchar_ptr, tptr tulong, tptr t_file ]
    PROP (isptr f; buffer_extent buffer)
    PARAMS (line; capacity; f)
    SEP (data_at Tsh uchar_ptr (buffer_pointer buffer) line;
         data_at Tsh tulong (buffer_capacity buffer) capacity;
         stream_at f state; buffer_at buffer; heap_ids (buffer_members buffer ++ other); ConfigNumber.errno_at ep old)
  POST [ tlong ] EX reply : option (list ascii), EX state' : InputStream,
    EX status : ReadStatus, EX buffer' : LineBuffer, EX current : int,
    PROP (getline_effect state reply state' status; getline_errno status old current;
          buffer_extent buffer'; getline_buffer_fits reply buffer')
    RETURN (getline_value reply)
    SEP (data_at Tsh uchar_ptr (buffer_pointer buffer') line;
         data_at Tsh tulong (buffer_capacity buffer') capacity;
         stream_at f state'; getline_buffer_at reply buffer'; heap_ids (buffer_members buffer' ++ other);
         ConfigNumber.errno_at ep current).

Definition feof_spec := DECLARE _feof
  WITH f : val, state : InputStream
  PRE [ tptr t_file ] PROP (isptr f) PARAMS (f) SEP (stream_at f state)
  POST [ tint ] PROP () RETURN (Val.of_bool (at_eof state)) SEP (stream_at f state).

Definition ferror_spec := DECLARE _ferror
  WITH f : val, state : InputStream
  PRE [ tptr t_file ] PROP (isptr f) PARAMS (f) SEP (stream_at f state)
  POST [ tint ] PROP () RETURN (Val.of_bool (has_error state)) SEP (stream_at f state).

Definition file_environment := [getline_spec; feof_spec; ferror_spec].
Definition file_context := func_tycontext f_config_read ConfigWords.Vprog file_environment nil.

Fixpoint find_getline (s : statement) : list statement :=
  match s with
  | Ssequence (Scall _ (Evar id _) _) (Sset _ _) =>
      if Pos.eqb id _getline then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_getline p ++ find_getline q
  | _ => []
  end.

Definition getline_fragment := Ssequence
  (Scall (Some _t'1) (Evar _getline (Tfunction [tptr uchar_ptr; tptr tulong; tptr t_file] tlong cc_default))
    [Eaddrof (Evar _line uchar_ptr) (tptr uchar_ptr);
     Eaddrof (Evar _capacity tulong) (tptr tulong); Etempvar _input (tptr t_file)])
  (Sset _length (Etempvar _t'1 tlong)).

Theorem getline_fragment_generated : find_getline (fn_body f_config_read) = [getline_fragment].
Proof. reflexivity. Qed.

Theorem config_read_getline {Espec : OracleKind} f line capacity state buffer other ep old :
  semax file_context
    (PROP (isptr f; buffer_extent buffer)
     LOCAL (lvar _line uchar_ptr line; lvar _capacity tulong capacity; temp _input f)
     SEP (data_at Tsh uchar_ptr (buffer_pointer buffer) line;
          data_at Tsh tulong (buffer_capacity buffer) capacity;
          stream_at f state; buffer_at buffer; heap_ids (buffer_members buffer ++ other); ConfigNumber.errno_at ep old))
    (hd Sskip (find_getline (fn_body f_config_read)))
    (normal_ret_assert
      (EX reply : option (list ascii), EX state' : InputStream, EX status : ReadStatus, EX buffer' : LineBuffer, EX current : int,
       PROP (getline_effect state reply state' status; getline_errno status old current;
          buffer_extent buffer'; getline_buffer_fits reply buffer')
       LOCAL (temp _length (getline_value reply); lvar _line uchar_ptr line; lvar _capacity tulong capacity; temp _input f)
       SEP (data_at Tsh uchar_ptr (buffer_pointer buffer') line;
            data_at Tsh tulong (buffer_capacity buffer') capacity;
            stream_at f state'; getline_buffer_at reply buffer'; heap_ids (buffer_members buffer' ++ other);
         ConfigNumber.errno_at ep current))).
Proof.
  rewrite getline_fragment_generated. cbn [hd].
  unfold getline_fragment, file_context, file_environment, uchar_ptr, t_file.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (line, capacity, f, state, buffer, other, ep, old).
  Intros ret. destruct ret as [[[[reply state'] status] buffer'] current].
  cbn [fst snd] in *. unfold getline_value. forward.
  Exists reply state' status buffer' current. entailer!.
Qed.

Definition file_indicator id dst := Scall (Some dst)
  (Evar id (Tfunction [tptr t_file] tint cc_default)) [Etempvar _input (tptr t_file)].
Definition file_status_fragment := Ssequence (file_indicator _feof _t'2)
  (Sifthenelse (Eunop Onotbool (Etempvar _t'2 tint) tint)
    (Sset _t'3 (Econst_int Int.one tint))
    (Ssequence (file_indicator _ferror _t'4) (Sset _t'3 (Ecast (Etempvar _t'4 tint) tbool)))).

Fixpoint find_file_status (s : statement) : list statement :=
  match s with
  | Ssequence (Scall _ (Evar id _) _) (Sifthenelse _ p q) =>
      if Pos.eqb id _feof then [s] else find_file_status p ++ find_file_status q
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_file_status p ++ find_file_status q
  | _ => []
  end.

Theorem file_status_fragment_generated : find_file_status (fn_body f_config_read) = [file_status_fragment].
Proof. reflexivity. Qed.

Definition bad_read state := orb (negb (at_eof state)) (has_error state).

Theorem config_read_tests_eof_and_error {Espec : OracleKind} f state :
  semax file_context
    (PROP (isptr f) LOCAL (temp _input f) SEP (stream_at f state))
    (hd Sskip (find_file_status (fn_body f_config_read)))
    (normal_ret_assert (PROP () LOCAL (temp _input f; temp _t'3 (Val.of_bool (bad_read state)))
                        SEP (stream_at f state))).
Proof.
  rewrite file_status_fragment_generated. cbn [hd].
  unfold file_status_fragment, file_indicator, file_context, file_environment, t_file.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (f, state).
  destruct state as [remaining eof err]. destruct eof, err; forward_if; try discriminate.
  all: try solve [forward; unfold bad_read; entailer!].
  all: match goal with |- context [stream_at ?file ?s] => forward_call (file, s) end.
  all: forward; unfold bad_read; entailer!.
Qed.

End StdioContracts.
