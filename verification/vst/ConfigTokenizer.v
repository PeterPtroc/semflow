From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLex.
From SemFlow Require ConfigWords ConfigNumber ConfigId.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition text_at := ConfigId.text_at Tsh.
Definition bytes_at := ConfigId.raw_prefix Tsh.
Definition delimiters_at p := cstring Ers (ConfigNumber.token_bytes delimiters) p.
Definition pointer_at (xs : list ascii) p := offset_val (Zlength xs) p.

Definition returned_word p r :=
  match r with
  | NoToken => nullval
  | LastWord skip _ | MoreWords skip _ _ _ => pointer_at skip p
  end.

(* The saved pointer either points at the terminating NUL or at the first
   byte after the delimiter overwritten by the current call. *)
Definition continuation rest p r :=
  match r with
  | NoToken => pointer_at rest p
  | LastWord skip word => pointer_at (skip ++ word) p
  | MoreWords skip word sep _ => pointer_at (skip ++ word ++ [sep]) p
  end.

Definition token_storage rest p r : mpred :=
  match r with
  | NoToken => text_at rest p
  | LastWord skip word =>
      (bytes_at skip p * text_at word (pointer_at skip p))%logic
  | MoreWords skip word sep suffix =>
      (bytes_at skip p * (text_at word (pointer_at skip p) *
       text_at suffix (pointer_at (skip ++ word ++ [sep]) p)))%logic
  end.

Lemma last_word_storage_to_continuation sh skip word p :
  let q := pointer_at skip p in
  field_compatible (ConfigId.text_type word) [] q ->
  ~ In Byte.zero (ConfigNumber.token_bytes word) ->
  ConfigId.text_at sh word q =
  (ConfigId.raw_prefix sh word q * ConfigId.text_at sh [] (pointer_at (skip ++ word) p))%logic.
Proof.
  cbn zeta. intros Fit NoNul.
  pose proof (ConfigId.text_split sh word [] (pointer_at skip p)) as Split.
  rewrite app_nil_r in Split. rewrite Split by assumption.
  unfold pointer_at. rewrite Zlength_app, offset_offset_val. reflexivity.
Qed.

Definition context_at p saved := data_at Tsh (tptr tuchar) saved p.
Definition strtok_spec := DECLARE _strtok_r
  WITH first : bool, rest : list ascii, p : val, ctx : val, old : val, delims : val
  PRE [ tptr tuchar, tptr tuchar, tptr (tptr tuchar) ]
    PROP (first = false -> old = p)
    PARAMS ((if first then p else nullval); delims; ctx)
    SEP (text_at rest p; context_at ctx old; delimiters_at delims)
  POST [ tptr tuchar ] EX reply : TokenReply,
    PROP (token_call rest reply)
    RETURN (returned_word p reply)
    SEP (token_storage rest p reply; context_at ctx (continuation rest p reply); delimiters_at delims).

Definition tokenizer_environment := [strtok_spec].
Definition tokenizer_context := func_tycontext f_config_read ConfigWords.Vprog tokenizer_environment nil.

Definition tok_call tmp line := Scall (Some tmp)
  (Evar _strtok_r (Tfunction [tptr tuchar; tptr tuchar; tptr (tptr tuchar)] (tptr tuchar) cc_default))
  [line; Evar _whitespace (tarray tuchar 7);
   Eaddrof (Evar _context (tptr tuchar)) (tptr (tptr tuchar))].

Definition first_word := Ssequence
  (Ssequence (Sset _t'20 (Evar _line (tptr tuchar))) (tok_call _t'6 (Etempvar _t'20 (tptr tuchar))))
  (Sset _word (Etempvar _t'6 (tptr tuchar))).
Definition next_word := Ssequence
  (tok_call _t'7 (Ecast (Econst_int Int.zero tint) (tptr tvoid)))
  (Sset _word (Etempvar _t'7 (tptr tuchar))).

Fixpoint tokenizer_sites (s : statement) : list statement :=
  match s with
  | Ssequence (Ssequence (Sset _ _) (Scall _ (Evar id _) _)) (Sset _ _) =>
      if Pos.eqb id _strtok_r then [s] else []
  | Ssequence (Scall _ (Evar id _) _) (Sset _ _) =>
      if Pos.eqb id _strtok_r then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => tokenizer_sites p ++ tokenizer_sites q
  | _ => []
  end.

Theorem tokenizer_sites_generated : tokenizer_sites (fn_body f_config_read) = [first_word; next_word].
Proof. reflexivity. Qed.

Definition token_finished rest p ctx gv (tail : list mpred) :=
  (EX reply : TokenReply, PROP (token_call rest reply)
   LOCAL (temp _word (returned_word p reply))
   (SEPx (token_storage rest p reply :: context_at ctx (continuation rest p reply) ::
          delimiters_at (gv _whitespace) :: tail)))%assert.

Theorem config_read_first_word {Espec : OracleKind} rest p ctx line gv :
  semax tokenizer_context
    (PROP () LOCAL (lvar _line (tptr tuchar) line; lvar _context (tptr tuchar) ctx; gvars gv)
     SEP (text_at rest p; context_at ctx Vundef; delimiters_at (gv _whitespace);
          data_at Tsh (tptr tuchar) p line))
    (hd Sskip (tokenizer_sites (fn_body f_config_read)))
    (normal_ret_assert (token_finished rest p ctx gv [data_at Tsh (tptr tuchar) p line])).
Proof.
  rewrite tokenizer_sites_generated. cbn [hd].
  unfold first_word, tok_call, tokenizer_context, tokenizer_environment, token_finished, context_at, delimiters_at.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward.
  { unfold text_at, ConfigId.text_at. entailer!. }
  forward_call (true, rest, p, ctx, Vundef, gv _whitespace).
  { unfold context_at, delimiters_at, text_at, ConfigId.text_at. entailer!; auto. }
  Intros reply. forward.
  unfold context_at, delimiters_at. Exists reply. entailer!.
Qed.

Theorem config_read_next_word {Espec : OracleKind} rest p ctx gv :
  semax tokenizer_context
    (PROP () LOCAL (lvar _context (tptr tuchar) ctx; gvars gv)
     SEP (text_at rest p; context_at ctx p; delimiters_at (gv _whitespace)))
    (nth 1 (tokenizer_sites (fn_body f_config_read)) Sskip)
    (normal_ret_assert (token_finished rest p ctx gv [])).
Proof.
  rewrite tokenizer_sites_generated. cbn [nth].
  unfold next_word, tok_call, tokenizer_context, tokenizer_environment, token_finished, context_at, delimiters_at.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (false, rest, p, ctx, p, gv _whitespace).
  { unfold context_at, delimiters_at, text_at, ConfigId.text_at. entailer!; auto. }
  Intros reply. forward.
  unfold context_at, delimiters_at. Exists reply. entailer!.
Qed.
