From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigDispatch ConfigReadStart.
From SemFlow Require ConfigNumber ConfigTask ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition select_width := Ssequence
  (Scall (Some _t'8) (Evar _record_size (Tfunction [uchar_ptr; tbool] tulong cc_default))
    [Etempvar _word uchar_ptr; Etempvar _has_config tbool])
  (Sset _expected (Etempvar _t'8 tulong)).

Definition commit_record := Ssequence
  (Scall (Some _t'11) (Evar _parse_record (Tfunction [tptr t_config; tulong; tptr uchar_ptr] uchar_ptr cc_default))
    [Etempvar _config (tptr t_config); Etempvar _count tulong; Evar _fields field_array])
  (Sset _error (Etempvar _t'11 uchar_ptr)).

Fixpoint find_record_calls (s : statement) : list statement :=
  match s with
  | Ssequence (Scall _ (Evar id _) _) (Sset _ _) =>
      if orb (Pos.eqb id _record_size) (Pos.eqb id _parse_record) then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_record_calls p ++ find_record_calls q
  | _ => []
  end.

Theorem record_calls_generated : find_record_calls (fn_body f_config_read) = [select_width; commit_record].
Proof. reflexivity. Qed.

Definition records_context := func_tycontext f_config_read ConfigWords.Vprog
  [ConfigWords.record_size_spec; parse_record_spec] nil.

Theorem config_read_selects_width {Espec : OracleKind} sh p text configured gv :
  semax records_context
    (PROP (readable_share sh)
     LOCAL (temp _word p; temp _has_config (Val.of_bool configured); gvars gv)
     SEP (cstring sh text p; fold_right_sepcon (ConfigWords.keywords gv)))
    (hd Sskip (find_record_calls (fn_body f_config_read)))
    (normal_ret_assert
      (PROP () LOCAL (temp _expected (size_word (ConfigWords.arity configured text)))
       SEP (cstring sh text p; fold_right_sepcon (ConfigWords.keywords gv)))).
Proof.
  rewrite record_calls_generated. cbn [hd].
  unfold select_width, records_context, uchar_ptr.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (sh, p, text, configured, gv).
  { destruct configured; entailer!. }
  forward. unfold size_word. entailer!.
Qed.

Definition full_fields sh p req tail := data_at sh field_array
  (map ConfigTask.address (words req) ++ tail) p.

Theorem config_read_calls_record_parser {Espec : OracleKind} cfg p sh ep old gv req tail :
  Zlength tail = 6 - width req ->
  semax records_context
    (PROP (readable_share sh; ready req)
     LOCAL (lvar _fields field_array p; temp _config cfg; temp _count (size_word (width req)); gvars gv)
     (SEPx (full_fields sh p req tail :: record_state cfg gv req ++
            ConfigNumber.errno_at ep old :: map (ConfigTask.word_at sh) (words req) ++ diagnostic gv req)))
    (nth 1 (find_record_calls (fn_body f_config_read)) Sskip)
    (normal_ret_assert
      (EX reply : RecordReply, EX e : int, PROP (record_reply_ok req reply)
       LOCAL (temp _error (record_result gv reply); lvar _fields field_array p;
              temp _config cfg; temp _count (size_word (width req)); gvars gv)
       (SEPx (full_fields sh p req tail :: final_record_state cfg gv req reply ++
              ConfigNumber.errno_at ep e :: map (ConfigTask.word_at sh) (words req) ++ diagnostic gv req)))).
Proof.
  intro Extent. rewrite record_calls_generated. cbn [nth].
  unfold commit_record, records_context, uchar_ptr, field_array, full_fields.
  simplify_func_tycontext. abbreviate_semax. Intros.
  unfold field_array, uchar_ptr. rewrite (fields_prefix_and_tail sh p req tail Extent).
  destruct req eqn:Request.
  all: cbn [record_state diagnostic words map app].
  all: flatten_sepcon_in_SEP.
  all: lazymatch type of Request with _ = ?req =>
    forward_call (cfg, p, sh, ep, old, gv, req)
  end.
  all: lazymatch goal with
  | |- syntactic_cancel _ _ _ _ =>
      cbn [record_state record_resources task_state diagnostic words map app];
      repeat first [apply syntactic_cancel_nil
                   | eapply syntactic_cancel_cons_succeed;
                     [find_nth no_evar_cancel_local_tac | cbn [delete_nth]] ]
  | _ => idtac
  end.
  all: Intros ret; destruct ret as [reply e]; cbn [fst snd] in *.
  all: forward; Exists reply e; unfold field_array, uchar_ptr.
  all: lazymatch type of Request with _ = ?req =>
    rewrite (fields_prefix_and_tail sh p req tail Extent)
  end.
  all: cbn [record_state final_record_state record_resources diagnostic words map app]; entailer!.
  all: fold (@app mpred); rewrite !fold_right_sepcon_app.
  all: cbn [fold_right_sepcon]; cancel.
Qed.
