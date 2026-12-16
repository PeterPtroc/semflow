From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields.
From SemFlow Require ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition check_record := Sifthenelse
  (Ebinop Cop.One (Etempvar _error uchar_ptr) (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint) Sbreak Sskip.
Definition accept_record := Sset _has_config (Ecast (Econst_int Int.one tint) tbool).
Definition after_record_statement := Ssequence check_record
  (Ssequence accept_record (field_cleanup _t'12 _t'18)).

Fixpoint find_after_record (s : statement) : list statement :=
  match s with
  | Ssequence (Sifthenelse (Ebinop Cop.One (Etempvar id _) _ _) Sbreak Sskip)
      (Ssequence (Sset dst _) _) =>
      if andb (Pos.eqb id _error) (Pos.eqb dst _has_config) then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_after_record p ++ find_after_record q
  | _ => []
  end.

Theorem after_record_generated : find_after_record (fn_body f_config_read) = [after_record_statement].
Proof. reflexivity. Qed.

Definition report_pointer (msg : option (val * list byte)) := match msg with
  | Some (p, _) => p
  | None => nullval
  end.
Definition report_string (msg : option (val * list byte)) := match msg with
  | Some (p, bytes) => cstring Ers bytes p
  | None => emp
  end.

(* On failure the live fields belong to the outer cleanup, so this branch
   must leave their count, strings and heap entries alone. On success the
   new configuration flag is visible after the entire prefix is released. *)
Theorem config_read_releases_accepted_record {Espec : OracleKind} p all tail left right msg :
  let n := Zlength all in
  let slots := data_at Tsh field_array (field_slots all tail) p in
  let live := [slots; heap_ids ((left ++ all) ++ right); owned all; report_string msg] in
  Zlength (field_slots all tail) = 6 -> Forall (fun a => 0 < id_size a) all ->
  semax fields_context
    (PROP () LOCAL (lvar _fields field_array p; temp _count (size_word n); temp _error (report_pointer msg))
     (SEPx live))
    (hd Sskip (find_after_record (fn_body f_config_read)))
    {| RA_normal := PROP (msg = None)
       LOCAL (lvar _fields field_array p; temp _count (size_word 0); temp _error nullval;
              temp _has_config (Val.of_bool true))
       SEP (slots; heap_ids (left ++ right));
       RA_break := PROP (msg <> None)
       LOCAL (lvar _fields field_array p; temp _count (size_word n); temp _error (report_pointer msg))
       (SEPx live);
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. intros Extent Sizes. rewrite after_record_generated. cbn [hd].
  pose proof (@semax_release_fields Espec _t'12 _t'18 p all tail left right
      ltac:(now left) Extent Sizes) as Release.
  unfold after_record_statement, check_record, accept_record, uchar_ptr.
  unfold fields_context in *. simplify_func_tycontext. abbreviate_semax.
  destruct msg as [[err bytes] |]; cbn [report_pointer report_string].
  - assert_PROP (isptr err) as ErrPointer by entailer!.
    destruct err as [|i|i|f|f|b ofs]; try contradiction.
    forward_if.
    + entailer!. change (Int.signed Int.zero) with 0.
      change (denote_tc_test_eq (Vptr b ofs) (Vlong (Int64.repr 0))) with
        ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (Vptr b ofs)))%logic.
      apply andp_right; [apply prop_right; reflexivity |].
      apply valid_pointer_weak'.
      eapply derives_trans with (Q := (cstring Ers bytes (Vptr b ofs) * TT)%logic); [cancel |].
      apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity. apply readable_Ers.
    + forward. entailer!.
    + discriminate.
  - forward_if; [congruence |]. forward.
    subst POSTCONDITION.
    eapply semax_pre_post with
      (P' := PROP (0 <= Zlength all <= Zlength all)
             LOCAL (lvar _fields field_array p; temp _count (size_word (Zlength all));
                    temp _error nullval; temp _has_config (Val.of_bool true))
             SEP (data_at Tsh field_array (field_slots all tail) p;
                  heap_ids ((left ++ sublist 0 (Zlength all) all) ++ right);
                  owned (sublist 0 (Zlength all) all)))
      (R' := normal_ret_assert (PROP () LOCAL (lvar _fields field_array p; temp _count (size_word 0);
                            temp _error nullval; temp _has_config (Val.of_bool true))
             SEP (data_at Tsh field_array (field_slots all tail) p; heap_ids (left ++ right)))).
    + rewrite sublist_same by lia. entailer!; pose proof (Zlength_nonneg all); lia.
    + cbn [RA_normal normal_ret_assert abbreviate]. entailer!.
    + cbn [RA_break normal_ret_assert abbreviate]. apply andp_left2, FF_left.
    + cbn [RA_continue normal_ret_assert abbreviate]. apply andp_left2, FF_left.
    + intro v. cbn [RA_return normal_ret_assert abbreviate]. apply andp_left2, FF_left.
    + unfold release_head, release_exit in Release. cbn zeta in Release.
      assert (closed_wrt_modvars (field_cleanup _t'12 _t'18)
        (LOCALx [temp _error nullval; temp _has_config (Val.of_bool true)] (SEPx []))) as Closed by (unfold field_cleanup; auto 50 with closed).
      exact (@semax_frame_PQR [temp _error nullval; temp _has_config (Val.of_bool true)] []
        Espec ConfigWords.CompSpecs _ _ _ _ _ _ _ _ Closed Release).
Qed.
