From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigGetline ConfigReadAdvance.
From SemFlow Require ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition reader_return := Sreturn (Some (Etempvar _result tint)).
Definition reader_cleanup := Ssequence (field_cleanup _t'14 _t'16) (Ssequence line_cleanup reader_return).

Fixpoint find_reader_cleanup (s : statement) : list statement :=
  match s with
  | Ssequence fields (Ssequence line (Sreturn (Some (Etempvar i _)) as ret)) =>
      if Pos.eqb i _result then [Ssequence fields (Ssequence line ret)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_reader_cleanup p ++ find_reader_cleanup q
  | _ => []
  end.

Theorem reader_cleanup_generated : find_reader_cleanup (fn_body f_config_read) = [reader_cleanup].
Proof. reflexivity. Qed.

Definition reader_cleanup_input p all tail line buffer left right result :=
  (PROP () LOCAL (lvar _fields field_array p; temp _count (size_word (Zlength all));
                   lvar _line uchar_ptr line; temp _result (Vint result))
   SEP (data_at Tsh field_array (field_slots all tail) p; owned all;
        data_at Tsh uchar_ptr (buffer_pointer buffer) line; buffer_at buffer;
        heap_ids (((buffer_members buffer ++ left) ++ all) ++ right)))%assert.

Theorem config_read_cleanup_and_return {Espec : OracleKind} p all tail line buffer left right result :
  Zlength (field_slots all tail) = 6 -> Forall (fun a => 0 < id_size a) all -> buffer_extent buffer ->
  semax fields_context (reader_cleanup_input p all tail line buffer left right result)
    (hd Sskip (find_reader_cleanup (fn_body f_config_read)))
    {| RA_normal := VST.msl.seplog.FF; RA_break := VST.msl.seplog.FF; RA_continue := VST.msl.seplog.FF;
       RA_return := fun v =>
         PROP (v = Some (Vint result)) LOCAL ()
         SEP (data_at Tsh field_array (field_slots all tail) p;
              data_at Tsh uchar_ptr (buffer_pointer buffer) line; heap_ids (left ++ right)) |}.
Proof.
  intros Extent Sizes Buffer. rewrite reader_cleanup_generated. cbn [hd reader_cleanup].
  set (line_frame := (LOCALx [lvar _line uchar_ptr line; temp _result (Vint result)]
    (SEPx [data_at Tsh uchar_ptr (buffer_pointer buffer) line; buffer_at buffer]))%assert).
  pose proof (@config_read_releases_fields Espec 1%nat p all tail (buffer_members buffer ++ left) right
    ltac:(lia) Extent Sizes) as Fields.
  rewrite field_cleanups_generated in Fields. cbn [nth] in Fields.
  assert (FieldFrame : closed_wrt_modvars (field_cleanup _t'14 _t'16) line_frame).
  { unfold field_cleanup, line_frame. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ FieldFrame Fields) as FieldsFramed.
  eapply semax_seq with (Q := (release_exit p all tail (buffer_members buffer ++ left) right * line_frame)%logic).
  - eapply semax_pre_post; [| | | | |exact FieldsFramed].
    + unfold release_head, line_frame. cbn zeta. rewrite <- frame_locals_and_resources.
      rewrite sublist_same by lia. unfold reader_cleanup_input.
      pose proof (Zlength_nonneg all). cbn [app]. entailer!.
    + apply andp_left2, derives_refl.
    + cbn [RA_break overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - set (fields_frame := (LOCALx [lvar _fields field_array p; temp _result (Vint result)]
      (SEPx [data_at Tsh field_array (field_slots all tail) p]))%assert).
    pose proof (@config_read_releases_line Espec line buffer (left ++ right)) as Release.
    rewrite line_cleanup_generated in Release. cbn [hd] in Release.
    assert (LineFrame : closed_wrt_modvars line_cleanup fields_frame).
    { unfold line_cleanup, fields_frame. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ LineFrame Release) as ReleaseFramed.
    set (after := (PROP () LOCAL (lvar _line uchar_ptr line)
      SEP (data_at Tsh uchar_ptr (buffer_pointer buffer) line; heap_ids (left ++ right)))%assert).
    eapply semax_seq with (Q := (after * fields_frame)%logic).
    + eapply semax_pre_post; [| | | | |exact ReleaseFramed].
      * unfold line_frame, release_exit, fields_frame. rewrite <- !frame_locals_and_resources.
        rewrite <- app_assoc. cbn [app]. entailer!.
      * apply andp_left2, derives_refl.
      * cbn [RA_break overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      * cbn [RA_continue overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      * intro v. cbn [RA_return overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + unfold after, fields_frame. rewrite <- frame_locals_and_resources. cbn [app].
      unfold fields_context, reader_return. simplify_func_tycontext. abbreviate_semax. Intros.
      (* This fragment returns the local cells to the enclosing function
         proof. Use the return rule directly, before stack-frame elimination. *)
      eapply semax_pre; [|apply semax_return].
      apply andp_right.
      * entailer!.
      * match goal with |- ?Pre |-- _ =>
          assert (Value : Pre |-- local (liftx (eq (Vint result)) (eval_expr (Ecast (Etempvar _result tint) tint))))
            by entailer!
        end.
        rewrite (add_andp _ _ Value) at 1.
        unfold POSTCONDITION, abbreviate. change (ret_type Delta) with tint.
        cbn [RA_return cast_expropt]. unfold_lift.
        intro rho. unfold PROPx, LOCALx, local, lift1. unfold_lift.
        cbn [id fold_right map].
        unfold LiftNatDed'. unfold_lift. unfold SEPx. normalize.
        cbn [prop LiftNatDed].
        apply andp_right; [apply prop_right; intuition congruence | cbn [fold_right_sepcon]; cancel].
Qed.
