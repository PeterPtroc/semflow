From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigLineInput ConfigGetline ConfigScan ConfigReadAdvance.
From SemFlow Require ConfigWords ConfigId ConfigNumber ConfigLex WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition increment_line := Sset _line_no
  (Ebinop Oadd (Etempvar _line_no tulong) (Econst_int Int.one tint) tulong).

Fixpoint find_outer_line_scan (s : statement) : list (statement * statement) :=
  match s with
  | Ssequence (Sset dst _ as inc) (Ssequence
      (Ssequence (Ssequence (Sset _ _) (Scall _ (Evar scan _) _)) (Sifthenelse _ _ _) as scan_block) _) =>
      if andb (Pos.eqb dst _line_no) (Pos.eqb scan _memchr) then [(inc, scan_block)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_outer_line_scan p ++ find_outer_line_scan q
  | _ => []
  end.

Theorem outer_line_scan_generated : find_outer_line_scan (fn_body f_config_read) =
  [(increment_line, Ssequence scan_line nul_exit)].
Proof. reflexivity. Qed.

Definition line_scan_stmt (parts : statement * statement) := Ssequence (fst parts) (snd parts).
Definition scanned_line_locals cell number gv :=
  [lvar _line uchar_ptr cell; temp _line_no (size_word number); gvars gv].

(* Only the rejecting arm writes the pending record's origin and error.
   Reuse the rejection proof and retain both locals across the skip arm. *)
Local Lemma nul_check_keeps_record {Espec : OracleKind} b ofs number start line gv :
  let bs := ConfigNumber.token_bytes line in let p := Vptr b ofs in
  let resources := [WritevMemory.byte_array Tsh bs p; embedded_nul_literal gv] in
  semax scan_context
    (PROP () LOCAL (temp _line_no (Vlong number); temp _t'5 (scan_result p bs); gvars gv;
                    temp _error nullval; temp _start_line (Vlong start)) (SEPx resources))
    nul_exit
    {| RA_normal := PROP (~ In ConfigLex.nul line)
       LOCAL (temp _error nullval; temp _start_line (Vlong start)) (SEPx resources);
       RA_break := PROP (In ConfigLex.nul line)
       LOCAL (temp _start_line (Vlong number); temp _error (gv ___stringlit_19)) (SEPx resources);
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. destruct (in_dec Ascii.ascii_dec ConfigLex.nul line) as [Nul | NoNul].
  - pose proof (@config_read_nul_exit Espec Tsh b ofs number line gv) as Check.
    cbn zeta in Check. rewrite config_read_nul_exit_occurs in Check. cbn [hd] in Check.
    eapply semax_pre_post; [| | | | |exact Check].
    + entailer!.
    + cbn [RA_normal]. entailer!.
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + intro v. apply andp_left2, derives_refl.
  - pose proof (proj2 (memchr_null_iff_line_has_no_nul b ofs line) NoNul) as Null.
    rewrite Null. unfold nul_exit, scan_context, scan_environment.
    simplify_func_tycontext. abbreviate_semax. Intros. forward_if.
    + discriminate.
    + forward. entailer!.
Qed.

(* The C counter is unsigned. The number in the logical state may pass
   ULONG_MAX, and its C representation remains size_word number. *)
Theorem config_read_scans_and_checks_nul {Espec : OracleKind} cell number start bytes a gv :
  ssize_line bytes -> Zlength (line_bytes bytes) <= id_size a < Ptrofs.modulus ->
  semax scan_context
    (PROP ()
     (LOCALx (temp _length (getline_value (Some bytes)) :: temp _error nullval ::
              temp _start_line (size_word start) :: scanned_line_locals cell number gv)
       (SEPx [data_at Tsh uchar_ptr (id_pointer a) cell; line_window bytes a; embedded_nul_literal gv])))
    (line_scan_stmt (hd (Sskip, Sskip) (find_outer_line_scan (fn_body f_config_read))))
    {| RA_normal := PROP (~ In ConfigLex.nul bytes)
          (LOCALx (temp _error nullval :: temp _start_line (size_word start) ::
                   scanned_line_locals cell (number + 1) gv)
           (SEPx [data_at Tsh uchar_ptr (id_pointer a) cell; line_window bytes a; embedded_nul_literal gv]));
       RA_break := PROP (In ConfigLex.nul bytes)
          (LOCALx (temp _start_line (size_word (number + 1)) :: temp _error (gv ___stringlit_19) ::
                   scanned_line_locals cell (number + 1) gv)
           (SEPx [data_at Tsh uchar_ptr (id_pointer a) cell; allocation_at a; embedded_nul_literal gv]));
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros Length Extent. rewrite outer_line_scan_generated. unfold line_scan_stmt. cbn [hd fst snd].
  unfold increment_line, scanned_line_locals, scan_context, scan_environment, getline_value, getline_count.
  simplify_func_tycontext. abbreviate_semax. Intros.
  unfold size_word. forward. rewrite add64_repr. change (Int.signed Int.one) with 1.
  destruct a as [block size]. cbn [id_pointer id_size] in *.
  set (next := number + 1).
  assert (Len : Zlength (ConfigNumber.token_bytes bytes) <= Int64.max_signed).
  { rewrite ConfigId.token_length. unfold ssize_line in Length. lia. }
  pose proof (@config_read_scan_line Espec Tsh cell block Ptrofs.zero bytes) as Scan. cbn zeta in Scan.
  rewrite config_read_scan_occurs in Scan. cbn [hd] in Scan.
  set (a := id_allocation block size).
  set (p := id_pointer a).
  set (slack := (data_at Tsh tuchar (Vubyte Byte.zero) (offset_val (Zlength bytes) p) * line_slack bytes a)%logic).
  set (keep := (LOCALx [temp _line_no (size_word next); gvars gv; temp _error nullval; temp _start_line (size_word start)]
    (SEPx [slack; embedded_nul_literal gv]))%assert).
  assert (Closed : closed_wrt_modvars scan_line keep).
  { unfold scan_line, keep. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Closed Scan) as ScanFramed.
  unfold MORE_COMMANDS, abbreviate.
  match type of ScanFramed with semax _ _ _ ?post => eapply semax_seq with (Q := RA_normal post) end.
  - eapply semax_pre_post; [| | | | |exact ScanFramed].
    + unfold keep. rewrite <- frame_locals_and_resources.
      rewrite (getline_payload_for_scan bytes a) by exact Extent. cbn [app].
      rewrite ConfigId.token_length. entailer!.
      * now rewrite ConfigId.token_length in Len.
      * unfold slack, p. cbn [id_pointer]. rewrite sepcon_assoc. apply derives_refl.
    + apply andp_left2, derives_refl.
    + cbn [RA_break overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - pose proof (@nul_check_keeps_record Espec block Ptrofs.zero (Int64.repr next) (Int64.repr start) bytes gv) as Check.
    cbn zeta in Check.
    set (check_keep := (LOCALx [lvar _line uchar_ptr cell; temp _line_no (size_word next); gvars gv]
      (SEPx [data_at Tsh uchar_ptr p cell; slack]))%assert).
    assert (Kept : closed_wrt_modvars nul_exit check_keep).
    { unfold nul_exit, check_keep. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Kept Check) as CheckFramed.
    eapply semax_pre_post; [| | | | |exact CheckFramed].
    + unfold check_keep, keep. cbn [RA_normal frame_ret_assert normal_ret_assert].
      rewrite <- !frame_locals_and_resources. cbn [app]. entailer!.
    + unfold check_keep. cbn [RA_normal frame_ret_assert]. rewrite <- frame_locals_and_resources. cbn [app].
      unfold POSTCONDITION, abbreviate. cbn [RA_normal].
      rewrite (getline_payload_for_scan bytes (id_allocation block size)) by exact Extent.
      unfold slack, p. cbn [id_pointer]. entailer!. apply derives_refl.
    + unfold check_keep. cbn [RA_break frame_ret_assert]. rewrite <- frame_locals_and_resources. cbn [app].
      unfold POSTCONDITION, abbreviate. cbn [RA_break].
      entailer!.
      change (WritevMemory.byte_array Tsh (ConfigNumber.token_bytes bytes) (id_pointer a) *
        (data_at Tsh tuchar (Vubyte Byte.zero) (offset_val (Zlength bytes) (id_pointer a)) * line_slack bytes a)
        |-- allocation_at a)%logic.
      rewrite <- (getline_payload_for_scan bytes a) by exact Extent.
      now apply line_window_can_be_released.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
