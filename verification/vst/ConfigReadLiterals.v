From Coq Require Import Strings.String.
From VST.floyd Require Import proofauto globals_lemmas.
From SemFlow Require Import ConfigClight ConfigReadEndStep ConfigReadReport ConfigReadReportIO ConfigReadErrorStep
  ConfigReadNulStep ConfigReadOpen ConfigReadWord MainReadClose.
From SemFlow Require ConfigWords MainClight.

#[local] Existing Instance ConfigWords.CompSpecs.

(* VST's initializer lemma uses a signed-char view. globvar2pred depends on
   the initializer and flags, which are identical for the two char views. *)
Local Definition signed_literal_view (v : globvar type) : globvar type :=
  {| gvar_info := tarray tschar (Zlength (gvar_init v));
     gvar_init := gvar_init v;
     gvar_readonly := gvar_readonly v;
     gvar_volatile := gvar_volatile v |}.

Local Lemma readonly_global_string gv id v bytes :
  let init := gvar_init v in
  let prefix := sublist 0 (Zlength init - 1) init in
  headptr (gv id) -> gvar_readonly v = true -> gvar_volatile v = false ->
  0 < Zlength init < Ptrofs.modulus -> Znth (Zlength init - 1) init = Init_int8 Int.zero ->
  forallb ok_initbyte prefix = true -> bytes = map init_data2byte prefix ->
  globvar2pred gv (id, v) |-- cstring Ers bytes (gv id).
Proof.
  cbn zeta. intros Ptr Readonly Ordinary Extent Terminal ASCII Bytes.
  pose proof (globvar2pred_cstring gv id (signed_literal_view v) Ptr Extent Terminal Ordinary ASCII eq_refl) as String.
  cbn [signed_literal_view gvar_init gvar_readonly] in String. rewrite Readonly, <- Bytes in String.
  exact String.
Qed.

Theorem reader_line_report_strings_from_globals gv :
  headptr (gv linked_report_fmt) -> headptr (gv (config_global ___stringlit_19)) ->
  (globvar2pred gv (linked_report_fmt, v___stringlit_23) *
   globvar2pred gv (config_global ___stringlit_19, v___stringlit_19))%logic |--
  report_strings (gv linked_report_fmt) Ers (gv (config_global ___stringlit_19)) nul_message.
Proof.
  intros Format Message. unfold report_strings. apply sepcon_derives;
    apply readonly_global_string; try assumption; vm_compute; auto.
Qed.

Theorem reader_close_report_string_from_globals gv :
  headptr (gv read_close_label) ->
  globvar2pred gv (read_close_label, MainClight.v___stringlit_3) |--
  cstring Ers (ConfigWords.bytes "close input"%string) (gv read_close_label).
Proof. intro Ptr. apply readonly_global_string; try assumption; vm_compute; auto. Qed.

Theorem reader_keyword_strings_from_globals gv :
  headptr (gv ___stringlit_11) -> headptr (gv ___stringlit_12) -> headptr (gv ___stringlit_13) ->
  fold_right_sepcon (map (globvar2pred gv)
    [(___stringlit_11, v___stringlit_11); (___stringlit_12, v___stringlit_12); (___stringlit_13, v___stringlit_13)]) |--
  fold_right_sepcon (ConfigWords.keywords gv).
Proof.
  intros ConfigPtr DelayPtr TaskPtr. unfold ConfigWords.keywords. cbn [map fold_right_sepcon].
  repeat apply sepcon_derives; try apply derives_refl;
    apply readonly_global_string; try assumption; vm_compute; auto.
Qed.

Theorem reader_keyword_error_from_global gv configured :
  let label := bad_keyword_symbol configured in
  let source := if configured then v___stringlit_21 else v___stringlit_20 in
  headptr (gv label) -> globvar2pred gv (label, source) |-- keyword_error_at gv configured.
Proof.
  destruct configured; cbn zeta; intro Ptr; unfold keyword_error_at;
    apply readonly_global_string; try assumption; vm_compute; auto.
Qed.

Theorem reader_copy_error_from_global gv :
  headptr (gv (config_global ___stringlit_22)) ->
  globvar2pred gv (config_global ___stringlit_22, v___stringlit_22) |--
  cstring Ers (ConfigWords.bytes field_allocation_message) (gv (config_global ___stringlit_22)).
Proof. intro Ptr. apply readonly_global_string; try assumption; vm_compute; auto. Qed.
