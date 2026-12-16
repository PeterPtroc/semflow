From Coq Require Import Bool Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigDispatch ConfigReadStart ConfigReadFields
  ConfigReadRecords ConfigReadPrefix ConfigReadWord ConfigReadAssembly ConfigReadOpen ConfigReadSave ConfigReadInvariant ConfigReadClose.
From SemFlow Require ConfigTask ConfigWords ConfigNumber DecimalPrefix.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition select_record_specs := [ConfigWords.record_size_spec; parse_record_spec].
Definition advance_specs := [ConfigTask.strdup_spec; malloc_free_spec] ++ select_record_specs.
Definition advance_context := func_tycontext f_config_read ConfigWords.Vprog advance_specs nil.

Fixpoint ids_distinct (ids : list ident) :=
  match ids with [] => true | i :: rest => andb (negb (existsb (Pos.eqb i) rest)) (ids_distinct rest) end.

Lemma ids_distinct_norepet ids : ids_distinct ids = true -> list_norepet ids.
Proof.
  induction ids as [|i rest IH]; cbn [ids_distinct]; intro Distinct; constructor.
  - apply andb_true_iff in Distinct as [Fresh _].
    apply negb_true_iff in Fresh. intro InRest.
    assert (existsb (Pos.eqb i) rest = true) by
      (apply existsb_exists; exists i; split; [exact InRest | apply Pos.eqb_refl]).
    congruence.
  - apply IH. now apply andb_true_iff in Distinct as [_ ?].
Qed.

Lemma advance_names : list_norepet (map fst ConfigWords.Vprog ++ map fst advance_specs).
Proof. apply ids_distinct_norepet. vm_compute. reflexivity. Qed.

Lemma records_in_advance_context : tycontext_sub records_context advance_context.
Proof.
  unfold records_context, advance_context, advance_specs. change [ConfigWords.record_size_spec; parse_record_spec] with select_record_specs.
  apply tycontext_sub_Gprog_app2; [|exact advance_names].
  repeat (constructor; [vm_compute; intuition congruence |]); constructor.
Qed.

Lemma word_in_advance_context : tycontext_sub word_context advance_context.
Proof.
  unfold word_context, advance_context, advance_specs.
  change [ConfigTask.strdup_spec; malloc_free_spec] with ([ConfigTask.strdup_spec] ++ [malloc_free_spec]).
  rewrite <- app_assoc. apply tycontext_sub_Gprog_app1; [constructor; [simpl; tauto | constructor] | exact advance_names].
Qed.

(* Using the start-of-record branch as the anchor checks the adjacency of
   opening and saving in the production token loop. The comparison and
   its two successors are kept separately for the next composition step. *)
Fixpoint find_advance_block (s : statement) : list (statement * statement * statement * statement * statement) :=
  match s with
  | Ssequence (Sifthenelse (Ebinop Oeq (Etempvar id _) _ _) (Ssequence (Sset dst _) _) Sskip as opening)
      (Ssequence copy (Ssequence guard (Ssequence inc finish))) =>
      if andb (Pos.eqb id _count) (Pos.eqb dst _start_line) then [(opening, copy, guard, inc, finish)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_advance_block p ++ find_advance_block q
  | _ => []
  end.

Theorem advance_block_generated : find_advance_block (fn_body f_config_read) =
  [(open_record, capture_word, check_word, increment_count,
      Sifthenelse count_expr (Ssequence commit_record ConfigReadClose.after_record_statement) Sskip)].
Proof. reflexivity. Qed.

Definition advance_block (x : statement * statement * statement * statement * statement) := let '(opening, copy, guard, inc, _) := x in
  Ssequence opening (save_word_statement (copy, guard, inc)).

Lemma frame_locals_and_resources P Q R Qf Rf :
  PROPx P (LOCALx (Q ++ Qf) (SEPx (R ++ Rf))) =
  (PROPx P (LOCALx Q (SEPx R)) * LOCALx Qf (SEPx Rf))%logic.
Proof.
  extensionality rho. simpl.
  unfold PROPx, LOCALx, local, lift1, SEPx.
  rewrite fold_right_sepcon_app. simpl. normalize. f_equal.
  rewrite map_app, fold_right_and_app. apply pred_ext; normalize.
Qed.

Definition keyword_resources gv := [fold_right_sepcon (ConfigWords.keywords gv);
  keyword_error_at gv false; keyword_error_at gv true].

Definition after_open_locals p word n gv width start :=
  [lvar _fields field_array p; temp _word word; temp _count (size_word n); gvars gv;
   temp _expected (size_word width); temp _start_line (size_word start); temp _error nullval].

Definition advance_resources sh word raw p saved slots ids gv ep err :=
  save_resources sh word (ConfigNumber.token_bytes raw) p slots saved ids gv ep err ++ keyword_resources gv.

Definition preparing p word n gv expected start phase current :=
  after_open_locals p word n gv expected start ++
  [temp _has_config (Val.of_bool (configured phase)); temp _line_no (size_word current)].

Inductive AdvanceFailure := UnknownKeyword | FieldAllocationFailed.
Definition advance_error (gv : globals) phase why := match why with
  | UnknownKeyword => gv (bad_keyword_symbol (configured phase))
  | FieldAllocationFailed => gv ___stringlit_22
  end.

Definition advance_failed_slots saved old tail why :=
  let value := match why with UnknownKeyword => old | FieldAllocationFailed => nullval end in
  field_slots (map storage saved) (value :: tail).

Lemma zero_store_slot saved old tail :
  upd_Znth (Zlength saved) (field_slots (map storage saved) (old :: tail)) nullval =
  advance_failed_slots saved old tail FieldAllocationFailed.
Proof.
  unfold field_slots, advance_failed_slots. rewrite upd_Znth_app2 by
    (rewrite !Zlength_map, Zlength_cons; pose proof (Zlength_nonneg tail); lia).
  rewrite !Zlength_map, Z.sub_diag, upd_Znth0. reflexivity.
Qed.

Definition selected_width phase (saved : list SavedField) expected word raw :=
  choose_new (Zlength saved) expected (grammar_width phase (ConfigTask.word word raw)).

Definition advance_normal sh p word raw saved width start ids tail gv ep :=
  (EX a : IdAllocation, EX e : int,
    PROP (0 < width; ConfigTask.duplicate_result ids (ConfigNumber.token_bytes raw) (Some a))
    LOCAL (temp _error nullval; temp _count (size_word (Zlength saved + 1)); temp _t'13 (size_word (Zlength saved + 1));
           temp _expected (size_word width); temp _start_line (size_word start))
    (SEPx (advance_resources sh word raw p (saved ++ [saved_field a raw])
      (field_slots (map storage (saved ++ [saved_field a raw])) tail) (ids ++ [a]) gv ep e)))%assert.

Definition advance_break sh p word raw phase saved width start old ids tail gv ep :=
  (EX why : AdvanceFailure, EX e : int,
    PROP (match why with UnknownKeyword => saved = [] /\ width = 0 | FieldAllocationFailed => 0 < width end)
    LOCAL (temp _error (advance_error gv phase why); temp _count (size_word (Zlength saved));
           temp _expected (size_word width); temp _start_line (size_word start))
    (SEPx (advance_resources sh word raw p saved (advance_failed_slots saved old tail why) ids gv ep e)))%assert.

Theorem config_read_opens_and_saves {Espec : OracleKind} sh p word raw phase saved old tail ids gv ep e expected first current :
  let n := Zlength saved in
  let width := selected_width phase saved expected word raw in
  let start := choose_new n first current in
  let slots := field_slots (map storage saved) (old :: tail) in
  readable_share sh -> pending_fields phase saved expected -> Zlength slots = 6 ->
  semax advance_context
    (PROP ()
     (LOCALx (preparing p word n gv expected first phase current)
      (SEPx (advance_resources sh word raw p saved slots ids gv ep e))))
    (advance_block (hd (Sskip, Sskip, Sskip, Sskip, Sskip) (find_advance_block (fn_body f_config_read))))
    {| RA_normal := advance_normal sh p word raw saved width start ids tail gv ep;
       RA_break := advance_break sh p word raw phase saved width start old ids tail gv ep;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. intros Readable Pending Extent. rewrite advance_block_generated. cbn [hd advance_block save_word_statement].
  set (n := Zlength saved). set (width := selected_width _ _ _ _ _).
  set (start := choose_new _ _ _). set (slots := field_slots _ _).
  pose proof (pending_fields_fit _ _ _ Pending) as Fits. fold n in Fits.
  assert (PendingBound : n <> 0 -> n < expected <= 6).
  { unfold n. destruct saved as [|x xs]; cbn [pending_fields] in *.
    - rewrite Zlength_nil; lia.
    - pose proof (grammar_width_fits phase (saved_word x)). lia. }
  eapply semax_seq with (Q := (PROP (readable_share sh; n < width <= 6)
     (LOCALx (after_open_locals p word n gv width start)
      (SEPx (advance_resources sh word raw p saved slots ids gv ep e))))%assert).
  - pose proof (@config_read_opens_record Espec sh word (ConfigNumber.token_bytes raw) gv
        (configured phase) n first current expected) as Open.
    cbn zeta in Open. rewrite open_record_generated in Open. cbn [hd] in Open.
    pose proof (record_size_matches_grammar phase (ConfigTask.word word raw)) as Arity.
    change (ConfigWords.arity (configured phase) (ConfigNumber.token_bytes raw) =
      grammar_width phase (ConfigTask.word word raw)) in Arity.
    rewrite Arity in Open.
    change (choose_new n expected (grammar_width phase (ConfigTask.word word raw))) with width in Open.
    fold start in Open. eapply semax_Delta_subsumption in Open; [|exact records_in_advance_context].
    set (Qf := [lvar _fields field_array p; temp _word word; temp _count (size_word n); gvars gv]).
    set (Rf := [data_at Tsh field_array slots p; saved_texts saved; heap_ids ids;
                alloc_message_at gv; ConfigNumber.errno_at ep e]).
    assert (Closed : closed_wrt_modvars open_record (LOCALx Qf (SEPx Rf)))
      by (unfold open_record, check_width, select_width, bad_keyword_choice, Qf; auto 50 with closed).
    pose proof (semax_frame _ _ _ _ _ Closed Open) as OpenFramed.
    eapply semax_pre_post; [| | | | | exact OpenFramed].
    + rewrite <- frame_locals_and_resources. unfold Qf, Rf, preparing, after_open_locals, advance_resources,
        save_resources, keyword_resources. cbn [app]. entailer!.
    + cbn [overridePost RA_normal frame_ret_assert]. rewrite <- frame_locals_and_resources.
      unfold Qf, Rf, after_open_locals, advance_resources, save_resources, keyword_resources. cbn [app]. entailer!.
    + cbn [overridePost RA_break frame_ret_assert]. rewrite <- frame_locals_and_resources.
      unfold Qf, Rf, advance_break. Intros. Exists UnknownKeyword e.
      unfold advance_error, advance_resources, save_resources, keyword_resources, advance_failed_slots. cbn [app].
      assert (saved = []) as Empty.
      { unfold n in *. destruct saved; auto. rewrite Zlength_cons in *. pose proof (Zlength_nonneg saved). lia. }
      assert (Start : start = current) by
        (unfold start, choose_new; destruct (Z.eq_dec n 0); [reflexivity | contradiction]).
      fold n. rewrite <- Start. replace (size_word 0) with (size_word width) by congruence.
      unfold slots. destruct (configured phase); cbn [bad_keyword_symbol]; entailer!.
    + cbn [overridePost RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro u. cbn [overridePost RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - Intros.
    pose proof (@config_read_saves_word_and_advances Espec sh word raw p saved old tail ids gv ep e) as Save.
    cbn zeta in Save. rewrite save_steps_generated in Save. cbn [hd save_word_statement] in Save.
    fold n slots in Save. eapply semax_Delta_subsumption in Save; [|exact word_in_advance_context].
    set (Qf := [temp _expected (size_word width); temp _start_line (size_word start)]).
    set (Rf := keyword_resources gv).
    assert (Closed : closed_wrt_modvars (Ssequence capture_word (Ssequence check_word increment_count))
                (LOCALx Qf (SEPx Rf)))
      by (unfold capture_word, check_word, increment_count, Qf; auto 50 with closed).
    pose proof (semax_frame _ _ _ _ _ Closed Save) as SaveFramed.
    assert (0 < width) as Positive by lia.
    eapply semax_pre_post; [| | | | | exact SaveFramed].
    + rewrite <- frame_locals_and_resources. unfold Qf, Rf, after_open_locals, advance_resources, save_resources, keyword_resources. cbn [app]. entailer!; lia.
    + cbn [RA_normal frame_ret_assert]. unfold advance_normal. rewrite !exp_sepcon1.
      Intros a errno. rewrite <- frame_locals_and_resources. Exists a errno.
      unfold Qf, Rf, advance_resources, save_resources, keyword_resources. cbn [app]. fold n. entailer!.
    + cbn [RA_break frame_ret_assert]. unfold advance_break. rewrite !exp_sepcon1.
      Intros errno. rewrite <- frame_locals_and_resources. Exists FieldAllocationFailed errno.
      unfold Qf, Rf, advance_error, advance_resources, save_resources, keyword_resources. cbn [app]. unfold n, slots. rewrite zero_store_slot. entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro u. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
