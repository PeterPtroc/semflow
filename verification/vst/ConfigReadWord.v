From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart.
From SemFlow Require ConfigNumber ConfigTask ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition field_cell index := Ederef
  (Ebinop Oadd (Evar _fields field_array) (Etempvar index tulong) (tptr uchar_ptr)) uchar_ptr.

Definition capture_word := Ssequence
  (Scall (Some _t'10) (Evar _strdup (Tfunction [uchar_ptr] uchar_ptr cc_default)) [Etempvar _word uchar_ptr])
  (Sassign (field_cell _count) (Etempvar _t'10 uchar_ptr)).

Fixpoint find_capture_word (s : statement) : list statement :=
  match s with
  | Ssequence (Scall _ (Evar id _) _) (Sassign _ _) =>
      if Pos.eqb id _strdup then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_capture_word p ++ find_capture_word q
  | _ => []
  end.

Theorem capture_word_generated : find_capture_word (fn_body f_config_read) = [capture_word].
Proof. reflexivity. Qed.

Definition word_context := func_tycontext f_config_read ConfigWords.Vprog [ConfigTask.strdup_spec] nil.

Theorem config_read_captures_word {Espec : OracleKind} sh word text fields slots n ep errno ids :
  semax word_context
    (PROP (readable_share sh; 0 <= n < 6; Zlength slots = 6)
     LOCAL (lvar _fields field_array fields; temp _word word; temp _count (size_word n))
     SEP (data_at Tsh field_array slots fields; cstring sh text word;
          ConfigNumber.errno_at ep errno; heap_ids ids))
    (hd Sskip (find_capture_word (fn_body f_config_read)))
    (normal_ret_assert
      (EX r : option IdAllocation, EX e : int,
       PROP (ConfigTask.duplicate_result ids text r)
       LOCAL (lvar _fields field_array fields; temp _word word; temp _count (size_word n))
       SEP (data_at Tsh field_array (upd_Znth n slots (ConfigTask.duplicate_address r)) fields;
            cstring sh text word; ConfigNumber.errno_at ep e;
            heap_ids (ConfigTask.duplicate_allocations ids r); ConfigTask.duplicate_content text r))).
Proof.
  rewrite capture_word_generated. cbn [hd].
  unfold word_context, capture_word, field_cell, field_array, uchar_ptr.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (sh, word, text, ep, errno, ids).
  Intros ret. destruct ret as [r e]. cbn [fst snd] in *.
  assert (tc_val uchar_ptr (ConfigTask.duplicate_address r)) as Typed.
  { destruct r; unfold uchar_ptr, ConfigTask.duplicate_address, id_pointer; simpl; auto. }
  unfold uchar_ptr in Typed. unfold size_word. forward; try solve [entailer!].
  Exists r e. unfold size_word. entailer!.
Qed.

Definition check_word := Ssequence (Sset _t'19 (field_cell _count))
  (Sifthenelse (Ebinop Oeq (Etempvar _t'19 uchar_ptr)
    (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint)
    (Ssequence (Sset _error (Evar ___stringlit_22 (tarray tuchar 28))) Sbreak) Sskip).

Fixpoint find_word_guard (s : statement) : list statement :=
  match s with
  | Ssequence (Sset id _) (Sifthenelse _ p q) =>
      if Pos.eqb id _t'19 then [s] else find_word_guard p ++ find_word_guard q
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_word_guard p ++ find_word_guard q
  | _ => []
  end.

Theorem word_guard_generated : find_word_guard (fn_body f_config_read) = [check_word].
Proof. reflexivity. Qed.

Definition field_allocation_message := "cannot allocate input field"%string.
Definition alloc_message_at gv := cstring Ers (ConfigWords.bytes field_allocation_message) (gv ___stringlit_22).

Theorem field_allocation_message_generated : gvar_init v___stringlit_22 =
  map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
      (ConfigWords.bytes field_allocation_message ++ [Byte.zero]).
Proof. reflexivity. Qed.

Lemma word_in_slot n slots r : 0 <= n < Zlength slots ->
  @Znth val Vundef n (upd_Znth n slots (ConfigTask.duplicate_address r)) = ConfigTask.duplicate_address r.
Proof. intros. now rewrite upd_Znth_same. Qed.

Theorem config_read_checks_word_allocation {Espec : OracleKind} fields slots n r text gv :
  let slots' := upd_Znth n slots (ConfigTask.duplicate_address r) in
  let resources := [data_at Tsh field_array slots' fields;
                    ConfigTask.duplicate_content text r; alloc_message_at gv] in
  semax word_context
    (PROP (0 <= n < 6; Zlength slots = 6)
     LOCAL (lvar _fields field_array fields; temp _count (size_word n); temp _error nullval; gvars gv)
     (SEPx resources))
    (hd Sskip (find_word_guard (fn_body f_config_read)))
    {| RA_normal := PROP (r <> None) LOCAL (temp _error nullval) (SEPx resources);
       RA_break := PROP (r = None) LOCAL (temp _error (gv ___stringlit_22)) (SEPx resources);
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. rewrite word_guard_generated. cbn [hd].
  unfold word_context, check_word, field_cell, field_array, uchar_ptr, size_word.
  simplify_func_tycontext. abbreviate_semax. Intros.
  pose proof (word_in_slot n slots r ltac:(lia)) as Slot.
  forward; try solve [entailer!; rewrite Zlength_upd_Znth; lia].
  all: rewrite Slot.
  all: try solve [destruct r; unfold ConfigTask.duplicate_address, id_pointer; entailer!].
  destruct r as [a |].
  - cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content].
    forward_if.
    + entailer!. change (Int.signed Int.zero) with 0.
      change (denote_tc_test_eq (id_pointer a) (Vlong (Int64.repr 0))) with
        ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (id_pointer a))%logic).
      apply andp_right; [apply prop_right; reflexivity |].
      apply valid_pointer_weak'.
      eapply derives_trans with (Q := (cstring Tsh text (id_pointer a) * TT)%logic).
      * cancel.
      * apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity.
        apply readable_share_top.
    + discriminate.
    + forward. entailer!.
  - cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content].
    forward_if.
    + unfold alloc_message_at. forward. forward. entailer!.
    + exfalso; apply H1; reflexivity.
Qed.
