From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadWord ConfigReadAssembly.
From SemFlow Require ConfigNumber ConfigTask ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

(* Extract the three successive operations in the loop. The comparison
   after them is a separate statement that can enter the record parser. *)
Fixpoint find_save_steps (s : statement) : list (statement * statement * statement) :=
  match s with
  | Ssequence (Ssequence (Scall _ (Evar id _) _) (Sassign _ _) as copy)
      (Ssequence guard (Ssequence add _)) =>
      if Pos.eqb id _strdup then [(copy, guard, add)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_save_steps p ++ find_save_steps q
  | _ => []
  end.

Theorem save_steps_generated : find_save_steps (fn_body f_config_read) = [(capture_word, check_word, increment_count)].
Proof. reflexivity. Qed.

Definition save_word_statement (steps : statement * statement * statement) :=
  let '(copy, guard, add) := steps in Ssequence copy (Ssequence guard add).

Definition save_resources sh word bytes p slots saved ids gv ep e :=
  [data_at Tsh field_array slots p; cstring sh bytes word;
   saved_texts saved; heap_ids ids; alloc_message_at gv; ConfigNumber.errno_at ep e].

Theorem config_read_saves_word_and_advances {Espec : OracleKind} sh word raw p saved old tail ids gv ep err :
  let n := Zlength saved in
  let bytes := ConfigNumber.token_bytes raw in
  let slots := field_slots (map storage saved) (old :: tail) in
  let resources := save_resources sh word bytes p in
  semax word_context
    (PROP (readable_share sh; n < 6; Zlength slots = 6)
     LOCAL (lvar _fields field_array p; temp _word word; temp _count (size_word n); temp _error nullval; gvars gv)
     (SEPx (resources slots saved ids gv ep err)))
    (save_word_statement (hd (Sskip, Sskip, Sskip) (find_save_steps (fn_body f_config_read))))
    {| RA_normal := EX a : IdAllocation, EX e : int,
       PROP (ConfigTask.duplicate_result ids bytes (Some a))
       LOCAL (temp _error nullval; temp _count (size_word (n + 1)); temp _t'13 (size_word (n + 1)))
       (SEPx (resources (field_slots (map storage (saved ++ [saved_field a raw])) tail)
         (saved ++ [saved_field a raw]) (ids ++ [a]) gv ep e));
       RA_break := EX e : int, PROP ()
       LOCAL (temp _error (gv ___stringlit_22); temp _count (size_word n))
       (SEPx (resources (upd_Znth n slots nullval) saved ids gv ep e));
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. rewrite save_steps_generated. cbn [hd save_word_statement].
  unfold capture_word, check_word, increment_count, word_context, field_cell, field_array, uchar_ptr, save_resources.
  simplify_func_tycontext. abbreviate_semax. Intros.
  pose proof (Zlength_nonneg saved) as Nonnegative.
  apply seq_assoc1. forward_call (sh, word, ConfigNumber.token_bytes raw, ep, err, ids).
  Intros ret. destruct ret as [r e]. cbn [fst snd] in *.
  assert (tc_val (tptr tuchar) (ConfigTask.duplicate_address r)) as Typed.
  { destruct r; unfold ConfigTask.duplicate_address, id_pointer; simpl; auto. }
  unfold size_word. forward; try solve [entailer!].
  apply seq_assoc1. forward; try solve [entailer!; rewrite Zlength_upd_Znth; lia].
  all: rewrite (word_in_slot _ _ r) by lia.
  all: try solve [destruct r; unfold ConfigTask.duplicate_address, id_pointer; entailer!].
  destruct r as [a |].
  - cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content ConfigTask.duplicate_allocations].
    forward_if.
    + entailer!. change (Int.signed Int.zero) with 0.
      change (denote_tc_test_eq (id_pointer a) (Vlong (Int64.repr 0))) with
        ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (id_pointer a))%logic).
      apply andp_right; [apply prop_right; reflexivity |].
      apply valid_pointer_weak'.
      eapply derives_trans with (Q := (cstring Tsh (ConfigNumber.token_bytes raw) (id_pointer a) * TT)%logic).
      * cancel.
      * apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity. apply readable_share_top.
    + discriminate.
    + forward. forward.
      rewrite add64_repr. change (Int.signed Int.one) with 1.
      Exists a e. unfold size_word.
      rewrite <- (store_adds_next_field saved old tail (saved_field a raw)).
      unfold saved_texts. rewrite map_app, fold_right_sepcon_app. cbn [map fold_right_sepcon].
      unfold saved_word, ConfigTask.word_at, ConfigTask.word_bytes.
      cbn [ConfigTask.chars ConfigTask.address storage text]. entailer!.
  - cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content ConfigTask.duplicate_allocations].
    forward_if.
    + unfold alloc_message_at. forward. forward. Exists e. unfold alloc_message_at. entailer!.
    + congruence.
Qed.
