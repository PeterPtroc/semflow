From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigOwned ConfigGetline ConfigLex ConfigTokenizer.
From SemFlow Require ConfigWords ConfigNumber ConfigId.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition line_address a i := Vptr (id_block a) (Ptrofs.repr i).

Lemma line_address_start a : line_address a 0 = id_pointer a.
Proof. reflexivity. Qed.

Lemma line_address_offset a i j : offset_val j (line_address a i) = line_address a (i + j).
Proof. unfold line_address. cbn [offset_val]. now rewrite ptrofs_add_repr. Qed.

Definition line_span a offset size := memory_block Tsh size (line_address a offset).

Lemma line_span_join a i x y : 0 <= i -> 0 <= x -> 0 <= y -> i + x + y < Ptrofs.modulus ->
  (line_span a i x * line_span a (i + x) y)%logic = line_span a i (x + y).
Proof. intros. unfold line_span, line_address. symmetry. apply memory_block_split; lia. Qed.

Lemma bytes_forget xs p : bytes_at xs p |-- memory_block Tsh (Zlength xs) p.
Proof.
  unfold bytes_at, ConfigId.raw_prefix.
  pose proof (@data_at_memory_block ConfigWords.CompSpecs Tsh (tarray tuchar (Zlength xs))
    (map Vubyte (ConfigNumber.token_bytes xs)) p) as Forget.
  change (sizeof (tarray tuchar (Zlength xs))) with (1 * Z.max 0 (Zlength xs)) in Forget.
  now rewrite Z.mul_1_l, Z.max_r in Forget by apply Zlength_nonneg.
Qed.

Lemma text_forget xs p : text_at xs p |-- memory_block Tsh (Zlength xs + 1) p.
Proof.
  unfold text_at, ConfigId.text_at, cstring. rewrite ConfigId.token_length.
  apply andp_left2.
  pose proof (@data_at_memory_block ConfigWords.CompSpecs Tsh (tarray tschar (Zlength xs + 1))
    (map Vbyte (ConfigNumber.token_bytes xs ++ [Byte.zero])) p) as Forget.
  change (sizeof (tarray tschar (Zlength xs + 1))) with (1 * Z.max 0 (Zlength xs + 1)) in Forget.
  pose proof (Zlength_nonneg xs). rewrite Z.mul_1_l, Z.max_r in Forget by lia. exact Forget.
Qed.

(* Discard the processed bytes but keep the allocation and the exact offset
   of the next string within that allocation. *)
Definition word_span a i skip word (more : option (ascii * list ascii)) :=
  match more with
  | None => (bytes_at skip (line_address a i) * text_at word (line_address a (i + Zlength skip)))%logic
  | Some (_, rest) =>
      (bytes_at skip (line_address a i) * (text_at word (line_address a (i + Zlength skip)) *
       text_at rest (line_address a (i + Zlength skip + (Zlength word + 1)))))%logic
  end.

Definition span_advance (skip word : list ascii) (more : option (ascii * list ascii)) :=
  Zlength skip + Zlength word + (if more then 1 else 0).

Definition span_tail (more : option (ascii * list ascii)) :=
  match more with Some (_, rest) => rest | None => [] end.

Definition span_input skip word (more : option (ascii * list ascii)) :=
  skip ++ word ++ match more with None => [] | Some (sep, rest) => sep :: rest end.

Definition span_reply skip word (more : option (ascii * list ascii)) :=
  match more with None => LastWord skip word | Some (sep, rest) => MoreWords skip word sep rest end.

Lemma word_span_layout a i skip word more :
  token_storage (span_input skip word more) (line_address a i) (span_reply skip word more) =
  word_span a i skip word more.
Proof.
  destruct more as [[sep rest] |]; unfold span_reply, word_span, token_storage, pointer_at;
    try (rewrite !Zlength_app, Zlength_cons, Zlength_nil);
    rewrite !line_address_offset; try reflexivity.
  change (Z.succ 0) with 1.
  replace (i + (Zlength skip + (Zlength word + 1))) with (i + Zlength skip + (Zlength word + 1)) by lia.
  reflexivity.
Qed.

Lemma word_span_next a i skip word more :
  ~ In Byte.zero (ConfigNumber.token_bytes word) ->
  0 <= i -> i + span_advance skip word more + (Zlength (span_tail more) + 1) < Ptrofs.modulus ->
  word_span a i skip word more |--
  (line_span a i (span_advance skip word more) * text_at (span_tail more)
    (line_address a (i + span_advance skip word more)))%logic.
Proof.
  intros NoNul Start Fits. pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg word).
  unfold span_advance in *. destruct more as [[sep rest] |]; cbn [word_span span_tail] in *.
  - pose proof (Zlength_nonneg rest).
    rewrite <- sepcon_assoc.
    replace (i + (Zlength skip + Zlength word + 1)) with (i + Zlength skip + (Zlength word + 1)) by lia.
    eapply sepcon_derives; [|apply derives_refl].
    replace (Zlength skip + Zlength word + 1) with (Zlength skip + (Zlength word + 1)) by lia.
    rewrite <- line_span_join by lia. apply sepcon_derives; [apply bytes_forget | apply text_forget].
  - rewrite Z.add_0_r in *.
    rewrite sepcon_comm at 1.
    rewrite (add_andp _ _ (ConfigId.text_fit Tsh word (line_address a (i + Zlength skip)))) at 1.
    normalize.
    rewrite sepcon_comm at 1.
    unfold text_at in *.
    pose proof (last_word_storage_to_continuation Tsh skip word (line_address a i)) as Split.
    unfold pointer_at in Split. rewrite !line_address_offset, Zlength_app in Split.
    rewrite Split by assumption. rewrite <- sepcon_assoc.
    rewrite <- line_span_join by (rewrite ?Zlength_nil in *; lia).
    apply sepcon_derives; [apply sepcon_derives; apply bytes_forget | apply derives_refl].
Qed.

Lemma word_span_length skip word more :
  Zlength (span_input skip word more) = span_advance skip word more + Zlength (span_tail more).
Proof.
  unfold span_input, span_advance, span_tail. destruct more as [[sep tail] |];
    rewrite !Zlength_app, ?Zlength_nil, ?Zlength_cons; lia.
Qed.

Lemma word_span_saved_cursor a i skip word more :
  continuation (span_input skip word more) (line_address a i) (span_reply skip word more) =
  line_address a (i + span_advance skip word more).
Proof.
  unfold span_reply, span_advance, pointer_at. destruct more as [[sep rest] |];
    cbn [continuation]; unfold pointer_at; rewrite line_address_offset, !Zlength_app, ?Zlength_cons, ?Zlength_nil;
    f_equal; lia.
Qed.

Lemma word_span_pointer a i skip word more :
  returned_word (line_address a i) (span_reply skip word more) = line_address a (i + Zlength skip).
Proof. destruct more as [[sep rest] |]; apply line_address_offset. Qed.

Lemma word_span_forget a i skip word more :
  ~ In Byte.zero (ConfigNumber.token_bytes word) ->
  0 <= i -> i + Zlength (span_input skip word more) + 1 < Ptrofs.modulus ->
  word_span a i skip word more |-- line_span a i (Zlength (span_input skip word more) + 1).
Proof.
  intros NoNul Start Fits. rewrite word_span_length in *.
  pose proof (Zlength_nonneg (span_tail more)).
  assert (0 <= span_advance skip word more).
  { unfold span_advance. pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg word).
    destruct more; lia. }
  eapply derives_trans; [apply word_span_next; [exact NoNul | exact Start | lia] |].
  replace (span_advance skip word more + Zlength (span_tail more) + 1)
    with (span_advance skip word more + (Zlength (span_tail more) + 1)) by lia.
  rewrite <- line_span_join by lia. apply sepcon_derives; [apply derives_refl | apply text_forget].
Qed.

Lemma line_cursor_closed line a i rest :
  0 <= i -> 0 <= rest -> i + rest = Zlength line -> Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  (line_span a 0 i * (line_span a i (rest + 1) * line_slack line a))%logic = allocation_at a.
Proof.
  intros Start Rem Extent Fits. rewrite <- sepcon_assoc.
  change (line_span a i (rest + 1)) with (line_span a (0 + i) (rest + 1)).
  rewrite line_span_join by lia.
  replace (i + (rest + 1)) with (Zlength line + 1) by lia.
  unfold line_slack. rewrite line_bytes_size.
  rewrite <- line_address_start, line_address_offset, Z.add_0_l.
  change (memory_block Tsh (id_size a - (Zlength line + 1)) (line_address a (Zlength line + 1))) with
    (line_span a (0 + (Zlength line + 1)) (id_size a - (Zlength line + 1))).
  rewrite line_span_join by lia. unfold line_span, allocation_at.
  replace (Zlength line + 1 + (id_size a - (Zlength line + 1))) with (id_size a) by lia.
  now rewrite line_address_start.
Qed.
