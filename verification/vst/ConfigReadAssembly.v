From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadRecords.
From SemFlow Require ConfigNumber ConfigTask ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Record SavedField := saved_field { storage : IdAllocation; text : list ascii }.
Definition saved_word x := ConfigTask.word (id_pointer (storage x)) (text x).
Definition saved_extent x := id_size (storage x) = Zlength (ConfigNumber.token_bytes (text x)) + 1.
Definition saved_texts xs := fold_right_sepcon (map (fun x => ConfigTask.word_at Tsh (saved_word x)) xs).

Lemma word_addresses_are_allocations xs :
  map ConfigTask.address (map saved_word xs) = map id_pointer (map storage xs).
Proof. now rewrite !map_map. Qed.

Theorem store_adds_next_field xs old tail fresh :
  upd_Znth (Zlength xs) (field_slots (map storage xs) (old :: tail)) (id_pointer (storage fresh)) =
  field_slots (map storage (xs ++ [fresh])) tail.
Proof.
  unfold field_slots. rewrite !map_app. cbn [map].
  rewrite upd_Znth_app2 by (rewrite !Zlength_map, Zlength_cons; pose proof (Zlength_nonneg tail); lia).
  rewrite !Zlength_map, Z.sub_diag, upd_Znth0, <- app_assoc. reflexivity.
Qed.

Theorem saved_texts_can_be_released xs :
  Forall saved_extent xs -> saved_texts xs |-- owned (map storage xs).
Proof.
  intro Extent. induction Extent as [|x xs X Xs IH]; cbn [saved_texts owned map fold_right_sepcon].
  - apply derives_refl.
  - apply sepcon_derives; [|exact IH].
    unfold ConfigTask.word_at, ConfigTask.word_bytes, saved_word, allocation_at in *. cbn [ConfigTask.chars ConfigTask.address].
    unfold saved_extent in X. rewrite X.
    unfold cstring. apply andp_left2.
    eapply derives_trans; [apply data_at_memory_block |].
    change (sizeof (tarray tschar (Zlength (ConfigNumber.token_bytes (text x)) + 1))) with
      (1 * Z.max 0 (Zlength (ConfigNumber.token_bytes (text x)) + 1)).
    rewrite Z.mul_1_l, Z.max_r by (pose proof (Zlength_nonneg (ConfigNumber.token_bytes (text x))); lia).
    apply derives_refl.
Qed.

Definition count_expr := Ebinop Oeq (Etempvar _t'13 tulong) (Etempvar _expected tulong) tint.
Definition increment_count := Ssequence
  (Sset _t'13 (Ecast (Ebinop Oadd (Etempvar _count tulong) (Econst_int Int.one tint) tulong) tulong))
  (Sset _count (Etempvar _t'13 tulong)).

Fixpoint find_count_commits (s : statement) : list (statement * expr) :=
  match s with
  | Ssequence (Ssequence (Sset id _) (Sset _ _) as inc) (Sifthenelse e _ _) =>
      if Pos.eqb id _t'13 then [(inc, e)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_count_commits p ++ find_count_commits q
  | _ => []
  end.

Theorem count_commit_generated : find_count_commits (fn_body f_config_read) = [(increment_count, count_expr)].
Proof. reflexivity. Qed.

Theorem config_read_increments_count {Espec : OracleKind} n :
  semax prologue_context
    (PROP (0 <= n < 6) LOCAL (temp _count (size_word n)) SEP ())
    (fst (hd (Sskip, Econst_int Int.zero tint) (find_count_commits (fn_body f_config_read))))
    (normal_ret_assert (PROP () LOCAL (temp _count (size_word (n + 1)); temp _t'13 (size_word (n + 1))) SEP ())).
Proof.
  rewrite count_commit_generated. cbn [hd fst].
  unfold prologue_context, increment_count, size_word. simplify_func_tycontext. abbreviate_semax. Intros.
  forward. forward.
  rewrite add64_repr. change (Int.signed Int.one) with 1. entailer!.
Qed.

Theorem count_commit_test n expected : 0 <= n < expected /\ expected <= 6 ->
  force_val (sem_binary_operation' Oeq tulong tulong (size_word (n + 1)) (size_word expected)) =
  Val.of_bool (Z.eqb (n + 1) expected).
Proof.
  intro Bounds. change (bool2val (Int64.eq (Int64.repr (n + 1)) (Int64.repr expected)) =
    Val.of_bool (Z.eqb (n + 1) expected)).
  unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zeq (n + 1) expected) as [-> | Different]; [now rewrite Z.eqb_refl |].
  apply Z.eqb_neq in Different. now rewrite Different.
Qed.
