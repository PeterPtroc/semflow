From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigGetline.
From SemFlow Require ConfigTask ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition optional_allocation a := match a with Some block => allocation_at block | None => emp end.
Definition allocation_member (a : option IdAllocation) := match a with Some block => [block] | None => [] end.
Definition allocation_size_positive a := match a with Some block => 0 < id_size block | None => True end.

(* The left and right segments frame the other allocations in the ledger. *)
Definition malloc_free_spec := DECLARE _free
  WITH a : option IdAllocation, left : list IdAllocation, right : list IdAllocation
  PRE [ tptr tvoid ] PROP (allocation_size_positive a) PARAMS (ConfigTask.duplicate_address a)
    SEP (optional_allocation a; heap_ids (left ++ allocation_member a ++ right))
  POST [ tvoid ] PROP () RETURN () SEP (heap_ids (left ++ right)).

Definition fields_context := func_tycontext f_config_read ConfigWords.Vprog [malloc_free_spec] nil.

Definition field_cleanup index dst :=
  Swhile (Ebinop Cop.One (Etempvar _count tulong) (Econst_int Int.zero tint) tint)
    (Ssequence
      (Ssequence
        (Sset index (Ecast (Ebinop Osub (Etempvar _count tulong) (Econst_int Int.one tint) tulong) tulong))
        (Sset _count (Etempvar index tulong)))
      (Ssequence
        (Sset dst (Ederef (Ebinop Oadd (Evar _fields field_array) (Etempvar index tulong) (tptr uchar_ptr)) uchar_ptr))
        (Scall None (Evar _free (Tfunction [tptr tvoid] tvoid cc_default)) [Etempvar dst uchar_ptr]))).

Fixpoint find_field_cleanups (s : statement) : list statement :=
  match s with
  | Sloop (Ssequence (Sifthenelse (Ebinop Cop.One (Etempvar id _) _ _) Sskip Sbreak) _) Sskip =>
      if Pos.eqb id _count then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_field_cleanups p ++ find_field_cleanups q
  | _ => []
  end.

Theorem field_cleanups_generated : find_field_cleanups (fn_body f_config_read) =
  [field_cleanup _t'12 _t'18; field_cleanup _t'14 _t'16].
Proof. reflexivity. Qed.

Definition field_slots all tail := List.map id_pointer all ++ tail.
Definition release_head p all tail left right n :=
  let pending := sublist 0 n all in
  (PROP (0 <= n <= Zlength all)
   LOCAL (lvar _fields field_array p; temp _count (size_word n))
   SEP (data_at Tsh field_array (field_slots all tail) p;
        heap_ids ((left ++ pending) ++ right); owned pending))%assert.

Definition release_exit p all tail left right :=
  (PROP () LOCAL (lvar _fields field_array p; temp _count (size_word 0))
   SEP (data_at Tsh field_array (field_slots all tail) p; heap_ids (left ++ right)))%assert.

#[local] Instance allocation_default : Inhabitant IdAllocation := id_allocation 1%positive 1.

Lemma pending_last (all : list IdAllocation) i : 0 < i <= Zlength all ->
  sublist 0 i all = sublist 0 (i - 1) all ++ [Znth (i - 1) all].
Proof.
  intro Range. rewrite (sublist_split 0 (i - 1) i) at 1 by lia.
  assert (Last : sublist (i - 1) i all = [Znth (i - 1) all]).
  { transitivity (sublist (i - 1) (i - 1 + 1) all); [f_equal; lia | apply sublist_one; lia]. }
  now rewrite Last.
Qed.

Lemma owned_append left right :
  owned (left ++ right) = (owned left * owned right)%logic.
Proof. unfold owned. now rewrite map_app, fold_right_sepcon_app. Qed.

Lemma semax_release_fields {Espec : OracleKind} index dst p all tail left right :
  (index = _t'12 /\ dst = _t'18 \/ index = _t'14 /\ dst = _t'16) ->
  Zlength (field_slots all tail) = 6 ->
  Forall (fun a => 0 < id_size a) all ->
  semax fields_context
    (release_head p all tail left right (Zlength all))
    (field_cleanup index dst) (normal_ret_assert (release_exit p all tail left right)).
Proof.
  intros Temps Extent Sizes.
  assert (0 <= Zlength all <= 6) as Bound.
  { unfold field_slots in Extent. rewrite Zlength_app, Zlength_map in Extent.
    pose proof (Zlength_nonneg all). pose proof (Zlength_nonneg tail). lia. }
  unfold fields_context, field_cleanup, uchar_ptr, field_array.
  simplify_func_tycontext. abbreviate_semax.
  forward_while (EX n : Z, release_head p all tail left right n).
  - unfold release_head; cbn zeta. Exists (Zlength all). entailer!.
  - unfold release_head; cbn zeta. entailer!.
  - unfold release_head; cbn zeta. Intros.
    assert (n <> 0) as Nonzero by (intro Zero; subst n; apply HRE; reflexivity).
    assert (0 < n <= Zlength all) as Range by lia.
    assert (0 <= n - 1 < Zlength all) as Index by lia.
    assert (0 < id_size (Znth (n - 1) all)) as Size by (apply Forall_Znth; assumption).
    assert (@Znth val Vundef (n - 1) (field_slots all tail) = id_pointer (Znth (n - 1) all)) as Slot.
    { unfold field_slots. rewrite Znth_app1 by (rewrite Zlength_map; lia). now rewrite Znth_map. }
    destruct Temps as [[-> ->] | [-> ->]].
    all: unfold uchar_ptr, field_array in *.
    all: forward; forward.
    all: unfold size_word; rewrite sub64_repr; change (Int.signed Int.one) with 1.
    all: forward; try solve [entailer!; lia].
    all: rewrite Slot.
    all: try solve [unfold id_pointer; entailer!].
    all: rewrite (pending_last all n Range), owned_append.
    all: rewrite (app_assoc left (sublist 0 (n - 1) all) [Znth (n - 1) all]), <- app_assoc; cbn [app].
    all: change (owned [Znth (n - 1) all]) with (allocation_at (Znth (n - 1) all) * emp)%logic.
    all: repeat progress flatten_sepcon_in_SEP.
    all: forward_call (Some (Znth (n - 1) all), left ++ sublist 0 (n - 1) all, right).
    all: unfold release_head, size_word, field_array, uchar_ptr; Exists (n - 1); entailer!; lia.
  - unfold release_head; cbn zeta. Intros.
    change (Int64.repr n = Int64.repr 0) in HRE.
    apply (f_equal Int64.unsigned) in HRE.
    rewrite !Int64.unsigned_repr in HRE by rep_lia. subst n.
    rewrite sublist_nil, app_nil_r by lia. cbn [owned map fold_right_sepcon].
    forward. unfold release_exit, field_array, uchar_ptr. entailer!.
Qed.

Theorem config_read_releases_fields {Espec : OracleKind} k p all tail left right :
  (k < 2)%nat -> Zlength (field_slots all tail) = 6 ->
  Forall (fun a => 0 < id_size a) all ->
  semax fields_context
    (release_head p all tail left right (Zlength all))
    (nth k (find_field_cleanups (fn_body f_config_read)) Sskip)
    (normal_ret_assert (release_exit p all tail left right)).
Proof.
  intros K Extent Sizes. rewrite field_cleanups_generated.
  destruct k as [|[|k]]; cbn [nth]; try lia;
    apply semax_release_fields; auto.
Qed.

Definition line_cleanup := Ssequence (Sset _t'15 (Evar _line uchar_ptr))
  (Scall None (Evar _free (Tfunction [tptr tvoid] tvoid cc_default)) [Etempvar _t'15 uchar_ptr]).

Fixpoint find_line_cleanup (s : statement) : list statement :=
  match s with
  | Ssequence (Sset _ (Evar id _)) (Scall None (Evar callee _) _) =>
      if andb (Pos.eqb id _line) (Pos.eqb callee _free) then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_line_cleanup p ++ find_line_cleanup q
  | _ => []
  end.

Theorem line_cleanup_generated : find_line_cleanup (fn_body f_config_read) = [line_cleanup].
Proof. reflexivity. Qed.

Theorem config_read_releases_line {Espec : OracleKind} line buffer other :
  semax fields_context
    (PROP (buffer_extent buffer) LOCAL (lvar _line uchar_ptr line)
     SEP (data_at Tsh uchar_ptr (buffer_pointer buffer) line; buffer_at buffer;
          heap_ids (buffer_members buffer ++ other)))
    (hd Sskip (find_line_cleanup (fn_body f_config_read)))
    (normal_ret_assert (PROP () LOCAL (lvar _line uchar_ptr line)
     SEP (data_at Tsh uchar_ptr (buffer_pointer buffer) line; heap_ids other))).
Proof.
  rewrite line_cleanup_generated. cbn [hd].
  unfold fields_context, line_cleanup, uchar_ptr.
  simplify_func_tycontext. abbreviate_semax.
  destruct buffer as [n | a]; cbn [buffer_extent buffer_pointer buffer_at buffer_members]; Intros; forward.
  - forward_call ((None : option IdAllocation), ([] : list IdAllocation), other);
      cbn [allocation_member app buffer_pointer]; try solve [cancel | entailer!].
  - forward_call (Some a, ([] : list IdAllocation), other);
      cbn [allocation_member allocation_size_positive app buffer_pointer]; try solve [cancel | entailer! | lia].
Qed.
