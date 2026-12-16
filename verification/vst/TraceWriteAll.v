From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_extspec.
From SemFlow Require Import TraceClight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_iovec := Tstruct _iovec noattr.
Record Payload := payload {
  payload_address : val;
  payload_share : share;
  payload_bytes : list byte
}.
Record Vector := vector { vector_payload : Payload; vector_offset : nat }.
(* Keep the original payload resource even after the mutable iovec has
   advanced. A vector denotes the suffix beginning at vector_offset. *)
Definition vector_bytes v := skipn (vector_offset v) (payload_bytes (vector_payload v)).
Definition vector_size v := Zlength (vector_bytes v).
Definition vector_address v := offset_val (Z.of_nat (vector_offset v)) (payload_address (vector_payload v)).
Definition vector_repr v : reptype t_iovec := (vector_address v, Vlong (Int64.repr (vector_size v))).
Definition vector_ok v :=
  isptr (payload_address (vector_payload v)) /\ readable_share (payload_share (vector_payload v)) /\
  (vector_offset v < List.length (payload_bytes (vector_payload v)))%nat /\
  Zlength (payload_bytes (vector_payload v)) <= Ptrofs.max_unsigned.
Definition advance_vector used v := vector (vector_payload v) (vector_offset v + used).
Definition flatten entries := List.concat (map vector_bytes entries).
Definition payload_at p :=
  data_at (payload_share p) (tarray tuchar (Zlength (payload_bytes p)))
    (map (fun b => Vint (Int.repr (Byte.unsigned b))) (payload_bytes p)) (payload_address p).
Definition payloads entries := fold_right_sepcon (map payload_at entries).

Fixpoint descriptors p entries : mpred :=
  match entries with
  | [] => emp
  | v :: tail => (data_at Tsh t_iovec (vector_repr v) p * descriptors (offset_val 16 p) tail)%logic
  end.
Definition cursor table (pre : list Vector) := offset_val (16 * Zlength pre) table.
Definition file_bytes (fd : int) (log : list byte) := has_ext (fd, log).
Definition errno_word p e := data_at Tsh tint (Vint e) p.
Definition count_val (rem : list Vector) := Vint (Int.repr (Zlength rem)).
Definition word64 n := Vlong (Int64.repr n).

Lemma skipn_add_nat {A} (xs : list A) (a b : nat) : skipn (a + b) xs = skipn b (skipn a xs).
Proof. revert xs. induction a; intros [|x xs]; cbn; auto. now destruct b. Qed.

Lemma advance_vector_bytes used v : vector_bytes (advance_vector used v) = skipn used (vector_bytes v).
Proof. apply skipn_add_nat. Qed.

Lemma vector_size_positive v : vector_ok v -> 0 < vector_size v <= Ptrofs.max_unsigned.
Proof.
  intros (_ & _ & BeforeEnd & Bound). unfold vector_size, vector_bytes. rewrite !Zlength_correct in *.
  rewrite length_skipn. lia.
Qed.

Lemma advance_vector_ok used v : vector_ok v -> (used < List.length (vector_bytes v))%nat ->
  vector_ok (advance_vector used v).
Proof.
  intros (Ptr & Read & BeforeEnd & Bound) Remains.
  unfold vector_bytes in Remains. rewrite length_skipn in Remains.
  unfold vector_ok, advance_vector; cbn. repeat split; auto; lia.
Qed.

Lemma vector_address_isptr h : vector_ok h -> isptr (vector_address h).
Proof. intros (Ptr & _). unfold vector_address. destruct (payload_address (vector_payload h)); simpl in *; tauto. Qed.

Lemma advance_vector_address used v :
  vector_address (advance_vector used v) = offset_val (Z.of_nat used) (vector_address v).
Proof.
  unfold vector_address, advance_vector. cbn. rewrite offset_offset_val, Nat2Z.inj_add.
  f_equal.
Qed.

Lemma cursor_nil p : isptr p -> cursor p [] = p.
Proof. intro P. unfold cursor. rewrite Zlength_nil. apply isptr_offset_val_zero; exact P. Qed.
Lemma cursor_snoc p pre h : cursor p (pre ++ [h]) = offset_val 16 (cursor p pre).
Proof. unfold cursor. rewrite Zlength_app, offset_offset_val. change (Zlength [h]) with 1. f_equal. lia. Qed.

Lemma descriptors_append p pre tail : isptr p ->
  descriptors p (pre ++ tail) = (descriptors p pre * descriptors (cursor p pre) tail)%logic.
Proof.
  revert p. induction pre as [|h pre IH]; intros p Ptr.
  - simpl app. rewrite cursor_nil by exact Ptr. cbn [descriptors]. now rewrite emp_sepcon.
  - cbn [descriptors app]. rewrite IH, sepcon_assoc.
    + assert (cursor (offset_val 16 p) pre = cursor p (h :: pre)) as ->.
      { unfold cursor. rewrite Zlength_cons, offset_offset_val. f_equal. lia. }
      reflexivity.
    + destruct p; simpl in *; tauto.
Qed.

Definition positions fd table pre rem := [temp _fd (Vint fd); temp _parts (cursor table pre); temp _count (count_val rem)].
Definition io_memory fd table ep original pre rem e out :=
  [descriptors table pre; descriptors (cursor table pre) rem; payloads original; errno_word ep e; file_bytes fd out].
Definition cursor_ok original pre rem :=
  map vector_payload (pre ++ rem) = original /\ Forall vector_ok rem.
Definition writev_spec := DECLARE _writev
  WITH fd : int, table : val, pre : list Vector, rem : list Vector, original : list Payload,
       ep : val, old : int, out : list byte
  PRE [ tint, tptr t_iovec, tint ]
    PROP (1 <= Zlength rem <= 1024; cursor_ok original pre rem)
    PARAMS (Vint fd; cursor table pre; count_val rem)
    SEP (descriptors table pre; descriptors (cursor table pre) rem; payloads original; errno_word ep old;
         file_bytes fd out)
  POST [ tlong ] EX n : Z, EX e : int,
    PROP (n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem)))
    RETURN (word64 n)
    SEP (descriptors table pre; descriptors (cursor table pre) rem; payloads original; errno_word ep e;
         file_bytes fd (out ++ firstn (Z.to_nat n) (flatten rem))).

Definition errno_location_spec := DECLARE ___errno_location
  WITH ep : val, e : int
  PRE [] PROP () PARAMS () SEP (errno_word ep e)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_word ep e).

Definition write_all_spec := DECLARE _write_all
  WITH fd : int, table : val, initial : list Vector, ep : val, old : int, out : list byte
  PRE [ tint, tptr t_iovec, tint ]
    PROP (isptr table; 0 <= Zlength initial <= 1024; Forall vector_ok initial)
    PARAMS (Vint fd; table; count_val initial)
    SEP (descriptors table initial; payloads (map vector_payload initial); errno_word ep old; file_bytes fd out)
  POST [ tint ] EX r : Z, EX e : int, EX final : list Vector, EX wrote : list byte,
    PROP (map vector_payload final = map vector_payload initial;
          r = 0 /\ wrote = out ++ flatten initial \/
          r = -1 /\ e <> Int.repr 4 /\ exists rest, out ++ flatten initial = wrote ++ rest)
    RETURN (Vint (Int.repr r))
    SEP (descriptors table final; payloads (map vector_payload initial); errno_word ep e; file_bytes fd wrote).

Definition Gprog : funspecs := ltac:(with_library prog [writev_spec; errno_location_spec; write_all_spec]).

(* Whole vectors that writev acknowledged stay in the consumed prefix of
   the array. Only the active suffix is passed to the next writev. *)
Definition write_loop fd table ep original expected :=
  EX pre : list Vector, EX rem : list Vector, EX e : int, EX out : list byte,
    PROPx [cursor_ok original pre rem; expected = out ++ flatten rem]
      (LOCALx (positions fd table pre rem) (SEPx (io_memory fd table ep original pre rem e out))).
Definition write_exit fd table ep original expected :=
  EX pre : list Vector, EX e : int,
    PROPx [map vector_payload pre = original]
      (LOCALx (positions fd table pre []) (SEPx (io_memory fd table ep original pre [] e expected))).
(* After a positive write, [used] bytes of the current view have already
   been written. The inner loop first consumes whole descriptors. *)
Definition advance_loop fd table ep original expected e out :=
  EX pre : list Vector, EX rem : list Vector, EX used : Z,
    PROPx [cursor_ok original pre rem; 0 <= used <= Int64.max_signed; used <= Zlength (flatten rem);
          expected = out ++ skipn (Z.to_nat used) (flatten rem)]
      (LOCALx (temp _used (word64 used) :: positions fd table pre rem)
        (SEPx (io_memory fd table ep original pre rem e out))).
Definition stop_advance rem used :=
  match rem with [] => True | h :: _ => used < vector_size h end.
Definition advance_exit fd table ep original expected e out :=
  EX pre : list Vector, EX rem : list Vector, EX used : Z,
    PROPx [cursor_ok original pre rem; 0 <= used <= Int64.max_signed; used <= Zlength (flatten rem);
          expected = out ++ skipn (Z.to_nat used) (flatten rem); stop_advance rem used]
      (LOCALx (temp _used (word64 used) :: positions fd table pre rem)
        (SEPx (io_memory fd table ep original pre rem e out))).

Lemma count_empty (rem : list Vector) : Zlength rem = 0 -> rem = [].
Proof. destruct rem; [reflexivity |]. rewrite Zlength_cons. pose proof (Zlength_nonneg rem). lia. Qed.

Lemma remaining_count original pre rem max : cursor_ok original pre rem -> Zlength original <= max ->
  0 <= Zlength rem <= max.
Proof.
  intros [Retained _] Bound. apply (f_equal (@Zlength _)) in Retained.
  rewrite Zlength_map, Zlength_app in Retained. pose proof (Zlength_nonneg pre).
  pose proof (Zlength_nonneg rem). lia.
Qed.

Lemma cursor_positive table pre : isptr table -> isptr (cursor table pre).
Proof. unfold cursor. destruct table; simpl; tauto. Qed.
Lemma count_nonempty (rem : list Vector) : rem <> [] -> 0 < Zlength rem.
Proof. destruct rem; [tauto |]. intros _. rewrite Zlength_cons. pose proof (Zlength_nonneg rem). lia. Qed.
Lemma positive_result n x : n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= x) ->
  Int64.signed (Int64.repr n) = n.
Proof. intro Reply. apply Int64.signed_repr. destruct Reply as [-> | []]; rep_lia. Qed.
Lemma output_after_no_transfer out (rest : list byte) n : n <= 0 ->
  out ++ firstn (Z.to_nat n) rest = out.
Proof. intro H. replace (Z.to_nat n) with O by lia. now rewrite app_nil_r. Qed.

Lemma flatten_cons h tail : flatten (h :: tail) = vector_bytes h ++ flatten tail.
Proof. reflexivity. Qed.
Lemma consumed_front h tail used : 0 <= vector_size h <= used ->
  skipn (Z.to_nat used) (flatten (h :: tail)) =
  skipn (Z.to_nat (used - vector_size h)) (flatten tail).
Proof.
  intro B. rewrite flatten_cons, skipn_app.
  unfold vector_size in *. rewrite Zlength_correct in *.
  rewrite skipn_all2, Z2Nat.inj_sub, Nat2Z.id; [reflexivity | lia | lia].
Qed.
Lemma consumed_part h tail used : 0 <= used < vector_size h ->
  skipn (Z.to_nat used) (flatten (h :: tail)) =
  flatten (advance_vector (Z.to_nat used) h :: tail).
Proof.
  intro B. rewrite !flatten_cons, skipn_app, advance_vector_bytes.
  replace (Z.to_nat used - List.length (vector_bytes h))%nat with O; [reflexivity |].
  unfold vector_size in B. rewrite Zlength_correct in B. lia.
Qed.
Lemma vector_size_after h used : 0 <= used < vector_size h ->
  vector_size (advance_vector (Z.to_nat used) h) = vector_size h - used.
Proof.
  intro B. unfold vector_size in *. rewrite Zlength_correct in B.
  rewrite advance_vector_bytes, !Zlength_correct, length_skipn, Nat2Z.inj_sub, Z2Nat.id by lia.
  reflexivity.
Qed.

Definition scan_result fd table ep original pre rem e out used word :=
  PROPx [] (LOCALx (temp _t'4 word :: temp _used (word64 used) :: positions fd table pre rem)
    (SEPx (io_memory fd table ep original pre rem e out))).
Definition ge64 lhs rhs := bool2val (Int64.cmpu Cge (Int64.repr lhs) (Int64.repr rhs)).
Lemma compared_sizes lhs rhs : 0 <= lhs <= Int64.max_unsigned -> 0 <= rhs <= Int64.max_unsigned ->
  (Int64.cmpu Cge (Int64.repr lhs) (Int64.repr rhs) = true -> rhs <= lhs) /\
  (Int64.cmpu Cge (Int64.repr lhs) (Int64.repr rhs) = false -> lhs < rhs).
Proof.
  intros A B. unfold Int64.cmpu, Int64.ltu. rewrite !Int64.unsigned_repr by lia.
  destruct (zlt lhs rhs); cbn; split; intros Check; try lia; discriminate Check.
Qed.

Lemma iovec_field p f n : field_compatible t_iovec [] p ->
  in_members f (co_members (get_co _iovec)) ->
  nested_field_offset t_iovec [StructField f] = n ->
  offset_val n (force_val (sem_add_ptr_int t_iovec Signed p (Vint (Int.repr 0)))) =
  field_address t_iovec [StructField f] p.
Proof.
  intros Compatible Field Offset.
  pose proof Compatible as [Pointer _]. rewrite sem_add_pi' by (try reflexivity; try assumption; rep_lia).
  rewrite field_compatible_field_address, Offset.
  - rewrite offset_offset_val. reflexivity.
  - rewrite field_compatible_cons. split; assumption.
Qed.

Ltac iovec_head table pre :=
  cbn [descriptors]; Intros; unfold vector_repr;
  let ptr := constr:(cursor table pre) in
  let Compatible := fresh "Iovec" in
  assert_PROP (field_compatible t_iovec [] ptr) as Compatible by entailer!;
  pose proof (iovec_field ptr _iov_len 8 Compatible ltac:(vm_compute; auto) eq_refl);
  pose proof (iovec_field ptr _iov_base 0 Compatible ltac:(vm_compute; auto) eq_refl).

Theorem body_write_all : semax_body Vprog Gprog f_write_all write_all_spec.
Proof.
  start_function.
  forward_loop (write_loop fd table ep (map vector_payload initial) (out ++ flatten initial))
    break: (write_exit fd table ep (map vector_payload initial) (out ++ flatten initial)).
  - unfold write_loop, positions, io_memory.
    Exists ([] : list Vector) initial old out.
    rewrite cursor_nil by assumption. unfold cursor_ok. cbn [descriptors app]. entailer!.
  - unfold write_loop, positions, io_memory.
    Intros pre rem e wrote.
    assert (Zlength (map vector_payload initial) <= 1024) as InitLen by (rewrite Zlength_map; lia).
    pose proof (remaining_count _ _ _ _ ltac:(eassumption) InitLen) as RemLen.
    forward_if.
    2: { assert (rem = []) as -> by (apply count_empty; assumption).
         forward. unfold write_exit, positions, io_memory, cursor_ok in *.
         Exists pre e. cbn [flatten map concat descriptors] in *. rewrite ?app_nil_r in *. entailer!; tauto. }
    assert (rem <> []) as More by (intros ->; simpl Zlength in *; contradiction).
    pose proof (count_nonempty rem More).
    assert (isptr (cursor table pre)) by (now apply cursor_positive).
    forward_call (fd, table, pre, rem, map vector_payload initial, ep, e, wrote).
    Intros reply. destruct reply as [n err]. Intros. cbn [fst snd] in *.
    unfold io_memory, word64.
    pose proof (positive_result n _ ltac:(eassumption)) as Signed.
    forward_if.
    + assert (n = -1) as -> by (rewrite ?Signed in *; change (Int64.signed (Int64.repr 0)) with 0 in *; lia).
      rewrite output_after_no_transfer by lia.
      forward_call (ep, err).
      unfold errno_word. forward. fold (errno_word ep err). forward_if.
      * forward. unfold write_loop, positions, io_memory. Exists pre rem err wrote. entailer!.
      * forward. Exists (-1) err (pre ++ rem) wrote.
        repeat (rewrite descriptors_append by assumption; Intros).
        unfold cursor_ok in *. entailer!. split; [tauto | right; repeat split; eauto].
    + assert (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem)) as Bounds
        by (rewrite ?Signed in *; change (Int64.signed (Int64.repr 0)) with 0 in *; lia).
      forward_if.
      * assert (n = 0) as ->.
        { match goal with Eq : Int64.repr n = Int64.zero |- _ =>
            apply (f_equal Int64.signed) in Eq; now rewrite Signed, Int64.signed_zero in Eq end. }
        rewrite output_after_no_transfer by lia.
        forward_call (ep, err). unfold errno_word. forward.
        fold (errno_word ep (Int.repr 5)). forward.
        Exists (-1) (Int.repr 5) (pre ++ rem) wrote.
        repeat (rewrite descriptors_append by assumption; Intros).
        unfold cursor_ok in *. entailer!. split; [tauto | right; repeat split; try discriminate; eauto].
      * forward.
        forward_loop (advance_loop fd table ep (map vector_payload initial) (out ++ flatten initial)
                     err (wrote ++ firstn (Z.to_nat n) (flatten rem)))
          break: (advance_exit fd table ep (map vector_payload initial) (out ++ flatten initial)
                     err (wrote ++ firstn (Z.to_nat n) (flatten rem))).
        -- unfold advance_loop, positions, io_memory, word64. Exists pre rem n.
           entailer!. now rewrite <- app_assoc, firstn_skipn.
        -- unfold advance_loop, positions, io_memory, word64.
           Intros dropped remaining used.
           pose proof (remaining_count _ _ _ _ ltac:(eassumption) InitLen) as ScanLen.
           assert (isptr (cursor table dropped)) as Ptr by (now apply cursor_positive).
           destruct remaining as [|h tail].
           ++ forward_if (scan_result fd table ep (map vector_payload initial) dropped [] err
                            (wrote ++ firstn (Z.to_nat n) (flatten rem)) used (Vint Int.zero)).
              ** discriminate.
              ** forward. unfold scan_result, positions, io_memory, word64. entailer!.
              ** unfold scan_result, positions, io_memory, word64. forward_if.
                 --- contradiction.
                 --- forward. unfold advance_exit, positions, io_memory, word64, stop_advance.
                     Exists dropped ([] : list Vector) used. entailer!.
           ++ assert (vector_ok h /\ Forall vector_ok tail) as [Valid Tail].
              { match goal with Cur : cursor_ok _ dropped (h :: tail) |- _ =>
                  destruct Cur as [_ Items]; inversion Items; auto end. }
              pose proof (vector_size_positive h Valid) as Size.
              forward_if (scan_result fd table ep (map vector_payload initial) dropped (h :: tail) err
                (wrote ++ firstn (Z.to_nat n) (flatten rem)) used (ge64 used (vector_size h))).
              ** iovec_head table dropped. forward. forward.
                 unfold scan_result, positions, io_memory, word64.
                 cbn [descriptors]. unfold vector_repr, ge64. entailer!.
              ** rewrite Zlength_cons in *. pose proof (Zlength_nonneg tail). exfalso; lia.
              ** unfold scan_result, positions, io_memory, word64. forward_if.
                 --- assert (vector_size h <= used) as Whole.
                     { eapply (proj1 (compared_sizes used (vector_size h) ltac:(rep_lia) ltac:(rep_lia))); assumption. }
                     iovec_head table dropped. forward. forward. forward. forward.
                     unfold advance_loop, positions, io_memory, word64.
                     Exists (dropped ++ [h]) tail (used - vector_size h).
                     rewrite (descriptors_append table dropped [h]) by assumption.
                     rewrite cursor_snoc. cbn [descriptors]. unfold vector_repr. Intros.
                     unfold cursor_ok in *. rewrite <- app_assoc. cbn [app].
                     rewrite flatten_cons, Zlength_app in *.
                     entailer!; try (repeat split; tauto); try lia.
                     rewrite <- consumed_front by lia. rewrite flatten_cons.
                     unfold count_val. rewrite Zlength_cons.
                     replace (Z.succ (Zlength tail) - 1) with (Zlength tail) by lia.
                     unfold vector_size in *. repeat split; try reflexivity; try assumption; try lia; tauto.
                 --- assert (used < vector_size h) as Partial.
                     { eapply (proj2 (compared_sizes used (vector_size h) ltac:(rep_lia) ltac:(rep_lia))); assumption. }
                     forward. unfold advance_exit, positions, io_memory, word64, stop_advance.
                     Exists dropped (h :: tail) used. entailer!.
        -- unfold advance_exit, positions, io_memory, word64. Intros dropped remaining used.
           pose proof (remaining_count _ _ _ _ ltac:(eassumption) InitLen) as ScanLen.
           assert (isptr (cursor table dropped)) as Ptr by (now apply cursor_positive).
           forward_if.
           ++ assert (remaining <> []) as MoreVectors by (intros ->; simpl Zlength in *; contradiction).
              destruct remaining as [|h tail]; [contradiction |].
              cbn [stop_advance] in *.
              assert (vector_ok h /\ Forall vector_ok tail) as [Valid Tail].
              { match goal with Cur : cursor_ok _ dropped (h :: tail) |- _ =>
                  destruct Cur as [_ Items]; inversion Items; auto end. }
              pose proof (vector_size_positive h Valid) as Size.
              pose proof (vector_address_isptr h Valid) as PayloadPtr.
              iovec_head table dropped. forward.
              forward. forward. forward.
              unfold write_loop, positions, io_memory.
              Exists dropped (advance_vector (Z.to_nat used) h :: tail) err (wrote ++ firstn (Z.to_nat n) (flatten rem)).
              unfold cursor_ok in *. rewrite !map_app in *. cbn [map vector_payload advance_vector] in *.
              rewrite <- consumed_part by lia. cbn [descriptors]. unfold vector_repr.
              rewrite vector_size_after, advance_vector_address by lia. rewrite Z2Nat.id by lia.
              entailer!.
              ** split; [tauto |]. constructor; [apply advance_vector_ok; [exact Valid |] | exact Tail].
                 unfold vector_size in *. rewrite Zlength_correct in *. lia.
              ** apply derives_refl.
           ++ assert (remaining = []) as -> by (apply count_empty; assumption).
              forward. unfold write_loop, positions, io_memory.
              Exists dropped ([] : list Vector) err (wrote ++ firstn (Z.to_nat n) (flatten rem)).
              cbn [flatten map concat descriptors] in *. destruct (Z.to_nat used); cbn [skipn] in *;
                rewrite ?app_nil_r in *; entailer!.
  - unfold write_exit, positions, io_memory. Intros pre e.
    forward. Exists 0 e pre (out ++ flatten initial).
    cbn [descriptors]. entailer!.
Qed.
