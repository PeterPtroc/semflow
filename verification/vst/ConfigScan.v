From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigClight ConfigLex.
From SemFlow Require ConfigWords ConfigNumber ConfigTaskRefinement ProcessCore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Close Scope string_scope.

Fixpoint first_zero (bs : list byte) : option nat :=
  match bs with
  | [] => None
  | b :: rest => if Byte.eq_dec b Byte.zero then Some O else option_map S (first_zero rest)
  end.

Lemma first_zero_absent bs : first_zero bs = None <-> ~ In Byte.zero bs.
Proof.
  induction bs as [|b rest IH]; [cbn; tauto |].
  simpl. destruct (Byte.eq_dec b Byte.zero) as [-> | Different]; [split; [discriminate | tauto] |].
  destruct (first_zero rest); simpl in *.
  - split; [discriminate |]. intro FalseClaim. exfalso. apply FalseClaim. right.
    destruct (In_dec Byte.eq_dec Byte.zero rest); [assumption | intuition discriminate].
  - intuition.
Qed.

Lemma first_zero_finds_leftmost bs i : first_zero bs = Some i ->
  nth_error bs i = Some Byte.zero /\ Forall (fun b => b <> Byte.zero) (firstn i bs).
Proof.
  revert i. induction bs as [|b rest IH]; intros i Result; [discriminate |].
  simpl in Result. destruct (Byte.eq_dec b Byte.zero) as [-> | Different].
  - inversion Result; subst. split; [reflexivity | constructor].
  - destruct (first_zero rest) as [n |]; [|discriminate].
    inversion Result; subst. destruct (IH n eq_refl) as (Found & Prefix).
    split; [exact Found |]. simpl. now constructor.
Qed.

Lemma zero_in_line_bytes line : In Byte.zero (ConfigNumber.token_bytes line) <-> In nul line.
Proof.
  split.
  - intro Found. apply in_map_iff in Found as (a & Encoding & Member).
    assert (ConfigNumber.token_bytes [a] = ConfigNumber.token_bytes [nul]) as Match.
    { unfold ConfigNumber.token_bytes. simpl. rewrite Encoding. reflexivity. }
    apply ConfigTaskRefinement.token_bytes_injective in Match. injection Match as ->. exact Member.
  - intro Found. change (In (Byte.repr (Z.of_nat (nat_of_ascii nul)))
      (map (fun c => Byte.repr (Z.of_nat (nat_of_ascii c))) line)).
    apply in_map_iff. now exists nul.
Qed.

Definition scan_result p bs := match first_zero bs with
  | None => nullval
  | Some i => offset_val (Z.of_nat i) p
  end.

Definition memchr_request p n k m := ProcessCore.syscall "memchr"%string
  (mksignature [AST.Xptr; AST.Xint; AST.Xlong] AST.Xptr cc_default)
  [tptr tvoid; tint; tulong] (tptr tvoid) cc_default [p; Vint Int.zero; Vlong n] k m.

(* The application only uses memchr with a zero search byte. It scans the
   exact payload size from getline, excluding the appended terminator. *)
Inductive memchr_call : Clight.state -> Clight.state -> Prop :=
| ScanLine m b ofs n bs k :
    Int64.unsigned n = Zlength bs ->
    Mem.loadbytes m b (Ptrofs.unsigned ofs) (Zlength bs) = Some (map Byte bs) ->
    memchr_call (memchr_request (Vptr b ofs) n k m)
      (Clight.Returnstate (scan_result (Vptr b ofs) bs) k m).

Definition memchr_zero_spec := DECLARE _memchr
  WITH sh : share, p : val, bs : list byte
  PRE [ tptr tvoid, tint, tulong ]
    PROP (readable_share sh; Zlength bs <= Int64.max_unsigned)
    PARAMS (p; Vint Int.zero; Vlong (Int64.repr (Zlength bs)))
    SEP (WritevMemory.byte_array sh bs p)
  POST [ tptr tvoid ] PROP () RETURN (scan_result p bs) SEP (WritevMemory.byte_array sh bs p).

Theorem memchr_dry_from_owned jm sh bs b ofs k (R : mpred) :
  readable_share sh -> Zlength bs <= Int64.max_unsigned ->
  (WritevMemory.byte_array sh bs (Vptr b ofs) * R)%logic (m_phi jm) ->
  memchr_call (memchr_request (Vptr b ofs) (Int64.repr (Zlength bs)) k (m_dry jm))
    (Clight.Returnstate (scan_result (Vptr b ofs) bs) k (m_dry jm)).
Proof.
  intros Read Width Owned. constructor.
  - apply Int64.unsigned_repr. split; [apply Zlength_nonneg | exact Width].
  - apply (WritevMemory.byte_array_load jm sh); [exact Read |].
    eapply WritevMemory.from_frame; [apply VST.msl.seplog.derives_refl | exact Owned].
Qed.

Lemma encoded_bytes_injective bs cs : map Byte bs = map Byte cs -> bs = cs.
Proof.
  revert cs. induction bs as [|b rest IH]; destruct cs as [|c tail]; simpl; try discriminate; auto.
  injection 1 as Head Tail. subst c. f_equal. now apply IH.
Qed.

Lemma memchr_call_deterministic s x y : memchr_call s x -> memchr_call s y -> x = y.
Proof.
  intros X Y. destruct X as [m b ofs n bs k Width Load].
  inversion Y as [m' b' ofs' n' bs' k' Width' Load']; subst.
  assert (Len : Zlength bs = Zlength bs') by congruence.
  assert (Same : map Byte bs = map Byte bs') by congruence.
  apply encoded_bytes_injective in Same. now subst bs'.
Qed.

Theorem memchr_call_exact jm sh bs b ofs k (R : mpred) state' :
  readable_share sh -> Zlength bs <= Int64.max_unsigned ->
  (WritevMemory.byte_array sh bs (Vptr b ofs) * R)%logic (m_phi jm) ->
  memchr_call (memchr_request (Vptr b ofs) (Int64.repr (Zlength bs)) k (m_dry jm)) state' ->
  state' = Clight.Returnstate (scan_result (Vptr b ofs) bs) k (m_dry jm).
Proof.
  intros Read Width Owned Step. eapply memchr_call_deterministic; [exact Step |].
  now apply (memchr_dry_from_owned jm sh bs b ofs k R).
Qed.

Theorem memchr_null_iff_line_has_no_nul b ofs line :
  scan_result (Vptr b ofs) (ConfigNumber.token_bytes line) = nullval <-> ~ In nul line.
Proof.
  rewrite <- zero_in_line_bytes, <- first_zero_absent.
  unfold scan_result. destruct (first_zero (ConfigNumber.token_bytes line)); simpl; split;
    intro Eq; try discriminate; reflexivity.
Qed.

Theorem memchr_scan_normal_file b ofs input lines : normal_lines input lines ->
  (Forall (fun line => scan_result (Vptr b ofs) (ConfigNumber.token_bytes line) = nullval) lines
   <-> ~ In nul input).
Proof.
  intro Reads. rewrite <- (line_nul_scans_exact _ _ Reads), !Forall_forall.
  setoid_rewrite memchr_null_iff_line_has_no_nul. reflexivity.
Qed.

(* Extract the load and call as one statement from the generated parser. *)
Fixpoint find_memchr (s : statement) : list statement :=
  match s with
  | Ssequence (Sset _ _) (Scall _ (Evar id _) _) =>
      if Pos.eqb id _memchr then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_memchr p ++ find_memchr q
  | _ => []
  end.

Definition scan_line := Ssequence (Sset _t'21 (Evar _line (tptr tuchar)))
  (Scall (Some _t'5) (Evar _memchr (Tfunction [tptr tvoid; tint; tulong] (tptr tvoid) cc_default))
    [Etempvar _t'21 (tptr tuchar); Econst_int Int.zero tint; Ecast (Etempvar _length tlong) tulong]).

Theorem config_read_scan_occurs : find_memchr (fn_body f_config_read) = [scan_line].
Proof. reflexivity. Qed.

Definition scan_environment := [memchr_zero_spec].
Definition scan_context := func_tycontext f_config_read ConfigWords.Vprog scan_environment nil.

Theorem config_read_scan_line {Espec : OracleKind} sh cell b ofs line :
  let bs := ConfigNumber.token_bytes line in let p := Vptr b ofs in
  let n := Vlong (Int64.repr (Zlength bs)) in
  semax scan_context
    (PROP (readable_share sh; Zlength bs <= Int64.max_signed)
     LOCAL (lvar _line (tptr tuchar) cell; temp _length n)
     SEP (data_at Tsh (tptr tuchar) p cell; WritevMemory.byte_array sh bs p))
    (hd Sskip (find_memchr (fn_body f_config_read)))
    (normal_ret_assert
      (PROP () LOCAL (lvar _line (tptr tuchar) cell; temp _length n;
                      temp _t'5 (scan_result p bs))
       SEP (data_at Tsh (tptr tuchar) p cell; WritevMemory.byte_array sh bs p))).
Proof.
  cbn zeta. rewrite config_read_scan_occurs. cbn [hd]. unfold scan_line, scan_context, scan_environment.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward.
  forward_call (sh, Vptr b ofs, ConfigNumber.token_bytes line).
  { entailer!. }
  entailer!.
Qed.

Lemma byte_array_pointer_at sh bs p i : readable_share sh -> 0 <= i < Zlength bs ->
  WritevMemory.byte_array sh bs p |-- valid_pointer (offset_val i p).
Proof.
  intros Read Index. unfold WritevMemory.byte_array.
  rewrite SeparationLogic.derives_eq. intros phi Owned.
  pose proof (data_at_local_facts sh (tarray tuchar (Zlength bs))
    (map WritevMemory.uchar_value bs) p) as Facts.
  rewrite SeparationLogic.derives_eq in Facts. destruct (Facts _ Owned) as [Fit _].
  rewrite (split3_data_at_Tarray_tuchar sh (Zlength bs) i (i + 1)) in Owned by
    (rewrite ?Zlength_map; lia).
  replace (i + 1 - i) with 1 in Owned by lia.
  assert (Address : field_address0 (Tarray tuchar (Zlength bs) noattr) [ArraySubsc i] p = offset_val i p).
  { rewrite field_address0_offset.
    - change (offset_val (1 * i) p = offset_val i p). now rewrite Z.mul_1_l.
    - eapply field_compatible0_cons_Tarray; try reflexivity; [exact Fit | lia]. }
  rewrite Address in Owned. apply (sepcon_valid_pointer1 _ _ _
    (sepcon_valid_pointer2 _ _ _ (data_at_valid_ptr sh (tarray tuchar 1) _ _
      (readable_nonidentity Read) ltac:(change (1 > 0); lia)))) in Owned.
  exact Owned.
Qed.

Lemma first_zero_inside bs i : first_zero bs = Some i -> 0 <= Z.of_nat i < Zlength bs.
Proof.
  intro Found. apply first_zero_finds_leftmost in Found as [At _].
  assert (i < Datatypes.length bs)%nat by (apply nth_error_Some; rewrite At; discriminate).
  rewrite Zlength_correct. lia.
Qed.

Fixpoint find_nul_exit (s : statement) : list statement :=
  match s with
  | Sifthenelse (Ebinop Cop.One (Etempvar id _) _ _) p q =>
      if Pos.eqb id _t'5 then [s] else find_nul_exit p ++ find_nul_exit q
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_nul_exit p ++ find_nul_exit q
  | _ => []
  end.

Definition nul_exit := Sifthenelse
  (Ebinop Cop.One (Etempvar _t'5 (tptr tvoid)) (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint)
  (Ssequence (Sset _start_line (Etempvar _line_no tulong))
    (Ssequence (Sset _error (Evar ___stringlit_19 (tarray tuchar 13))) Sbreak)) Sskip.

Theorem config_read_nul_exit_occurs : find_nul_exit (fn_body f_config_read) = [nul_exit].
Proof. reflexivity. Qed.

Definition embedded_nul_literal gv :=
  cstring Ers (ConfigWords.bytes "embedded NUL"%string) (gv ___stringlit_19).

Theorem config_read_nul_literal_matches : gvar_init v___stringlit_19 =
  map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
    (ConfigWords.bytes "embedded NUL"%string ++ [Byte.zero]).
Proof. reflexivity. Qed.

Theorem config_read_nul_exit {Espec : OracleKind} sh b ofs (line_no : int64) line gv :
  let bs := ConfigNumber.token_bytes line in let p := Vptr b ofs in
  semax scan_context
    (PROP (readable_share sh)
     LOCAL (temp _line_no (Vlong line_no); temp _t'5 (scan_result p bs); gvars gv)
     SEP (WritevMemory.byte_array sh bs p; embedded_nul_literal gv))
    (hd Sskip (find_nul_exit (fn_body f_config_read)))
    {| RA_normal := PROP (~ In nul line) LOCAL () SEP (WritevMemory.byte_array sh bs p; embedded_nul_literal gv);
       RA_break := PROP (In nul line) LOCAL (temp _start_line (Vlong line_no); temp _error (gv ___stringlit_19))
                    SEP (WritevMemory.byte_array sh bs p; embedded_nul_literal gv);
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. rewrite config_read_nul_exit_occurs. cbn [hd]. unfold nul_exit, scan_context, scan_environment.
  simplify_func_tycontext. abbreviate_semax. Intros.
  pose proof (memchr_null_iff_line_has_no_nul b ofs line) as NoNul.
  unfold scan_result in *. destruct (first_zero (ConfigNumber.token_bytes line)) as [i |] eqn:Found.
  - assert (In nul line) as HasNul.
    { apply zero_in_line_bytes. apply first_zero_finds_leftmost in Found as [At _].
      eapply nth_error_In; exact At. }
    forward_if.
    + entailer!.
      change (WritevMemory.byte_array sh (ConfigNumber.token_bytes line) (Vptr b ofs) *
        embedded_nul_literal gv |-- !! (Int64.repr 0 = Int64.zero) &&
          weak_valid_pointer (offset_val (Z.of_nat i) (Vptr b ofs))).
      apply VST.msl.seplog.andp_right; [apply VST.msl.seplog.prop_right; reflexivity |].
      apply valid_pointer_weak', sepcon_valid_pointer1, byte_array_pointer_at; auto.
      now apply first_zero_inside.
    + unfold embedded_nul_literal. forward. forward. forward. entailer!.
    + discriminate.
  - forward_if.
    + discriminate.
    + forward. entailer!. now apply NoNul.
Qed.
