From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem binop_lemmas4.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigNumber ConfigNumberMemory ConfigReadStart ConfigReadTokenControl ScalarStore.
From SemFlow Require ConfigLibc WritevMemory.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Notation TT := (@VST.msl.seplog.TT mpred Nveric).

Definition strtol_reads m src endp ep token cut err :=
  Mem.loadv Mptr m endp = Some (strtol_end src cut) /\
  Mem.loadv Mint32 m ep = Some (Vint err) /\
  pointer_test m src true /\ pointer_test m (strtol_end src cut) true /\
  Mem.loadv Mint8unsigned m (strtol_end src cut) =
    Some (Vubyte (byte_at_end (token_bytes token) (Z.of_nat cut))) /\
  Int.eq (Int.repr (Byte.unsigned (byte_at_end (token_bytes token) (Z.of_nat cut)))) Int.zero =
    Nat.eqb cut (List.length token) /\ Z.of_nat cut < Ptrofs.modulus.

(* Retrieve the same reads needed by the short-circuit guards. Splitting
   the cstring at the end offset handles both a terminator and a suffix. *)
Theorem strtol_after_provides_guard_reads jm sh src endp ep token cut err R :
  readable_share sh -> (cut <= List.length token)%nat ->
  strtol_after sh src endp ep token cut err R (m_phi jm) -> strtol_reads (m_dry jm) src endp ep token cut err.
Proof.
  intros Read Cut Owned.
  unfold strtol_after in Owned. set (bytes := token_bytes token) in *.
  set (i := Z.of_nat cut) in *. set (finish := strtol_end src cut) in *.
  set (Keep := (data_at Tsh uchar_ptr finish endp * (errno_at ep err * R))%logic).
  fold Keep in Owned.
  pose proof (ConfigLibc.owned_cstring_load jm sh src bytes Keep Read Owned) as Dry.
  pose proof (cstring_pointer_test _ _ _ _ _ Read Owned) as BeginPointer.
  destruct src as [| | | | |b pos]; try contradiction Dry.
  destruct Dry as (NoNul & Size & _).
  assert (Len : Zlength bytes = Z.of_nat (List.length token)).
  { unfold bytes, token_bytes. now rewrite Zlength_map, Zlength_correct. }
  assert (Bound : 0 <= i <= Zlength bytes) by (unfold i; lia).
  pose proof (WritevMemory.from_frame jm _ _ Keep (ConfigLibc.cstring_data_at_uchar sh bytes (Vptr b pos)) Owned) as Fit.
  assert (Compatible : field_compatible (tarray tuchar (Zlength bytes + 1)) [] (Vptr b pos)).
  { destruct Fit as (r1 & r2 & Joined & [_ FitAt] & Frame).
    unfold WritevMemory.byte_array in FitAt. rewrite Zlength_app, Zlength_cons, Zlength_nil in FitAt.
    eapply (WritevMemory.data_at_facts_in_frame jm _ _ _ _ TT). exists r1, r2. exact (conj Joined (conj FitAt Frame)). }
  assert (Char : (data_at sh tuchar (Vubyte (byte_at_end bytes i)) finish * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold finish, strtol_end. fold i.
    pose proof (cstring_at_cut sh bytes (Vptr b pos) i ltac:(lia) Compatible) as Split.
    cbv beta zeta in Split. rewrite VST.msl.log_normalize.prop_true_andp in Split by exact NoNul.
    rewrite Split. unfold Keep. cancel; apply VST.msl.log_normalize.TT_right. }
  assert (EndPointer : pointer_test (m_dry jm) finish true).
  { right. unfold finish, strtol_end. cbn [offset_val]. do 2 eexists. refine (conj eq_refl (conj eq_refl _)).
    apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Char].
    apply valid_pointer_weak', sepcon_valid_pointer1, data_at_valid_ptr; [now apply readable_nonidentity | reflexivity]. }
  assert (FinishDefined : finish <> Vundef) by (unfold finish, strtol_end; discriminate).
  unfold strtol_reads. fold bytes i finish.
  split.
  - eapply (load_owned_scalar jm uchar_ptr Mptr) with (R := (cstring sh bytes (Vptr b pos) * (errno_at ep err * R))%logic);
      try reflexivity; try apply JMeq_refl; [exact FinishDefined |].
    eapply WritevMemory.use_derives; [|exact Owned]. unfold Keep. cancel.
  - split.
    + eapply (WritevMemory.errno_mapsto_load jm ep err) with (R := (cstring sh bytes (Vptr b pos) * (data_at Tsh uchar_ptr finish endp * R))%logic).
      fold (errno_at ep err). eapply WritevMemory.use_derives; [|exact Owned]. unfold Keep. cancel.
    + refine (conj BeginPointer (conj EndPointer (conj _ (conj _ _)))).
      * unfold finish, strtol_end in *. cbn [offset_val Mem.loadv] in *.
        eapply (WritevMemory.readable_mapsto_load jm sh tuchar Mint8unsigned);
          [exact Read | reflexivity | reflexivity | discriminate |].
        eapply WritevMemory.use_derives; [|exact Char]. apply sepcon_derives; [| apply VST.msl.seplog.derives_refl].
        rewrite <- (mapsto_data_at' sh tuchar (Vubyte (byte_at_end bytes i)) _ _ eq_refl eq_refl
          (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Char) (JMeq_refl _)).
        apply VST.msl.seplog.derives_refl.
      * rewrite cut_byte_zero by assumption. rewrite Len. unfold i.
        destruct (Nat.eqb_spec cut (List.length token)); [apply Z.eqb_eq | apply Z.eqb_neq]; lia.
      * unfold ConfigLibc.cstring_size in Size. lia.
Qed.

Definition bad_number_start cut err := orb (negb (Int.eq err Int.zero)) (Nat.eqb cut O).
Definition bad_number_tail (token : list ascii) cut err := orb (bad_number_start cut err) (negb (Nat.eqb cut (List.length token))).
Definition bad_number_lower token cut value err lo := orb (bad_number_tail token cut err) (value <? lo).
Definition bad_number token cut value err lo hi := orb (bad_number_lower token cut value err lo) (hi <? value).

Lemma bad_number_false token cut value err lo hi :
  bad_number token cut value err lo hi = false <->
    err = Int.zero /\ (0 < cut)%nat /\ cut = List.length token /\ lo <= value <= hi.
Proof.
  unfold bad_number, bad_number_lower, bad_number_tail, bad_number_start.
  repeat rewrite Bool.orb_false_iff.
  rewrite !Bool.negb_false_iff, Nat.eqb_neq, Nat.eqb_eq, !Z.ltb_ge.
  split.
  - intros ((((NoError & Nonempty) & Whole) & Lower) & Upper).
    apply Int.same_if_eq in NoError. intuition lia.
  - intros (-> & Nonempty & Whole & Lower & Upper). rewrite Int.eq_true. intuition lia.
Qed.

Theorem strtol_guards_refine_number token cut value err lo hi :
  int_range lo -> int_range hi -> strtol_result token cut value err ->
  number_outcome token lo hi (if bad_number token cut value err lo hi then None else Some value).
Proof.
  intros Lower Upper Conversion. destruct (bad_number token cut value err lo hi) eqn:Bad.
  - intros candidate Valid.
    destruct (strtol_complete _ _ _ _ _ _ _ Lower Upper Conversion Valid) as (NoError & Nonempty & Whole & <-).
    destruct Valid as [_ Bounds].
    pose proof (proj2 (bad_number_false token cut value err lo hi) (conj NoError (conj Nonempty (conj Whole Bounds)))) as Good.
    congruence.
  - apply bad_number_false in Bad as (NoError & Nonempty & Whole & Bounds).
    now apply (strtol_valid token cut value err lo hi).
Qed.
