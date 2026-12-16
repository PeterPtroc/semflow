From Coq Require Import Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Memdata.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigNumber ScalarStore.
From SemFlow Require ConfigLibc ConfigTaskRefinement ConfigTokenMemory DecimalPrefix ProcessCore WritevMemory.

Local Transparent mpred Nveric Sveric.

Definition strtol_external : Clight.fundef := Ctypes.External (EF_external "strtol"%string
  (mksignature [AST.Xptr; AST.Xptr; AST.Xint] AST.Xlong cc_default))
  [uchar_ptr; tptr uchar_ptr; tint] tlong cc_default.
Definition strtol_request src endp k m := Clight.Callstate strtol_external [src; endp; Vint (Int.repr 10)] k m.

Theorem strtol_external_generated : PTree.get _strtol (prog_defmap ConfigClight.prog) = Some (Gfun strtol_external).
Proof. reflexivity. Qed.

Definition strtol_write_errno m ep err := if Int.eq err Int.zero then Some m else Mem.storev Mint32 m ep (Vint err).
Definition strtol_end src cut := offset_val (Z.of_nat cut) src.

(* Base ten in the C locale, for a token obtained from the input lexer.
   The caller clears errno. Return the first unconverted address even when
   the numeric result saturates. Leave errno alone when the reply is zero. *)
Inductive strtol_call ep : Clight.state -> Clight.state -> Prop :=
| RunStrtol src endp k m m1 m2 token cut value err :
    ConfigLibc.dry_cstring m src (token_bytes token) -> DecimalPrefix.token_has_no_space token ->
    Mem.loadv Mint32 m ep = Some (Vint Int.zero) ->
    strtol_result token cut value err ->
    Mem.storev Mptr m endp (strtol_end src cut) = Some m1 ->
    strtol_write_errno m1 ep err = Some m2 ->
    strtol_call ep (strtol_request src endp k m) (Clight.Returnstate (Vlong (Int64.repr value)) k m2).

Definition strtol_before sh src endp ep token R :=
  (cstring sh (token_bytes token) src * (data_at_ Tsh uchar_ptr endp * (errno_at ep Int.zero * R)))%logic.
Definition strtol_after sh src endp ep token cut err R :=
  (cstring sh (token_bytes token) src * (data_at Tsh uchar_ptr (strtol_end src cut) endp * (errno_at ep err * R)))%logic.

Local Lemma strtol_owned_arguments jm sh src endp ep token R :
  readable_share sh -> strtol_before sh src endp ep token R (m_phi jm) ->
  ConfigLibc.dry_cstring (m_dry jm) src (token_bytes token) /\ Mem.loadv Mint32 (m_dry jm) ep = Some (Vint Int.zero).
Proof.
  intros Read Owned. unfold strtol_before in Owned. split.
  - eapply ConfigLibc.owned_cstring_load; eassumption.
  - eapply (WritevMemory.errno_mapsto_load jm ep Int.zero) with
      (R := (cstring sh (token_bytes token) src * (data_at_ Tsh uchar_ptr endp * R))%logic).
    fold (errno_at ep Int.zero). eapply WritevMemory.use_derives; [|exact Owned].
    cancel; apply VST.msl.seplog.derives_refl.
Qed.

Local Lemma strtol_owned_writes jm sh src endp ep token R cut err :
  ConfigLibc.dry_cstring (m_dry jm) src (token_bytes token) -> strtol_before sh src endp ep token R (m_phi jm) ->
  exists interim after,
    Mem.storev Mptr (m_dry jm) endp (strtol_end src cut) = Some (m_dry interim) /\
    strtol_write_errno (m_dry interim) ep err = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    strtol_after sh src endp ep token cut err R (m_phi after).
Proof.
  intros Text Owned.
  assert (Pointer : isptr (strtol_end src cut)).
  { destruct src; cbn in Text |- *; contradiction || exact I. }
  set (unchanged := cstring sh (token_bytes token) src).
  assert (EndCell : (data_at_ Tsh uchar_ptr endp * (unchanged * (errno_at ep Int.zero * R)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold strtol_before, unchanged. cancel; apply VST.msl.seplog.derives_refl. }
  destruct (ConfigTokenMemory.store_saved_pointer jm endp Vundef (strtol_end src cut) _ Pointer EndCell)
    as (interim & StoreEnd & Ghost & WithEnd).
  exists interim. unfold strtol_write_errno. destruct (Int.eq err Int.zero) eqn:IsZero.
  - apply Int.same_if_eq in IsZero. subst err.
    exists interim. refine (conj StoreEnd (conj eq_refl (conj Ghost _))).
    eapply WritevMemory.use_derives; [|exact WithEnd]. unfold strtol_after, unchanged.
    cancel; apply VST.msl.seplog.derives_refl.
  - assert (ErrnoCell : (errno_at ep Int.zero * (unchanged * (data_at Tsh uchar_ptr (strtol_end src cut) endp * R)))%logic (m_phi interim)).
    { eapply WritevMemory.use_derives; [|exact WithEnd]. cancel; apply VST.msl.seplog.derives_refl. }
    destruct (WritevMemory.errno_mapsto_storev interim ep Int.zero err Ews _ writable_Ews ErrnoCell)
      as (after & StoreErr & Ghost' & WithErr).
    exists after. refine (conj StoreEnd (conj StoreErr (conj (eq_trans Ghost' Ghost) _))).
    eapply WritevMemory.use_derives; [|exact WithErr]. unfold strtol_after, unchanged, errno_at.
    cancel; apply VST.msl.seplog.derives_refl.
Qed.

Theorem strtol_enabled jm sh src endp ep token R k :
  readable_share sh -> DecimalPrefix.token_has_no_space token -> strtol_before sh src endp ep token R (m_phi jm) ->
  exists returned, strtol_call ep (strtol_request src endp k (m_dry jm)) returned.
Proof.
  intros Read Spacing Owned. destruct (strtol_owned_arguments _ _ _ _ _ _ _ Read Owned) as (Text & Errno).
  destruct (strtol_total token) as (cut & value & err & Result).
  destruct (strtol_owned_writes _ _ _ _ _ _ _ cut err Text Owned) as (interim & after & End & Err & _).
  exists (Clight.Returnstate (Vlong (Int64.repr value)) k (m_dry after)).
  econstructor; eassumption.
Qed.

Theorem strtol_call_realizes_contract jm sh src endp ep token R k returned :
  readable_share sh -> strtol_before sh src endp ep token R (m_phi jm) ->
  strtol_call ep (strtol_request src endp k (m_dry jm)) returned ->
  exists cut value err after, strtol_result token cut value err /\
    returned = Clight.Returnstate (Vlong (Int64.repr value)) k (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    strtol_after sh src endp ep token cut err R (m_phi after).
Proof.
  intros Read Owned Called. destruct (strtol_owned_arguments _ _ _ _ _ _ _ Read Owned) as (Text & _).
  inversion Called as [src' endp' k' m m1 m2 token' cut value err Text' Spacing Errno Result End Err]; subst.
  assert (token' = token) by (apply ConfigTaskRefinement.token_bytes_injective; eapply ConfigLibc.dry_cstring_unique; eassumption).
  subst token'.
  destruct (strtol_owned_writes _ _ _ _ _ _ _ cut err Text Owned) as (interim & after & WriteEnd & WriteErr & Ghost & Post).
  rewrite End in WriteEnd. injection WriteEnd as ->. rewrite Err in WriteErr. injection WriteErr as ->.
  exists cut, value, err, after. exact (conj Result (conj eq_refl (conj Ghost Post))).
Qed.

Theorem strtol_preserves_nextblock ep src endp k m returned :
  strtol_call ep (strtol_request src endp k m) returned ->
  Mem.nextblock (ProcessCore.state_mem returned) = Mem.nextblock m.
Proof.
  inversion 1 as [src' endp' k' m0 m1 m2 token cut value err Text Spacing Errno Result End Err]; subst.
  assert (Blocks : Mem.nextblock m1 = Mem.nextblock m).
  { destruct endp; cbn [Mem.storev] in End; try discriminate. eapply Mem.nextblock_store; exact End. }
  cbn [ProcessCore.state_mem]. rewrite <- Blocks. unfold strtol_write_errno in Err.
  destruct (Int.eq err Int.zero); [congruence |].
  destruct ep; cbn [Mem.storev] in Err; try discriminate. eapply Mem.nextblock_store; exact Err.
Qed.
