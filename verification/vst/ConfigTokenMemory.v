From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require juicy_base.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigClight ConfigLex ConfigTokenizer.
From SemFlow Require ConfigWords ConfigId ConfigNumber ConfigLibc ConfigScan ProcessCore ScalarStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Import juicy_base.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Close Scope string_scope.

Definition context_input m arg ctx p :=
  if Val.eq arg nullval then Mem.loadv Mptr m ctx = Some p else arg = p.

Definition delimiter_write m p reply := match reply with
  | MoreWords skipped word _ _ => Mem.storev Mint8unsigned m (pointer_at (skipped ++ word) p) (Vubyte Byte.zero)
  | _ => Some m
  end.

Definition strtok_request arg delims ctx k m := ProcessCore.syscall "strtok_r"%string
  (mksignature [AST.Xptr; AST.Xptr; AST.Xptr] AST.Xptr cc_default)
  [tptr tuchar; tptr tuchar; tptr (tptr tuchar)] (tptr tuchar) cc_default [arg; delims; ctx] k m.

Inductive strtok_call : Clight.state -> Clight.state -> Prop :=
| Tokenize m m' m'' arg delims ctx p k rest reply :
    context_input m arg ctx p ->
    ConfigLibc.dry_cstring m p (ConfigNumber.token_bytes rest) ->
    ConfigLibc.dry_cstring m delims (ConfigNumber.token_bytes delimiters) ->
    token_call rest reply ->
    delimiter_write m p reply = Some m' ->
    Mem.storev Mptr m' ctx (continuation rest p reply) = Some m'' ->
    strtok_call (strtok_request arg delims ctx k m)
      (Clight.Returnstate (returned_word p reply) k m'').

Lemma text_fit_owned jm xs p R :
  (text_at xs p * R)%logic (m_phi jm) -> field_compatible (ConfigId.text_type xs) [] p.
Proof.
  intro Own. pose proof (WritevMemory.from_frame jm _ _ R (ConfigId.text_fit Tsh xs p) Own) as Fit.
  destruct Fit as (? & ? & _ & Found & _); exact Found.
Qed.

Lemma token_bytes_app xs ys : ConfigNumber.token_bytes (xs ++ ys) =
  ConfigNumber.token_bytes xs ++ ConfigNumber.token_bytes ys.
Proof. apply map_app. Qed.

Lemma prefix_not_nul xs ys : ~ In Byte.zero (ConfigNumber.token_bytes (xs ++ ys)) ->
  ~ In Byte.zero (ConfigNumber.token_bytes xs) /\ ~ In Byte.zero (ConfigNumber.token_bytes ys).
Proof. rewrite token_bytes_app, in_app_iff; tauto. Qed.

Lemma text_head_cell c suffix p :
  field_compatible (ConfigId.text_type (c :: suffix)) [] p ->
  ~ In Byte.zero (ConfigNumber.token_bytes [c]) ->
  text_at (c :: suffix) p =
  (data_at Tsh tuchar (Vubyte (Byte.repr (Z.of_nat (nat_of_ascii c)))) p *
   text_at suffix (offset_val 1 p))%logic.
Proof.
  intros Fit NoNul. change (c :: suffix) with ([c] ++ suffix) in *.
  unfold text_at. rewrite (ConfigId.text_split Tsh [c] suffix p Fit NoNul).
  unfold ConfigId.raw_prefix. change (Zlength [c]) with 1.
  cbn [ConfigNumber.token_bytes map]. rewrite data_at_tuchar_singleton_array_eq. reflexivity.
Qed.

Lemma empty_text_cell p : text_at [] p = data_at Tsh tuchar (Vubyte Byte.zero) p.
Proof.
  unfold text_at, ConfigId.text_at, cstring. rewrite data_at_tarray_tschar_tuchar.
  change ((!! (~ In Byte.zero []) && data_at Tsh (tarray tuchar 1) [Vubyte Byte.zero] p)%logic = data_at Tsh tuchar (Vubyte Byte.zero) p).
  rewrite VST.msl.log_normalize.prop_true_andp by (cbn; tauto). apply data_at_tuchar_singleton_array_eq.
Qed.

Lemma pointer_at_app x y p : pointer_at y (pointer_at x p) = pointer_at (x ++ y) p.
Proof. unfold pointer_at. rewrite Zlength_app, offset_offset_val; reflexivity. Qed.

Lemma text_fit_shorter xs ys p : Zlength xs <= Zlength ys ->
  field_compatible (ConfigId.text_type ys) [] p -> field_compatible (ConfigId.text_type xs) [] p.
Proof.
  intros Short Fit. unfold ConfigId.text_type in *. eapply field_compatible_array_smaller0; [exact Fit|].
  pose proof (Zlength_nonneg xs); lia.
Qed.

Lemma store_zero_byte jm p old R :
  (data_at Tsh tuchar old p * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev Mint8unsigned (m_dry jm) p (Vubyte Byte.zero) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh tuchar (Vubyte Byte.zero) p * R)%logic (m_phi after).
Proof.
  apply (ScalarStore.scalar_store jm tuchar Mint8unsigned old (Vubyte Byte.zero) p R old (Vubyte Byte.zero));
    try reflexivity; try apply JMeq_refl.
  vm_compute. intuition discriminate.
Qed.

Lemma store_saved_pointer jm ctx old saved R : isptr saved ->
  (context_at ctx old * R)%logic (m_phi jm) ->
  exists after,
    Mem.storev Mptr (m_dry jm) ctx saved = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (context_at ctx saved * R)%logic (m_phi after).
Proof.
  intro Ptr. destruct saved as [| | | | |b ofs]; try contradiction. unfold context_at.
  apply (ScalarStore.scalar_store jm (tptr tuchar) Mptr old (Vptr b ofs) ctx R old (Vptr b ofs));
    try reflexivity; try apply JMeq_refl; try exact I.
  exact (decode_encode_val_general (Vptr b ofs) Mptr Mptr).
Qed.

Lemma load_saved_pointer jm ctx p R : isptr p ->
  (context_at ctx p * R)%logic (m_phi jm) -> Mem.loadv Mptr (m_dry jm) ctx = Some p.
Proof.
  intros Ptr Own. pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  pose proof (proj1 Fit) as IsPtr. destruct ctx as [| | | | |b ofs]; try contradiction.
  unfold context_at in Own.
  rewrite <- (@mapsto_data_at' ConfigWords.CompSpecs Tsh (tptr tuchar) p p (Vptr b ofs)
    eq_refl eq_refl Fit (JMeq_refl _)) in Own.
  cbn [Mem.loadv]. apply (WritevMemory.readable_mapsto_load jm Tsh (tptr tuchar));
    try reflexivity; [apply readable_share_top | destruct p; try contradiction; discriminate |].
  eapply WritevMemory.from_frame; [apply VST.msl.seplog.derives_refl | exact Own].
Qed.

Lemma bring_cell_to_front (P Q R : mpred) : ((P * Q) * R |-- Q * (P * R)).
Proof.
  rewrite (VST.msl.seplog.sepcon_comm P Q), <- VST.msl.seplog.sepcon_assoc.
  apply VST.msl.seplog.derives_refl.
Qed.

Local Lemma swap_adjacent (P Q R : mpred) :
  (P * (Q * R))%logic = (Q * (P * R))%logic.
Proof. rewrite <- !VST.msl.seplog.sepcon_assoc. now rewrite (VST.msl.seplog.sepcon_comm P Q). Qed.

Lemma delimiter_write_storage jm rest p reply R : token_call rest reply ->
  (text_at rest p * R)%logic (m_phi jm) ->
  exists after,
    delimiter_write (m_dry jm) p reply = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (token_storage rest p reply * R)%logic (m_phi after).
Proof.
  intros Token Own. destruct Token as [rest Spaces | skip word Skip Word Nonempty |skip word sep tail Skip Word Nonempty Space].
  - exists jm. auto.
  - pose proof (text_fit_owned jm _ _ _ Own) as Fit.
    pose proof (ConfigLibc.owned_cstring_load jm _ _ _ _ readable_share_top Own) as Dry.
    destruct p as [| | | | |b ofs]; try contradiction.
    destruct Dry as (NZ & _ & _). apply prefix_not_nul in NZ as [SkipNZ _].
    unfold token_storage, delimiter_write, text_at, bytes_at, pointer_at.
    exists jm; repeat split; try reflexivity.
    now rewrite <- ConfigId.text_split by assumption.
  - pose proof (text_fit_owned jm _ _ _ Own) as Fit.
    pose proof (ConfigLibc.owned_cstring_load jm _ _ _ _ readable_share_top Own) as Dry.
    destruct p as [| | | | |b ofs]; try contradiction.
    destruct Dry as (NZ & _ & _).
    destruct (prefix_not_nul _ _ NZ) as (SkipNZ & TailNZ).
    destruct (prefix_not_nul _ _ TailNZ) as (WordNZ & RestNZ).
    change (sep :: tail) with ([sep] ++ tail) in RestNZ.
    destruct (prefix_not_nul _ _ RestNZ) as (SepNZ & _).
    set (p := Vptr b ofs) in *.
    set (q := pointer_at skip p).
    set (r := pointer_at (skip ++ word) p).
    assert (O1 : (text_at (word ++ sep :: tail) q * (bytes_at skip p * R))%logic (m_phi jm)).
    { unfold text_at in Own. rewrite (ConfigId.text_split _ skip _ _ Fit SkipNZ) in Own.
      change (((bytes_at skip p * text_at (word ++ sep :: tail) q) * R)%logic (m_phi jm)) in Own.
      eapply WritevMemory.use_derives; [apply bring_cell_to_front | exact Own]. }
    pose proof (text_fit_owned jm _ _ _ O1) as Fit1.
    assert (O2 : (text_at (sep :: tail) r * (bytes_at word q * (bytes_at skip p * R)))%logic (m_phi jm)).
    { unfold text_at in O1. rewrite (ConfigId.text_split _ word _ _ Fit1 WordNZ) in O1.
      change (offset_val (Zlength word) q) with (pointer_at word (pointer_at skip p)) in O1.
      rewrite pointer_at_app in O1.
      change (((bytes_at word q * text_at (sep :: tail) r) * (bytes_at skip p * R))%logic (m_phi jm)) in O1.
      eapply WritevMemory.use_derives; [apply bring_cell_to_front | exact O1]. }
    pose proof (text_fit_owned jm _ _ _ O2) as Fit2.
    rewrite text_head_cell in O2 by assumption.
    rewrite VST.msl.seplog.sepcon_assoc in O2.
    destruct (store_zero_byte jm _ _ _ O2) as (after & Store & Ghost & O3).
    assert (FitWord : field_compatible (ConfigId.text_type word) [] q).
    { eapply text_fit_shorter; [|exact Fit1]. rewrite Zlength_app. pose proof (Zlength_nonneg (sep :: tail)); lia. }
    pose proof (last_word_storage_to_continuation Tsh skip word p FitWord WordNZ) as Rejoin.
    cbv zeta in Rejoin. fold q r in Rejoin. rewrite empty_text_cell in Rejoin.
    exists after. split; [exact Store | split; [exact Ghost |]].
    change (ConfigId.text_at Tsh word q) with (text_at word q) in Rejoin.
    change (ConfigId.raw_prefix Tsh word q) with (bytes_at word q) in Rejoin.
    cbn [token_storage]. fold q. rewrite Rejoin. change (offset_val 1 r) with (pointer_at [sep] r) in O3.
    unfold r in O3. rewrite pointer_at_app, <- app_assoc in O3.
    eapply WritevMemory.use_derives; [|exact O3].
    rewrite !VST.msl.seplog.sepcon_assoc.
    fold r.
    set (token := bytes_at word q).
    set (skipped := bytes_at skip p).
    set (terminator := data_at Tsh tuchar (Vubyte Byte.zero) r).
    set (suffix := text_at tail (pointer_at (skip ++ word ++ [sep]) p)).
    rewrite (swap_adjacent token skipped), (swap_adjacent suffix skipped), (swap_adjacent terminator skipped).
    rewrite (swap_adjacent suffix token), (swap_adjacent terminator token).
    apply VST.msl.seplog.derives_refl.
Qed.

Definition tokenizer_frame rest p ctx old delims R :=
  (text_at rest p * (context_at ctx old * (delimiters_at delims * R)))%logic.
Definition tokenizer_after rest p ctx delims reply R :=
  (token_storage rest p reply *
   (context_at ctx (continuation rest p reply) * (delimiters_at delims * R)))%logic.

Lemma tokenizer_reads jm first rest p ctx old delims R :
  (first = false -> old = p) -> tokenizer_frame rest p ctx old delims R (m_phi jm) ->
  context_input (m_dry jm) (if first then p else nullval) ctx p /\
  isptr p /\ ConfigLibc.dry_cstring (m_dry jm) p (ConfigNumber.token_bytes rest) /\
  ConfigLibc.dry_cstring (m_dry jm) delims (ConfigNumber.token_bytes delimiters).
Proof.
  intros Saved Own. unfold tokenizer_frame in Own.
  pose proof (text_fit_owned _ _ _ _ Own) as Fit.
  pose proof (proj1 Fit) as IsPtr.
  split.
  { unfold context_input. destruct first.
    - destruct (Val.eq p nullval) as [-> | _]; [contradiction | reflexivity].
    - destruct (Val.eq nullval nullval) as [_ | Different]; [|contradiction Different; reflexivity].
      specialize (Saved eq_refl); subst old.
      eapply load_saved_pointer; [exact IsPtr |].
      rewrite <- swap_adjacent. exact Own. }
  split; [exact IsPtr |]. split.
  - eapply ConfigLibc.owned_cstring_load; [apply readable_share_top | exact Own].
  - apply (ConfigLibc.owned_cstring_load jm Ers delims _
      (text_at rest p * (context_at ctx old * R))%logic).
    + apply readable_Ers.
    + rewrite (swap_adjacent (delimiters_at delims) (text_at rest p)),
        (swap_adjacent (delimiters_at delims) (context_at ctx old)). exact Own.
Qed.

Lemma strtok_writes jm rest p ctx old delims R reply :
  isptr p -> tokenizer_frame rest p ctx old delims R (m_phi jm) -> token_call rest reply ->
  exists middle after,
    delimiter_write (m_dry jm) p reply = Some (m_dry middle) /\
    Mem.storev Mptr (m_dry middle) ctx (continuation rest p reply) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    tokenizer_after rest p ctx delims reply R (m_phi after).
Proof.
  intros Ptr Own Lex.
  destruct (delimiter_write_storage _ _ _ _ _ Lex Own) as (middle & Switched & MiddleGhost & Middle).
  assert (SavePtr : isptr (continuation rest p reply)) by (destruct p, reply; contradiction || exact I).
  rewrite swap_adjacent in Middle.
  destruct (store_saved_pointer _ _ _ _ _ SavePtr Middle) as (after & Store & Ghost & After).
  exists middle, after. split; [exact Switched | split; [exact Store | split; [congruence |]]].
  unfold tokenizer_after. now rewrite swap_adjacent.
Qed.

Theorem strtok_from_owned jm first rest p ctx old delims R k reply :
  (first = false -> old = p) ->
  tokenizer_frame rest p ctx old delims R (m_phi jm) -> token_call rest reply ->
  exists after,
    strtok_call (strtok_request (if first then p else nullval) delims ctx k (m_dry jm))
      (Clight.Returnstate (returned_word p reply) k (m_dry after)) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    tokenizer_after rest p ctx delims reply R (m_phi after).
Proof.
  intros Saved Own Lex.
  destruct (tokenizer_reads _ _ _ _ _ _ _ _ Saved Own) as (From & Ptr & Text & Delimiters).
  destruct (strtok_writes _ _ _ _ _ _ _ _ Ptr Own Lex) as (middle & after & Switched & Store & Ghost & After).
  exists after. split; [econstructor; eassumption | auto].
Qed.

Theorem strtok_enabled jm first rest p ctx old delims R k :
  (first = false -> old = p) -> tokenizer_frame rest p ctx old delims R (m_phi jm) ->
  exists next, strtok_call (strtok_request (if first then p else nullval) delims ctx k (m_dry jm)) next.
Proof.
  intros Saved Own. destruct (token_call_exists rest) as [reply Lex].
  destruct (strtok_from_owned jm first rest p ctx old delims R k reply Saved Own Lex) as (after & Step & _).
  eauto.
Qed.

Theorem strtok_call_realizes_contract jm first rest p ctx old delims R k next :
  (first = false -> old = p) -> tokenizer_frame rest p ctx old delims R (m_phi jm) ->
  strtok_call (strtok_request (if first then p else nullval) delims ctx k (m_dry jm)) next ->
  exists reply after, token_call rest reply /\
    next = Clight.Returnstate (returned_word p reply) k (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    tokenizer_after rest p ctx delims reply R (m_phi after).
Proof.
  intros Saved Own Step.
  destruct (tokenizer_reads _ _ _ _ _ _ _ _ Saved Own) as (Read & Ptr & Text & _).
  inversion Step as [m m' m'' arg d save src cont chunk tok Read' Text' _ Lex Stored Saved']; subst.
  assert (src = p) as ->.
  { unfold context_input in *. destruct (Val.eq (if first then p else nullval) nullval); congruence. }
  assert (chunk = rest) as ->.
  { apply ConfigTaskRefinement.token_bytes_injective. eapply ConfigLibc.dry_cstring_unique; eassumption. }
  destruct (strtok_writes _ _ _ _ _ _ _ _ Ptr Own Lex) as (middle & after & Switched & Store & Ghost & After).
  assert (m' = m_dry middle) as -> by congruence.
  assert (m'' = m_dry after) as -> by congruence.
  exists tok, after. auto.
Qed.
