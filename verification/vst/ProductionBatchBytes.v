From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Memdata.
From SemFlow Require Import ProductionCsvRecord ProductionFormat ProductionFormatPair ProductionFormatStore
  ProductionRowCall ProductionRowParts ProductionWriteVectors TraceWriteAll.
From SemFlow Require ConfigLibc.
Local Open Scope Z_scope.
Definition available m table eb text row p := payload_image m table eb p /\
  (forall ofs, payload_address p = Vptr text ofs -> Ptrofs.unsigned ofs + Zlength (payload_bytes p) <= 144*row).
Definition batch_bytes m table eb text row vs := Forall vector_ok vs /\
  forall p, In p (map vector_payload vs) -> available m table eb text row p.
Lemma batch_images m table eb text row vs : batch_bytes m table eb text row vs ->
  payload_images m table eb (map vector_payload vs).
Proof. intros [_ Read] p In. exact (proj1 (Read _ In)). Qed.
Lemma batch_bytes_step m m' table eb text row vs : Mem.unchanged_on (except_row text table row) m m' ->
  batch_bytes m table eb text row vs -> batch_bytes m' table eb text (row+1) vs.
Proof.
  intros Keep [Ok Data]. split;[exact Ok|]. intros p In.
  destruct (Data _ In) as [(a & ofs & Addr & T & E & Limit & Load) Before]. split.
  - exists a,ofs. refine (conj Addr (conj T (conj E (conj Limit _)))).
    eapply Mem.loadbytes_unchanged_on;[exact Keep| |exact Load]. intros z Range. split;[exact T|].
    destruct (Pos.eq_dec a text) as [->|Ne]; [right;left;specialize (Before _ Addr);lia|left;exact Ne].
  - intros z Eq. specialize (Before _ Eq). lia.
Qed.
Lemma batch_bytes_app m table eb text row vs ws : batch_bytes m table eb text row vs ->
  batch_bytes m table eb text row ws -> batch_bytes m table eb text row (vs ++ ws).
Proof.
  intros [A B] [C D]. split;[now apply Forall_app|]. intros p. rewrite map_app,in_app_iff. intros [In|In]; auto.
Qed.
Lemma key_bytes m id key : ConfigLibc.dry_cstring m (Vptr id Ptrofs.zero) key ->
  Zlength key <= Ptrofs.max_unsigned /\ Mem.loadbytes m id 0 (Zlength key) = Some (map Byte key).
Proof.
  intros [_ [Fits Read]]. unfold ConfigLibc.cstring_size in *. rewrite Ptrofs.unsigned_zero in Read.
  split; [rep_lia|]. pose proof (Zlength_nonneg key) as Low.
  apply Mem.loadbytes_split in Read as (x & y & X & Y & Eq); try lia.
  unfold ConfigLibc.terminated_bytes in Eq. rewrite map_app in Eq.
  pose proof (Mem.loadbytes_length _ _ _ _ _ X) as Lx.
  assert (L : length (map Byte key) = length x) by (rewrite Lx,map_length,Zlength_correct,Nat2Z.id; reflexivity).
  apply (f_equal (firstn (length x))) in Eq. rewrite !List.firstn_app, L, Nat.sub_diag, !firstn_O, !app_nil_r, firstn_all in Eq.
  rewrite <- L, firstn_all in Eq. rewrite Eq. exact X.
Qed.
Lemma part_valid a ofs data : 0 < Zlength data <= Ptrofs.max_unsigned -> vector_ok (part_vec (Vptr a ofs) data).
Proof.
  intros [Low High]. refine (conj I (conj readable_share_top (conj _ High))). rewrite Zlength_correct in Low.
  change (0 < length data)%nat. lia.
Qed.
Lemma row_vectors_available m table eb text row id pre key post :
  text <> table -> text <> eb -> id <> table -> id <> eb -> id <> text -> 0 <= row < 32 ->
  0 < Zlength pre < 96 -> 0 < Zlength post < 48 -> 0 < Zlength key ->
  row_text_bytes m text row pre post -> ConfigLibc.dry_cstring m (Vptr id Ptrofs.zero) key ->
  batch_bytes m table eb text (row+1) (row_vecs text row (Vptr id Ptrofs.zero) pre key post).
Proof.
  intros T E It Ie Ix Row Pre Post Pos [A B] Key. destruct (key_bytes _ _ _ Key) as [Limit Read]. split.
  - repeat (apply Forall_cons;[apply part_valid;rep_lia|]). apply Forall_nil.
  - intros p In. cbn [map row_vecs List.In] in In. destruct In as [<-|[<-|[<-|[]]]];
      unfold available,payload_image,part_vec;cbn [vector_payload payload_address payload_bytes];split.
    + eexists _,_. refine (conj eq_refl (conj T (conj E _))). rewrite Ptrofs.unsigned_repr by rep_lia. split;[rep_lia|exact A].
    + intros ofs [= <-]. rewrite Ptrofs.unsigned_repr by rep_lia. lia.
    + eexists _,_. refine (conj eq_refl (conj It (conj Ie _))). rewrite Ptrofs.unsigned_zero,Z.add_0_l. now split.
    + intros ofs Eq. injection Eq as Eq _. contradiction.
    + eexists _,_. refine (conj eq_refl (conj T (conj E _))). rewrite Ptrofs.unsigned_repr by rep_lia. split;[rep_lia|exact B].
    + intros ofs [= <-]. rewrite Ptrofs.unsigned_repr by rep_lia. lia.
Qed.
Lemma row_positive seq code a pid kind x y result :
  0 < Zlength (row_prefix seq code a pid) /\ 0 < Zlength (row_suffix code kind x y result).
Proof.
  split.
  - unfold row_prefix,prefix. rewrite Zlength_app, Zlength_app. apply Z.add_nonneg_pos;[apply Zlength_nonneg|].
    apply Z.add_pos_nonneg;[change (0 < 1);lia|apply Zlength_nonneg].
  - unfold row_suffix,suffix. destruct (counts_case code), (value_case code);rewrite Zlength_app;
      (apply Z.add_pos_nonneg;[change (0 < 3);lia|apply Zlength_nonneg]).
Qed.
Lemma flatten_row vs text row id pre key post : flatten (vs ++ row_vecs text row id pre key post) =
  flatten vs ++ (pre ++ key ++ post).
Proof.
  unfold flatten. rewrite map_app,concat_app. cbn [row_vecs map concat vector_bytes part_vec vector_payload vector_offset payload_bytes skipn].
  now rewrite app_nil_r.
Qed.
