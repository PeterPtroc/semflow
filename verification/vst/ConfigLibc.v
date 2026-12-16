From Coq Require Import Lia Strings.String.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigClight ConfigTask ConfigOwned.
From SemFlow Require ProcessCore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Definition terminated_bytes xs := map Byte (xs ++ [Byte.zero]).
Definition cstring_size (xs : list byte) := Zlength xs + 1.
Definition dry_cstring m p xs := match p with
  | Vptr b ofs => ~ In Byte.zero xs /\ cstring_size xs < Ptrofs.modulus /\
      Mem.loadbytes m b (Ptrofs.unsigned ofs) (cstring_size xs) = Some (terminated_bytes xs)
  | _ => False
  end.

Lemma terminated_size xs : Zlength (terminated_bytes xs) = cstring_size xs.
Proof. unfold terminated_bytes, cstring_size. rewrite Zlength_map, Zlength_app. reflexivity. Qed.

Lemma cstring_data_at_uchar {cs : compspecs} sh bytes p :
  cstring sh bytes p |-- !! (~ In Byte.zero bytes) &&
    @WritevMemory.byte_array cs sh (bytes ++ [Byte.zero]) p.
Proof.
  unfold cstring, WritevMemory.byte_array.
  rewrite data_at_tarray_tschar_tuchar, Zlength_app, Zlength_cons, Zlength_nil. apply derives_refl.
Qed.

Theorem owned_cstring_load {cs : compspecs} jm sh p bytes R :
  readable_share sh -> (cstring sh bytes p * R)%logic (m_phi jm) ->
  dry_cstring (m_dry jm) p bytes.
Proof.
  intros Read Owned.
  pose proof (WritevMemory.from_frame jm _ _ R (cstring_local_facts sh bytes p) Owned) as Fit.
  destruct Fit as (r1 & r2 & _ & [Ptr Size] & _).
  pose proof (WritevMemory.from_frame jm _ _ R (cstring_data_at_uchar sh bytes p) Owned) as ByteArray.
  destruct p as [| | | | |b ofs]; try contradiction. simpl in Ptr.
  unfold dry_cstring. split.
  - destruct ByteArray as (f1 & f2 & J & [NoNul _] & _). exact NoNul.
  - split; [exact Size |]. unfold cstring_size, terminated_bytes.
    replace (Zlength bytes + 1) with (Zlength (bytes ++ [Byte.zero])) by (rewrite Zlength_app; reflexivity).
    apply (@WritevMemory.byte_array_load cs jm sh); [exact Read |].
    destruct ByteArray as (f1 & f2 & Joined & [_ Values] & Frame).
    exists f1, f2. tauto.
Qed.

Lemma terminated_prefix xs ys rest :
  ~ In Byte.zero xs -> ~ In Byte.zero ys ->
  terminated_bytes ys = terminated_bytes xs ++ rest -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] X Y Eq;
    unfold terminated_bytes in Eq; simpl in Eq.
  - reflexivity.
  - exfalso. apply Y. left. congruence.
  - exfalso. apply X. left. congruence.
  - injection Eq as Head Tail. subst y. f_equal.
    apply IH; [intro InX; apply X; now right | intro InY; apply Y; now right | exact Tail].
Qed.

Lemma dry_cstring_shorter m p x y :
  cstring_size x <= cstring_size y -> dry_cstring m p x -> dry_cstring m p y -> x = y.
Proof.
  destruct p as [| | | | |b ofs]; try (simpl; tauto).
  intros Len (NoX & FitX & LoadX) (NoY & FitY & LoadY).
  replace (cstring_size y) with (cstring_size x + (cstring_size y - cstring_size x)) in LoadY by lia.
  assert (cstring_size x >= 0) as Nonneg by (unfold cstring_size; pose proof (Zlength_nonneg x); lia).
  destruct (Mem.loadbytes_split _ _ _ _ _ _ LoadY Nonneg ltac:(lia)) as (prefix & tail & AtX & _ & Whole).
  rewrite LoadX in AtX. injection AtX as At. subst prefix. eapply terminated_prefix; eassumption.
Qed.

Theorem dry_cstring_unique m p xs ys : dry_cstring m p xs -> dry_cstring m p ys -> xs = ys.
Proof.
  intros X Y. destruct (Z_le_gt_dec (cstring_size xs) (cstring_size ys)); [|symmetry];
    eapply dry_cstring_shorter; eauto; lia.
Qed.

(* The application owns the C payload of each live libc allocation. Dry
   freshness follows from CompCert's block semantics once the system's heap
   table is related to these live blocks. *)
Definition live_id_blocks ids m := Forall (fun a => Mem.valid_block m (id_block a)) ids.

Inductive libc_strdup (pr : ProcessCore.Process) (src : val) : mem -> option IdAllocation -> mem -> Prop :=
| DuplicateString m xs allocated fresh ready :
    dry_cstring m src xs ->
    Mem.alloc m 0 (cstring_size xs) = (allocated, fresh) ->
    Mem.storebytes allocated fresh 0 (terminated_bytes xs) = Some ready ->
    libc_strdup pr src m (Some (id_allocation fresh (cstring_size xs))) ready
| DuplicateNoMemory m xs m' :
    dry_cstring m src xs -> ProcessCore.set_errno pr m 12 = Some m' ->
    libc_strdup pr src m None m'.

Inductive strdup_call pr : Clight.state -> option IdAllocation -> Clight.state -> Prop :=
| ExecStrdup sg args cc k m m' src result :
    libc_strdup pr src m result m' ->
    strdup_call pr (ProcessCore.syscall "strdup"%string sg args (tptr tuchar) cc [src] k m)
      result (Clight.Returnstate (duplicate_address result) k m').

Theorem strdup_dry_post pr src ids bytes m m' result :
  dry_cstring m src bytes -> live_id_blocks ids m -> libc_strdup pr src m result m' ->
  duplicate_result ids bytes result /\
  live_id_blocks (duplicate_allocations ids result) m' /\
  match result with
  | Some a => dry_cstring m' (id_pointer a) bytes /\
      forall b ofs n, Mem.valid_block m b -> 0 <= n ->
      Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n
  | None => ProcessCore.set_errno pr m 12 = Some m'
  end.
Proof.
  intros Read Live Step. inversion Step as [m0 xs allocated fresh ready Bytes Alloc Store | m0 xs failed Bytes Errno]; subst.
  - assert (xs = bytes) as -> by (eapply dry_cstring_unique; eassumption).
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ Alloc) as Fresh.
    cbn [duplicate_result duplicate_allocations]. split.
    { split; [reflexivity |]. intro Found. apply in_map_iff in Found as (a & At & InTable).
      change (id_block a = fresh) in At.
      apply Forall_forall with (x:=a) in Live; [apply Fresh; now rewrite <- At | exact InTable]. }
    split.
    { apply Forall_app. split.
      - eapply Forall_impl; [|exact Live]. intros a Valid.
        eapply Mem.storebytes_valid_block_1; [exact Store |]. eapply Mem.valid_block_alloc; eassumption.
      - constructor; [|constructor]. cbn [id_block].
        eapply Mem.storebytes_valid_block_1; [exact Store |]. eapply Mem.valid_new_block; eassumption. }
    split.
    { destruct src; try contradiction. destruct Read as (NoNul & Fits & _).
      simpl [id_pointer]. rewrite Ptrofs.unsigned_zero. split; [exact NoNul |].
      split; [exact Fits |]. rewrite <- terminated_size, Zlength_correct.
      eapply Mem.loadbytes_storebytes_same; exact Store. }
    intros b ofs n Valid Nonnegative.
    transitivity (Mem.loadbytes allocated b ofs n).
    + eapply Mem.loadbytes_storebytes_other; [exact Store | lia | left; intro Equal; subst; contradiction].
    + eapply Mem.loadbytes_alloc_unchanged; eassumption.
  - split; [exact I |]. split; [|exact Errno].
    unfold ProcessCore.set_errno in Errno. destruct (ProcessCore.errno_cell pr); try discriminate.
    unfold live_id_blocks in *. eapply Forall_impl; [|exact Live].
    intros a Valid. eapply Mem.store_valid_block_1; [exact Errno | exact Valid].
Qed.

Theorem strdup_dry_success_exists pr src bytes m :
  dry_cstring m src bytes ->
  exists a m', libc_strdup pr src m (Some a) m'.
Proof.
  intro Read.
  destruct (Mem.alloc m 0 (cstring_size bytes)) as [allocated fresh] eqn:Alloc.
  assert (Write : Mem.range_perm allocated fresh 0
      (0 + Z.of_nat (List.length (terminated_bytes bytes))) Cur Writable).
  { rewrite <- Zlength_correct, terminated_size. intros pos Bounds.
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Alloc | lia] | constructor]. }
  destruct (Mem.range_perm_storebytes _ _ _ _ Write) as (ready & Store).
  exists (id_allocation fresh (cstring_size bytes)), ready. econstructor; eassumption.
Qed.

Theorem strdup_failure_preserves_frame pr jm src old R m' :
  (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * R)%logic (m_phi jm) ->
  libc_strdup pr src (m_dry jm) None m' ->
  exists jm', m_dry jm' = m' /\
    (ConfigNumber.errno_at (ProcessCore.errno_cell pr) (Int.repr 12) * R)%logic (m_phi jm').
Proof.
  intros Owned Step.
  assert (Store : ProcessCore.set_errno pr (m_dry jm) 12 = Some m') by (inversion Step; assumption).
  destruct (WritevMemory.errno_mapsto_store_frame_and_ghost _ _ _ _ _ _ Owned Store) as (after & Dry & _ & Frame).
  exists after. auto.
Qed.
