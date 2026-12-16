From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_lemmas compcert_rmaps res_predicates mapsto_memory_block.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionFormat ProductionFormatSchedule
  ProductionMemoryFrame ProductionWriteSite SharedProjection.
From SemFlow Require ConfigLibc InitialMemoryFrame ProcessPrivateStore ProductionDiagnostics WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

Lemma private_bytes_sync view m after b ofs data : import_shared (Some view) m = Some m ->
  b <> shared_block view -> Mem.storebytes m b ofs data = Some after -> import_shared (Some view) after = Some after.
Proof.
  destruct view as [shared bytes]. cbn [import_shared shared_block shared_bytes]. intros Same Apart Store.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Same) as Before.
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length bytes)) Cur Writable) as After.
  { intros i Inside. eapply Mem.perm_storebytes_1; [exact Store | exact (Before i Inside)]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes After) as (refreshed & Refresh).
  assert (refreshed = after) as ->; [|exact Refresh]. apply memory_fields_extensional.
  - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Refresh), (Mem.storebytes_mem_contents _ _ _ _ _ Store),
      PMap.gso by congruence. rewrite ProcessPrivateStore.independent_block_updates by congruence.
    now rewrite <- (Mem.storebytes_mem_contents _ _ _ _ _ Same).
  - exact (Mem.storebytes_access _ _ _ _ _ Refresh).
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.

(* Preserve ownership of the complete row array when a single field is
   overwritten. Track the smaller affected interval in the dry memory. *)
Lemma private_bytes_store jm b n ofs data R : 0 <= ofs -> ofs + Zlength data <= n ->
  (memory_block Tsh n (Vptr b Ptrofs.zero) * R)%logic (m_phi jm) ->
  exists after, Mem.storebytes (m_dry jm) b ofs data = Some (m_dry after) /\
    (memory_block Tsh n (Vptr b Ptrofs.zero) * R)%logic (m_phi after).
Proof.
  intros Start End (cell & frame & Joined & Owned & Own). pose proof (Zlength_nonneg data) as Len.
  pose proof (InitialMemoryFrame.full_memory_block_range_perm jm cell b Ptrofs.zero n
    ltac:(exists frame; exact Joined) ltac:(lia) Owned) as Range. rewrite Ptrofs.unsigned_zero in Range.
  assert (Write : Mem.range_perm (m_dry jm) b ofs (ofs + Z.of_nat (length data)) Cur Writable).
  { intros i Inside. eapply Mem.perm_implies; [apply Range; rewrite Zlength_correct in End; lia|constructor]. }
  destruct (Mem.range_perm_storebytes _ _ _ data Write) as (out & Store).
  destruct Owned as [Limit Bytes]. change (Ptrofs.unsigned Ptrofs.zero + n < Ptrofs.modulus) in Limit.
  rewrite Ptrofs.unsigned_zero in Limit,Bytes.
  rewrite memory_block'_eq in Bytes by (rewrite ?Z2Nat.id; lia).
  unfold memory_block'_alt in Bytes. rewrite if_true in Bytes by apply readable_share_top. rewrite Z2Nat.id in Bytes by lia.
  set (P := fun a pos => ~ adr_range (b,0) n (a,pos)).
  assert (Dec : forall a pos, {P a pos} + {~ P a pos}).
  { intros a pos. unfold P. destruct (adr_range_dec (b,0) n (a,pos)); tauto. }
  assert (Same : Mem.unchanged_on P (m_dry jm) out).
  { eapply Mem.storebytes_unchanged_on; [exact Store|]. intros pos Inside Outside. apply Outside.
    split; [reflexivity|]. cbn. rewrite Zlength_correct in End. lia. }
  assert (Full : forall a pos, ~ P a pos -> writable (a,pos) cell).
  { intros a pos Inside. destruct (adr_range_dec (b,0) n (a,pos)) as [[Eq Bounds]|Away]; [|contradiction].
    cbn in Eq,Bounds. subst a. pose proof (VALspec_range_bytes_writable _ _ _ _ writable_share_top Bytes pos
      ltac:(cbn; lia)) as At. unfold adr_add in At. cbn [fst snd] in At. now rewrite Z.add_0_l in At. }
  destruct (unchanged_preserves_private_frame P Dec _ _ _ _ Same
    ltac:(intros; now rewrite (Mem.storebytes_access _ _ _ _ _ Store)) Joined Full)
    as (after & rest & Dry & _ & _ & Join & _ & Kept & Changed).
  exists after. split; [now rewrite Dry|]. exists rest,frame. refine (conj Join (conj _ Own)).
  unfold memory_block. rewrite Ptrofs.unsigned_zero. split; [exact Limit|].
  rewrite memory_block'_eq by (rewrite ?Z2Nat.id; lia). unfold memory_block'_alt.
  rewrite if_true by apply readable_share_top. rewrite Z2Nat.id by lia.
  intros [a pos]. specialize (Bytes (a,pos)). unfold jam in Bytes |- *. simpl in Bytes |- *.
  destruct (adr_range_dec (b,0) n (a,pos)) as [Inside|Outside].
  - destruct Bytes as (old & rd & At). exists (contents_at out (a,pos)),rd.
    rewrite Changed by (intro Away; exact (Away Inside)). unfold inflate_store. rewrite resource_at_make_rmap,At. reflexivity.
  - now rewrite (Kept _ _ Outside).
Qed.

Definition outside_field (b : block) ofs size a z := a <> b \/ z < ofs \/ ofs + size <= z.
Definition print_call b ofs size fmt args k m := Callstate snprintf_fn
  (Vptr b (Ptrofs.repr ofs) :: Vlong (Int64.repr size) :: fmt :: args) k m.
Definition print_done (bytes : list byte) k m := Returnstate (Vint (Int.repr (Zlength bytes))) k m.

Theorem write_site_snprintf points program call run origin view ep fd out n b extent ofs size fmt args k jm bytes R :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  0 <= ofs -> ofs + size <= extent -> extent <= Int.max_signed -> Zlength bytes < size ->
  render (m_dry jm) fmt args bytes -> (memory_block Tsh extent (Vptr b Ptrofs.zero) * R)%logic (m_phi jm) ->
  write_site call origin view ep fd out (print_call b ofs size fmt args k (m_dry jm)) (at_state run n) ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (outside_field b ofs size) (m_dry jm) (m_dry after) /\
    Mem.loadbytes (m_dry after) b ofs (Zlength bytes) = Some (map Byte bytes) /\
    (memory_block Tsh extent (Vptr b Ptrofs.zero) * R)%logic (m_phi after) /\
    write_site call origin view ep fd out (print_done bytes k (m_dry after)) (at_state run j).
Proof.
  intros Exec Fair Apart Sync Start End Limit Fits Render Owned Site.
  pose proof (Zlength_nonneg bytes) as Nonneg.
  assert (Len : Zlength (ConfigLibc.terminated_bytes bytes) = Zlength bytes + 1) by apply ConfigLibc.terminated_size.
  destruct (private_bytes_store jm b extent ofs (ConfigLibc.terminated_bytes bytes) R Start ltac:(lia) Owned)
    as (after & Store & Frame).
  pose proof (private_bytes_sync _ _ _ _ _ _ Sync Apart Store) as Import.
  assert (Reply : format_reply (print_call b ofs size fmt args k (m_dry jm)) (print_done bytes k (m_dry after))).
  { unfold print_call,print_done. apply Snprintf; [rewrite Int64.unsigned_repr by rep_lia; lia|exact Render|lia|].
    rewrite Ptrofs.unsigned_repr by rep_lia. rewrite stored_text_complete; [exact Store|].
    rewrite Int64.unsigned_repr by rep_lia. exact Fits. }
  destruct (write_site_format _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Site Reply Sync Import) as (j & Time & Done).
  exists j,after. refine (conj Time (conj Import (conj _ (conj _ (conj Frame Done))))).
  - eapply Mem.storebytes_unchanged_on; [exact Store|]. unfold outside_field.
    rewrite <- Zlength_correct,Len. intros i Range [Ne|Bounds]; [contradiction|lia].
  - pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Store) as Read.
    rewrite <- Zlength_correct, Len in Read. apply Mem.loadbytes_split in Read as (x & y & X & Y & Eq); try lia.
    unfold ConfigLibc.terminated_bytes in Eq. rewrite map_app in Eq.
    pose proof (Mem.loadbytes_length _ _ _ _ _ X) as Lx.
    assert (L : length (map Byte bytes) = length x) by (rewrite Lx,map_length,Zlength_correct,Nat2Z.id; reflexivity).
    apply (f_equal (firstn (length x))) in Eq. rewrite !List.firstn_app, L, Nat.sub_diag, !firstn_O, !app_nil_r, firstn_all in Eq.
    rewrite <- L, firstn_all in Eq. rewrite Eq. exact X.
Qed.
