From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto nested_loadstore loadstore_field_at.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values Memdata.
From SemFlow Require Import ProcessCore ProductionExecution ProductionPoolPath ProductionTraceRecord
  ProductionTraceRelease TraceClight TraceRecordProof.
From SemFlow Require ScalarStore WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition row_offset i := 792 + 32 * i.

(* The same projection works for all eight members of the published row. *)
Lemma recorded_field jm b i R (contents : reptype t_record) path ofs ch (v : val) :
  (data_at Tsh t_record contents (record_address (ptr b) i) * R)%logic (m_phi jm) ->
  legal_nested_field t_record path -> nested_field_offset t_record path = ofs ->
  0 <= row_offset i + ofs <= Ptrofs.max_unsigned -> access_mode (nested_field_type t_record path) = By_value ch ->
  type_is_volatile (nested_field_type t_record path) = false ->
  JMeq (proj_reptype t_record path contents) v -> v <> Vundef -> Mem.load ch (m_dry jm) b (row_offset i + ofs) = Some v.
Proof.
  intros Owned Legal Offset Bounds Mode Volatile Repr Defined.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (Address : record_address (ptr b) i = Vptr b (Ptrofs.repr (row_offset i))).
  { unfold record_address, field_address in Fit |- *.
    destruct (field_compatible_dec _ _ _); [|exfalso; exact (proj1 Fit)].
    change (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (row_offset i))) = Vptr b (Ptrofs.repr (row_offset i))). now rewrite Ptrofs.add_zero_l. }
  rewrite Address in Fit, Owned. set (p := Vptr b (Ptrofs.repr (row_offset i))) in *.
  assert (Compatible : field_compatible t_record path p) by (unfold field_compatible in *; tauto).
  destruct (nested_field_ramif_load Tsh t_record nil path contents v p
    ltac:(now rewrite app_nil_r) Repr) as (field & Value & Focus).
  revert Focus Value. revert field. rewrite app_nil_r. intros field Focus Value.
  rewrite (field_at_data_at Tsh t_record path field p), field_compatible_field_address, Offset in Focus by exact Compatible.
  assert (Cell : (data_at Tsh (nested_field_type t_record path) field (offset_val ofs p) * (TT * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. rewrite <- VST.msl.seplog.sepcon_assoc.
    apply VST.msl.seplog.sepcon_derives; [exact Focus|apply VST.msl.seplog.derives_refl]. }
  pose proof (ScalarStore.load_owned_scalar jm _ _ _ _ _ _ Mode Volatile
    ltac:(eapply access_mode_by_value'; exact Mode) (JMeq_sym Value) Defined Cell) as Read.
  unfold p in Read. cbn [offset_val Mem.loadv] in Read. now rewrite ptrofs_add_repr, Ptrofs.unsigned_repr in Read by exact Bounds.
Qed.

Definition image_at m b i actor id pid ev result kind na nb :=
  let load ch ofs := Mem.load ch m b (row_offset i + ofs) in
  load Mptr 0 = Some actor /\ load Mptr 8 = Some id /\ load Mint32 16 = Some (Vint pid) /\
  load Mint32 20 = Some (vint ev) /\ load Mint32 24 = Some (Vint result) /\
  load Mint8unsigned 28 = Some (vint kind) /\ load Mint8unsigned 29 = Some (vint na) /\ load Mint8unsigned 30 = Some (vint nb).

Lemma recorded_image jm b i actor id pid ev result kind na nb :
  0 <= i < trace_cap -> actor <> Vundef -> id <> Vundef ->
  (trace_count (ptr b) (i+1) * (record_slot (ptr b) i actor id pid ev result kind na nb * TT))%logic (m_phi jm) ->
  image_at (m_dry jm) b i actor id pid ev result kind na nb.
Proof.
  intros Space A D Own. unfold trace_cap in Space.
  rewrite VST.msl.seplog.sepcon_comm, VST.msl.seplog.sepcon_assoc in Own. unfold record_slot in Own.
  unfold image_at. repeat split.
  all: match goal with |- Mem.load _ _ _ (_ + ?z) = _ =>
    let field := match z with 0 => constr:(_actor) | 8 => constr:(_id) | 16 => constr:(_pid) |
      20 => constr:(_event) | 24 => constr:(_value) | 28 => constr:(_kind) | 29 => constr:(_na) | 30 => constr:(_nb) end in
    eapply recorded_field with (path := [StructField field]);
      [exact Own|vm_compute; intuition congruence|reflexivity|unfold row_offset; rep_lia|
       reflexivity|reflexivity|solve_load_rule_evaluation|first [assumption|discriminate]] end.
Qed.

Lemma image_import b bytes raw m base peer i actor id pid ev result kind na nb :
  import_shared (Some (shared_view b bytes)) raw = Some m -> import_shared (Some (shared_view b bytes)) base = Some peer ->
  0 <= i -> row_offset i + 32 <= Z.of_nat (length bytes) -> image_at m b i actor id pid ev result kind na nb ->
  image_at peer b i actor id pid ev result kind na nb.
Proof.
  intros Here There Nonnegative Limit (A & D & P & E & R & K & Na & Nb).
  unfold image_at. unfold row_offset in *. repeat split. all: eapply peer_load; [exact Here|exact There|lia|simpl; lia|assumption].
Qed.

Definition published_image w b i actor id pid ev result kind na nb :=
  0 <= i < trace_cap /\ exists bytes m,
    mapping w = Some (shared_view b bytes) /\ import_shared (Some (shared_view b bytes)) m = Some m /\
    forall raw peer, import_shared (Some (shared_view b bytes)) raw = Some peer ->
      Mem.load Mint32 peer b 788 = Some (vint (i+1)) /\ image_at peer b i actor id pid ev result kind na nb.

Theorem publication_image run event owner b i jm actor id pid ev result kind na nb :
  0 <= i < trace_cap -> actor <> Vundef -> id <> Vundef ->
  trace_publication run event owner b i jm -> row_write run event owner b i actor id jm ->
  (trace_count (ptr b) (i+1) * (record_slot (ptr b) i actor id pid ev result kind na nb * TT))%logic (m_phi jm) ->
  published_image (host_of (at_state run (S event))) b i actor id pid ev result kind na nb.
Proof.
  intros Space A D (_ & _ & _ & _ & view & Map & _ & _ & Published)
    (t & base & bytes & synced & next & _ & _ & _ & _ & Room & _ & After & Len & Import) Owned.
  rewrite After in Map. injection Map as <-. split; [exact Space|]. exists next, (m_dry jm).
  split; [exact After|]. split; [exact Import|]. intros raw peer Read. split; [exact (proj1 (Published _ _ Read))|].
  eapply image_import; [exact Import|exact Read|lia|rewrite Len; change (792+i*32+32 <= Z.of_nat (length bytes)) in Room; unfold row_offset; lia|].
  exact (recorded_image _ _ _ _ _ _ _ _ _ _ _ Space A D Owned).
Qed.

Theorem published_unique w b i a d p e r k x y j a' d' p' e' r' k' x' y' :
  published_image w b i a d p e r k x y -> published_image w b j a' d' p' e' r' k' x' y' ->
  i = j /\ a = a' /\ d = d' /\ p = p' /\ r = r' /\ vint e = vint e' /\ vint k = vint k' /\ vint x = vint x' /\ vint y = vint y'.
Proof.
  intros (I & bytes & m & Map & Import & First) (J & other & raw & Next & _ & Second).
  rewrite Map in Next. injection Next as <-.
  destruct (First _ _ Import) as (Count & A & D & P & E & R & K & X & Y).
  destruct (Second _ _ Import) as (Count' & A' & D' & P' & E' & R' & K' & X' & Y').
  rewrite Count in Count'. injection Count' as Eq. change (Int.unsigned (Int.repr (i+1)) = Int.unsigned (Int.repr (j+1))) in Eq.
  unfold trace_cap in I, J. rewrite !Int.unsigned_repr in Eq by rep_lia. assert (i = j) by lia. subst j.
  repeat split; congruence.
Qed.
