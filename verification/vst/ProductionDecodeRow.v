From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionCountWord ProductionExecution ProductionLoggedRow
  ProductionRecordImage ProductionTimedFrame TraceRecordProof.
From SemFlow Require Input Observation SharedInit.
Local Open Scope Z_scope.

(* The monitor reads the final slot of the post-step mapping. The slot
   index comes from the count word in that same image. *)
Definition row_field bytes i ch ofs :=
  decode_val ch (field_bytes bytes (row_offset i + ofs) (size_chunk ch)).
Definition unsigned v := match v with Vint x => Int.unsigned x | _ => 0 end.
Definition signed v := match v with Vint x => Int.signed x | _ => 0 end.
Definition row_op code job result x y := match (code : Z) with
  | 0 => Observation.RequestPut job | 1 => Observation.Enqueue job (Z.to_nat x) (Z.to_nat y)
  | 2 => Observation.RequestGet | 3 => Observation.Dequeue job (Z.to_nat x) (Z.to_nat y)
  | 4 => Observation.Result job result | _ => Observation.Reaped 0 end.
Definition decode_row (key : val -> Input.ActorKey) (task : val -> val -> Input.Task) now w :=
  match mapping w with
  | None => nil
  | Some view =>
    let read := row_field (shared_bytes view) (Z.of_nat (view_count (Some view)) - 1) in
    let actor := read Mptr 0 in let id := read Mptr 8 in
    let op := row_op (unsigned (read Mint32 20)) (task actor id) (signed (read Mint32 24))
      (unsigned (read Mint8unsigned 29)) (unsigned (read Mint8unsigned 30)) in
    Observation.stamp (key actor) (unsigned (read Mint32 16)) now op :: nil
  end.

Lemma row_field_loaded m b bytes i ch ofs v : Mem.loadbytes m b 0 18328 = Some bytes ->
  0 <= i < trace_cap -> 0 <= ofs -> ofs + size_chunk ch <= 32 ->
  Mem.load ch m b (row_offset i + ofs) = Some v -> row_field bytes i ch ofs = v.
Proof.
  intros Image Space Lo Hi Load. destruct (Mem.load_loadbytes _ _ _ _ _ Load) as (data & Read & ->).
  unfold trace_cap in Space. pose proof (size_chunk_pos ch).
  rewrite (field_bytes_loaded _ _ _ _ (row_offset i + ofs) (size_chunk ch) Image ltac:(unfold row_offset; lia) ltac:(lia)
    ltac:(unfold row_offset; lia)) in Read. injection Read as <-. reflexivity.
Qed.

Definition matches_job op job := match op with
  | Observation.RequestPut j | Observation.Enqueue j _ _ | Observation.Dequeue j _ _ | Observation.Result j _ => job = j
  | _ => True end.
Definition result_range op := match op with
  | Observation.Result _ v => Int.min_signed <= v <= Int.max_signed | _ => True end.

Lemma row_op_encoded op job x y : 0 <= log_code op -> log_counts op x y ->
  (match op with Observation.Reaped status => status = 0 | _ => True end) ->
  matches_job op job -> result_range op ->
  row_op (log_code op) job (Int.signed (log_value op)) x y = op.
Proof.
  destruct op; cbn [log_code log_counts matches_job result_range log_value row_op];
    intros Pos (_ & _ & Counts) Status Match Fit; try lia; try reflexivity;
    try rewrite Int.signed_repr by exact Fit; intuition congruence.
Qed.

Theorem published_decode program conf tasks a op id x y b i actor child key task now s :
  attached_backing s b SharedInit.shared_size -> Z.pos child <= Int.max_signed ->
  encoded program conf tasks a op id x y -> result_range op -> matches_job op (task actor id) ->
  published_image (host_of s) b i actor id (Int.repr (Z.pos child)) (log_code op) (log_value op) (log_kind a op) x y ->
  decode_row key task now (host_of s) = Observation.stamp (key actor) (Z.pos child) now op :: nil.
Proof.
  intros (_ & (bytes & Map & Size) & _) Fit (_ & Counts & Status & Code & _) Range Job
    (Space & data & m & View & Sync & Loads).
  rewrite Map in View. injection View as <-. change (Z.of_nat (length bytes) = 18328) in Size.
  destruct (Loads _ _ Sync) as (Count & A & D & P & E & R & _ & X & Y).
  pose proof (imported_view_is_current _ _ _ Sync) as Image.
  change (Mem.loadbytes m b 0 (Z.of_nat (length bytes)) = Some bytes) in Image. rewrite Size in Image.
  pose proof (row_field_loaded m b bytes i) as Raw.
  assert (Read := fun ch ofs v => Raw ch ofs v Image Space).
  unfold decode_row. rewrite Map, (count_imported _ _ _ _ (i+1) Sync ltac:(lia) Count
    ltac:(unfold trace_cap in Space; change (0 <= i+1 <= 4294967295); lia)), Z2Nat.id by (unfold trace_cap in Space; lia).
  replace (i+1-1) with i by lia. cbn [shared_bytes].
  rewrite (Read Mptr 0 _ ltac:(lia) ltac:(change (0+8<=32); lia) A),
    (Read Mptr 8 _ ltac:(lia) ltac:(change (8+8<=32); lia) D),
    (Read Mint32 16 _ ltac:(lia) ltac:(change (16+4<=32); lia) P),
    (Read Mint32 20 _ ltac:(lia) ltac:(change (20+4<=32); lia) E),
    (Read Mint32 24 _ ltac:(lia) ltac:(change (24+4<=32); lia) R),
    (Read Mint8unsigned 29 _ ltac:(lia) ltac:(change (29+1<=32); lia) X),
    (Read Mint8unsigned 30 _ ltac:(lia) ltac:(change (30+1<=32); lia) Y).
  cbn [unsigned signed vint]. destruct Counts as (U & V & Rest).
  rewrite !Int.unsigned_repr by (change (Z.pos child <= 2147483647) in Fit; change Int.max_unsigned with 4294967295; lia).
  rewrite (row_op_encoded _ _ _ _ (proj1 Code) (conj U (conj V Rest)) Status Job Range). reflexivity.
Qed.
