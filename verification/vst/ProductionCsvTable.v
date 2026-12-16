From Coq Require Import Lia List ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProductionCsvLine ProductionCsvRecord ProductionDenseRows ProductionExecution
  ProductionFairCollection ProductionLoggedRow ProductionRecordImage ProductionResultWord ProductionRowCount
  ProductionTraceBudget ProductionWorkerDispatch ProductionWorkerLog.
From SemFlow Require ConfigActors Input Observation TraceRecordProof.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.

Definition lines events := map row_bytes (Observation.csv_rows 1 events).
Definition csv_image program b cfg actors tasks m events count :=
  count = Z.of_nat (length (lines events)) /\ 0 <= count <= TraceRecordProof.trace_cap /\
  forall r, 0 <= r < count ->
  exists cell id pid code result kind x y key,
    let pre := row_prefix (r+1) code (Znth cell actors) pid in let post := row_suffix code kind x y result in
    0 <= cell < Zlength actors /\ 0 < pid <= Int.max_signed /\ 0 <= code <= 5 /\ 0 <= kind <= 255 /\
    0 <= x <= 32 /\ 0 <= y <= 32 /\
    image_at m b r (actor_at cfg cell) id (Int.repr pid) code result kind x y /\ id_source program tasks id key /\
    Zlength pre < 96 /\ Zlength post < 48 /\
    nth_error (lines events) (Z.to_nat r) = Some (map ascii_of_byte (pre ++ key ++ post)).

Theorem table_csv_image program call run conf records c start finish n sid actors tasks ids b cfg view events count bytes raw m :
  launched program call run conf records c start finish n sid actors tasks ids ->
  Input.valid_input (input_image call) conf records -> Observation.normal_timeline conf records events ->
  row_table program conf b cfg actors tasks ids view count events ->
  view = Some (shared_view b bytes) -> import_shared view raw = Some m ->
  csv_image program b cfg actors tasks m events count.
Proof.
  intros Launch Valid Normal (Count & Table) Map Import. rewrite Map in Import.
  pose proof (credit_bound _ _ _ Valid) as Cap. rewrite <- (normal_row_count _ _ _ _ Valid Normal), <- Count in Cap.
  split; [unfold lines; now rewrite map_length, csv_count|]. split; [lia|].
  intros r Index. destruct (nth_error (visible_rows events) (Z.to_nat r)) as [e|] eqn:At.
  2: { apply nth_error_None in At. lia. }
  specialize (Table _ _ At). rewrite Z2Nat.id, Z.add_0_l in Table by lia.
  destruct Table as (child & cell & id & x & y & Range & Pos & Who & Pid & Limit & Enc & Shared).
  rewrite (assigned_cell _ _ _ _ _ _ _ _ _ _ _ _ _ Launch _ _ Range Pos) in Who.
  pose proof (nth_error_In _ _ At) as Member. unfold visible_rows in Member. apply filter_In in Member.
  pose proof (normal_result_word _ _ _ _ _ Valid Normal (proj1 Member)) as Word.
  destruct (record_pieces _ _ _ _ _ (S (Z.to_nat r)) _ _ _ Who Word Enc) as (key & Source & Pieces).
  pose proof (indexed_line _ _ _ _ _ _ At Pieces) as Content.
  rewrite Pid, Nat2Z.inj_succ, Z2Nat.id in Content by lia.
  destruct Enc as (_ & (X & Y & _) & _ & Code & Kind).
  exists cell,id,(Z.pos child),(log_code (Observation.event e)),(log_value (Observation.event e)),
    (log_kind (Znth cell actors) (Observation.event e)),x,y,key. cbn zeta.
  refine (conj Range (conj _ (conj Code (conj Kind (conj X (conj Y (conj (Shared _ _ _ Map Import)
    (conj Source (conj _ (conj (suffix_limit _ _ _ _ _ X Y) _)))))))))).
  - lia.
  - apply prefix_limit; [unfold TraceRecordProof.trace_cap in Cap; change Int.max_unsigned with 4294967295; lia|exact Code|lia].
  - rewrite Z.add_1_r. exact Content.
Qed.
