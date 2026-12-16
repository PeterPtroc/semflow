From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessLinuxFile ProductionBatchBytes ProductionBatchControl ProductionBatchParts
  ProductionCsvRecord ProductionCsvTable ProductionExecution ProductionFormatInputs ProductionHeaderWrite ProductionRowCall
  ProductionRowParts ProductionWriteSite TraceClight TraceRecordProof TraceRowsCall TraceWriteAll TraceWriteHeaderEntry.
From SemFlow Require ConfigActors ConfigLibc ProductionDiagnostics ProgramLink WritevMemory.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition batch_layout p tasks b text table eb m :=
  text <> b /\ table <> b /\ text <> table /\ text <> eb /\ eb <> b /\
  Mem.valid_block m b /\ Mem.valid_block m text /\ Mem.valid_block m table /\
  Mem.range_perm m b 0 SharedInit.shared_size Cur Freeable /\
  forall addr key, id_source p tasks addr key -> exists id, addr = ptr id /\ id <> text /\ id <> table /\
    id <> eb /\ Mem.valid_block m id /\ 0 < Zlength key.
Lemma layout_keep p tasks b text table eb m m' P : Mem.unchanged_on P m m' ->
  (forall z, P b z) -> batch_layout p tasks b text table eb m -> batch_layout p tasks b text table eb m'.
Proof.
  intros Keep Safe (T & A & D & E & C & B & X & Y & Full & Keys).
  do 5 (split;[assumption|]). do 3 (split;[eapply Mem.valid_block_unchanged_on;[exact Keep|assumption]|]).
  split. { intros z Range. eapply Mem.perm_unchanged_on;[exact Keep|apply Safe|exact (Full z Range)]. }
  intros addr key Source. destruct (Keys _ _ Source) as (id & Eq & W & U & V & Live & Size).
  exists id. do 4 (split;[assumption|]). split;[eapply Mem.valid_block_unchanged_on; eassumption|exact Size].
Qed.
Definition lines_to events r := concat (firstn (Z.to_nat r) (lines events)).
Lemma next_prefix {A} (xs : list A) i x : nth_error xs i = Some x -> firstn (S i) xs = firstn i xs ++ [x].
Proof.
  revert xs. induction i as [|i IH];intros [|a xs] At;cbn in At;try discriminate At.
  - injection At as ->. reflexivity.
  - exact (f_equal (cons a) (IH xs At)).
Qed.
Lemma lines_step events r line : 0 <= r -> nth_error (lines events) (Z.to_nat r) = Some line ->
  lines_to events (r+1) = lines_to events r ++ line.
Proof.
  intros Low At. unfold lines_to. rewrite Z.add_1_r,Z2Nat.inj_succ by lia.
  rewrite (next_prefix _ _ _ At),concat_app. cbn [concat]. now rewrite app_nil_r.
Qed.
Definition batch_state p b cfg actors tasks events n text table eb row r out vs jm F :=
  batch_layout p tasks b text table eb (m_dry jm) /\ csv_image p b cfg actors tasks (m_dry jm) events n /\
  batch_cells text table row vs F (m_phi jm) /\ batch_bytes (m_dry jm) table eb text row vs /\
  Zlength vs = 3*row /\ map ascii_of_byte (out ++ flatten vs) = map ascii_of_byte csv_header_bytes ++ lines_to events r.
Lemma side_inputs p cfg actors tasks ep F table row vs : input_frame p cfg actors tasks ep F ->
  input_frame p cfg actors tasks ep (batch_side table row vs F).
Proof.
  intros Static jm R Own. apply (Static jm (descriptors (ptr table) vs * (part_space table (row+1) * R))%logic).
  eapply WritevMemory.use_derives; [|exact Own]. unfold batch_side. cancel.
Qed.
Lemma batch_inputs p cfg actors tasks ep F text table row vs jm : input_frame p cfg actors tasks ep F ->
  batch_cells text table row vs F (m_phi jm) -> format_inputs p cfg actors tasks (m_dry jm).
Proof.
  intros Static Own. eapply (fun H => proj2 (Static jm (descriptors (ptr table) vs * part_space table row * ProductionFormatPair.text_buffer text)%logic H)).
  eapply WritevMemory.use_derives; [|exact Own]. unfold batch_cells. cancel.
Qed.
Section Run.
Context (points : _) (p : Clight.program) (call : Invocation) (run : ConcreteRun) (Link : ProgramLink.linked = Some p)
  (Exec : execution p (linux points) call run) (Fair : fairly_scheduled p (linux points) call run).
Theorem write_site_control origin view ep fd out st next i :
  write_site call origin view ep fd out st (at_state run i) -> import_shared (Some view) (state_mem st) = Some (state_mem st) ->
  unchanged_c_steps (globalenv p) st next -> exists j, (i <= j)%nat /\ write_site call origin view ep fd out next (at_state run j).
Proof.
  intros Site Sync Path. exact (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Site (unchanged_c_steps_view _ _ _ _ Path Sync)).
Qed.
Theorem fair_batch_row origin view eb eo fd out k head te b r text table row jm F cfg actors tasks events n i vs :
  let ep := Vptr eb eo in let ve := trace_write_env head text table in
  shared_block view = b -> 0 <= row < 32 -> 0 <= r < n -> input_frame p cfg actors tasks ep F ->
  inner_regs te b fd n r row -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  batch_state p b cfg actors tasks events n text table eb row r out vs jm F ->
  write_site call origin view ep fd out (at_trace_batch_test k ve te (m_dry jm)) (at_state run i) ->
  exists j after regs ws, (i < j)%nat /\ inner_regs regs b fd n (r+1) (row+1) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    batch_state p b cfg actors tasks events n text table eb (row+1) (r+1) out ws after F /\
    write_site call origin view ep fd out (at_trace_batch_test k ve regs (m_dry after)) (at_state run j).
Proof.
  intros ep ve Shared Row Range Static Reg Sync (Layout & Csv & Own & Data & Size & Prefix) Site.
  pose proof Layout as (T & A & D & E & C & B & X & Y & Full & Keys).
  pose proof Csv as (_ & Bound & Rows).
  assert (Limit : n <= Int.max_unsigned) by (unfold trace_cap in Bound; rep_lia).
  destruct (Rows _ Range) as (cell & addr & pid & code & result & kind & x & y & key & Cell & Pid & Code & Kind &
    W & Z & Image & Source & Fits & Fits' & Line).
  destruct (Keys _ _ Source) as (id & -> & It & Ia & Ie & Live & Pos).
  set (pre := row_prefix (r+1) code (Znth cell actors) pid). set (post := row_suffix code kind x y result).
  pose proof (enter_row _ k head _ (m_dry jm) _ _ _ _ text table _ Link Reg Range Limit Row) as Path.
  destruct (write_site_control _ _ _ _ _ _ _ _ Site Sync Path) as (t & Time & Call).
  pose proof (batch_take _ _ _ _ _ jm Row Own) as Frame.
  destruct (write_site_row points p call run origin view ep fd out k ve te b r text row table jm (batch_side table row vs F)
    cfg actors tasks cell id pid code result kind x y key t Link Exec Fair Shared T A D (not_eq_sym Ia) B X Y Live
    Row ltac:(lia) Cell Code Pid Kind W Z Fits Fits' Source Image (side_inputs _ _ _ _ _ _ _ _ _ Static) Frame Sync Call)
    as (l & after & L & Import & Keep & Bytes & Own' & Return).
  destruct (increment_batch (globalenv p) k ve _ (m_dry after) _ _ _ _ _ Reg Range Limit Row) as [Reg' Step].
  destruct (write_site_control _ _ _ _ _ _ _ _ Return Import Step) as (j & J & Done).
  pose proof (batch_put _ _ _ _ _ after _ _ _ _ Size Own') as Cells.
  pose proof (proj2 (batch_inputs _ _ _ _ _ _ _ _ _ _ after Static Cells) _ _ Source) as String.
  destruct (row_positive (r+1) code (Znth cell actors) pid kind x y result) as [P Q].
  exists j,after,(next_regs te r row),(vs ++ row_vecs text row (ptr id) pre key post). split; [lia|].
  refine (conj Reg' (conj Import (conj _ Done))).
  refine (conj (layout_keep _ _ _ _ _ _ _ _ _ Keep (fun _ => conj (not_eq_sym A) (or_introl (not_eq_sym T))) Layout) (conj _ (conj Cells (conj _ (conj _ _))))).
  - eapply csv_image_frame;[exact Keep|intro;split;[exact (not_eq_sym A)|left;exact (not_eq_sym T)]|exact Csv].
  - apply batch_bytes_app;[eapply batch_bytes_step;[exact Keep|exact Data]|].
    exact (row_vectors_available _ _ _ _ _ _ _ _ _ D E Ia Ie It Row (conj P Fits) (conj Q Fits') Pos Bytes String).
  - rewrite Zlength_app,Size. change (3*row+3=3*(row+1)). lia.
  - rewrite flatten_row,app_assoc,map_app,Prefix,(lines_step events r _ ltac:(lia) Line), (app_assoc (map ascii_of_byte csv_header_bytes)). reflexivity.
Qed.
End Run.
