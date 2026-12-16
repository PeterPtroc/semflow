From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProductionBatchBytes ProductionBatchControl ProductionBatchEnd ProductionBatchParts
  ProductionBatchRow ProductionCsvTable ProductionExecution ProductionFormatPair ProductionHeaderWrite ProductionRowCall
  ProductionStartupFrame ProductionWriteAll ProductionWriteRetry ProductionWriteSite TraceClight TraceRecordProof TraceRowsCall
  TraceWriteAll TraceWriteHeaderEntry WriteAllEntry.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition row_state p b cfg actors tasks events n text table eb r out jm F :=
  batch_layout p tasks b text table eb (m_dry jm) /\ csv_image p b cfg actors tasks (m_dry jm) events n /\
  (trace_rows_at text table * F)%logic (m_phi jm) /\
  map ascii_of_byte out = map ascii_of_byte csv_header_bytes ++ lines_to events r.
Lemma start_rows p b cfg actors tasks events n text table eb r out jm F :
  row_state p b cfg actors tasks events n text table eb r out jm F ->
  batch_state p b cfg actors tasks events n text table eb 0 r out [] jm F.
Proof.
  intros (Layout & Csv & Own & Prefix). refine (conj Layout (conj Csv (conj _ (conj _ (conj eq_refl _))))).
  - rewrite part_space_start in Own. eapply WritevMemory.use_derives;[|exact Own]. unfold batch_cells. cbn [descriptors]. cancel.
  - split;[constructor|intros p' In;contradiction].
  - unfold flatten. cbn [map concat]. now rewrite app_nil_r.
Qed.
Section Run.
Context (points : _) (p : Clight.program) (call : Invocation) (run : ConcreteRun) (Link : ProgramLink.linked = Some p)
  (Exec : execution p (linux points) call run) (Allowed : allowed_schedule p (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Separate : aliased_paths call = false).
Context (origin : ProductionState) (view : SharedView) (eb : block) (eo : ptrofs) (fd : int) (k : cont)
  (head b text table cfg : block) (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry)
  (events : list Observation.Point) (n : Z) (F : mpred).
Local Notation ep := (Vptr eb eo).
Local Notation ve := (trace_write_env head text table).
Local Notation G := (errno_bytes eb eo * F)%logic.
Context (Shared : shared_block view = b) (Static : input_frame p cfg actors tasks ep G).
Theorem fair_batch_loop out (steps : nat) : forall i jm te row r vs,
  0 <= row -> 0 <= r -> r + Z.of_nat steps <= n -> row + Z.of_nat steps <= 32 ->
  inner_regs te b fd n r row -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  batch_state p b cfg actors tasks events n text table eb row r out vs jm G ->
  write_site call origin view ep fd out (at_trace_batch_test k ve te (m_dry jm)) (at_state run i) ->
  exists j after regs ws, (i + steps <= j)%nat /\ inner_regs regs b fd n (r + Z.of_nat steps) (row + Z.of_nat steps) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    batch_state p b cfg actors tasks events n text table eb (row + Z.of_nat steps) (r + Z.of_nat steps) out ws after G /\
    write_site call origin view ep fd out (at_trace_batch_test k ve regs (m_dry after)) (at_state run j).
Proof.
  induction steps as [|steps IH];intros i jm te row r vs Row R Total Cap Reg Sync State Site.
  - rewrite Nat2Z.inj_0,!Z.add_0_r. exists i,jm,te,vs. split;[lia|exact (conj Reg (conj Sync (conj State Site)))].
  - rewrite Nat2Z.inj_succ in Total,Cap |- *.
    destruct (fair_batch_row points p call run Link Exec (proj1 Allowed) origin view eb eo fd out k head te b r text table row jm G
      cfg actors tasks events n i vs Shared ltac:(lia) ltac:(lia) Static Reg Sync State Site)
      as (t & mid & le & xs & Time & Next & A & Frame & Ready).
    destruct (IH t mid le (row+1) (r+1) xs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Next A Frame Ready)
      as (j & after & regs & ws & J & End).
    exists j,after,regs,ws. split; [lia|]. replace (row+Z.succ (Z.of_nat steps)) with (row+1+Z.of_nat steps) by lia.
    replace (r+Z.succ (Z.of_nat steps)) with (r+1+Z.of_nat steps) by lia. exact End.
Qed.
Theorem fair_batch_flush i jm te row r vs out : 0 < row <= 32 -> row = 32 \/ r = n ->
  inner_regs te b fd n r row -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  batch_state p b cfg actors tasks events n text table eb row r out vs jm G ->
  write_site call origin view ep fd out (at_trace_batch_test k ve te (m_dry jm)) (at_state run i) ->
  exists j after regs, (i < j)%nat /\ outer_regs regs b fd n r /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    row_state p b cfg actors tasks events n text table eb r (out ++ flatten vs) after G /\
    write_site call origin view ep fd (out ++ flatten vs) (at_outer k ve regs (m_dry after)) (at_state run j).
Proof.
  intros Row Stop Reg Sync (Layout & Csv & Own & Data & Size & Prefix) Site.
  pose proof Layout as (T & A & D & E & C & Rest).
  pose proof (stop_batch (globalenv p) k ve te (m_dry jm) b fd n r row Reg ltac:(lia) Stop) as End.
  destruct (write_site_control _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Site Sync End) as (t & Time & Ready).
  pose proof (batch_write_call p k head te (m_dry jm) b fd n r row text table Link Reg ltac:(lia)) as Path.
  rewrite <- Size in Path.
  destruct (write_site_control _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Ready Sync Path) as (l & L & Call).
  set (R := (part_space table row * (text_buffer text * F))%logic).
  assert (Frame : (descriptors (ptr table) vs * (errno_bytes eb eo * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold batch_cells,R. cancel. }
  destruct (fair_write_all points p call run Link Exec Allowed Healthy Separate origin view eb eo fd
    (batch_return k ve te) table Ptrofs.zero vs jm R l out I ltac:(congruence) ltac:(congruence) Sync ltac:(lia)
    (proj1 Data) (batch_images _ _ _ _ _ _ Data) Frame Call)
    as (q & after & Q & A' & Keep & (final & Payload & Resources) & Done).
  destruct (batch_written (globalenv p) k ve te (m_dry after) b fd n r row Reg) as (regs & Next & Return).
  destruct (write_site_control _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Done A' Return) as (j & J & Result).
  exists j,after,regs. split; [lia|]. refine (conj Next (conj A' (conj _ Result))).
  refine (conj (layout_keep _ _ _ _ _ _ _ _ _ Keep (fun _ => conj (not_eq_sym A) (not_eq_sym C)) Layout) (conj _ (conj _ Prefix))).
  - eapply csv_image_frame; [exact Keep|intro;split;congruence|exact Csv].
  - apply (f_equal (@Zlength TraceWriteAll.Payload)) in Payload. rewrite !Zlength_map in Payload.
    apply batch_close with (row := row) (vs := final);[lia|lia|].
    eapply WritevMemory.use_derives; [|exact Resources]. unfold batch_cells,R. cancel.
Qed.
End Run.
