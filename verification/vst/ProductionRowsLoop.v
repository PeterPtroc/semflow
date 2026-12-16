From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProductionBatchBytes ProductionBatchControl ProductionBatchEnd ProductionBatchParts
  ProductionBatchRow ProductionBatchLoop ProductionCsvTable ProductionExecution ProductionFormatPair ProductionHeaderWrite ProductionRowCall
  ProductionStartupFrame ProductionWriteAll ProductionWriteRetry ProductionWriteSite TraceClight TraceRecordProof TraceRowsCall
  TraceWriteAll TraceWriteHeaderEntry WriteAllEntry.
From SemFlow Require MainCleanupTrace ProductionComposition ProductionDiagnostics ProgramLink WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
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
Theorem fair_next_batch i jm te r out : 0 <= r < n -> outer_regs te b fd n r ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> row_state p b cfg actors tasks events n text table eb r out jm G ->
  write_site call origin view ep fd out (at_outer k ve te (m_dry jm)) (at_state run i) ->
  exists j after regs r' out', (i < j)%nat /\ r < r' <= n /\ outer_regs regs b fd n r' /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    row_state p b cfg actors tasks events n text table eb r' out' after G /\
    write_site call origin view ep fd out' (at_outer k ve regs (m_dry after)) (at_state run j).
Proof.
  intros Range Reg Sync State Site. pose proof State as (_ & (_ & Bound & _) & _).
  assert (Limit : n <= Int.max_unsigned) by (unfold trace_cap in Bound; rep_lia).
  destruct (enter_batch (globalenv p) k ve te (m_dry jm) b fd n r Reg Range Limit) as (le & Init & Path).
  destruct (write_site_control _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Site Sync Path) as (t & T & Begin).
  set (steps := Z.to_nat (Z.min (n-r) 32)).
  assert (Count : Z.of_nat steps = Z.min (n-r) 32) by (unfold steps;rewrite Z2Nat.id by lia;reflexivity).
  destruct (fair_batch_loop points p call run Link Exec Allowed origin view eb eo fd k head b text table cfg actors tasks events
    n F Shared Static out steps t jm le 0 r [] ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Init Sync
    (start_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ State) Begin) as (l & mid & regs & vs & L & Regs & A & Frame & End).
  destruct (fair_batch_flush points p call run Link Exec Allowed Healthy Separate origin view eb eo fd k head b text table cfg
    actors tasks events n F Shared l mid regs (0+Z.of_nat steps) (r+Z.of_nat steps) vs out ltac:(lia) ltac:(lia) Regs A Frame End)
    as (j & after & te' & J & Post).
  exists j,after,te',(r+Z.of_nat steps),(out ++ flatten vs). split; [lia|]. split;[lia|exact Post].
Qed.
Theorem fair_all_rows (fuel : nat) : forall i jm te r out, 0 <= r <= n -> n-r <= Z.of_nat fuel -> outer_regs te b fd n r ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> row_state p b cfg actors tasks events n text table eb r out jm G ->
  write_site call origin view ep fd out (at_outer k ve te (m_dry jm)) (at_state run i) ->
  exists j after regs bytes, (i <= j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    row_state p b cfg actors tasks events n text table eb n bytes after G /\
    write_site call origin view ep fd bytes (State MainCleanupTrace.trace_write_func (Sreturn (Some (Econst_int Int.zero tint)))
      k ve regs (m_dry after)) (at_state run j).
Proof.
  induction fuel as [|fuel IH]; intros i jm te r out Range N Reg Sync State Site.
  all: destruct (Z.eq_dec r n) as [->|Ne].
  all: try solve [exfalso;lia].
  1,2: destruct (write_site_control _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Site Sync
    (outer_done (globalenv p) k ve te (m_dry jm) b fd n Reg)) as (j & J & Done);
    exists j,jm,te,out; exact (conj J (conj Sync (conj State Done))).
  destruct (fair_next_batch i jm te r out ltac:(lia) Reg Sync State Site)
    as (l & mid & le & r' & written & L & More & Next & A & Frame & Ready).
  destruct (IH l mid le r' written ltac:(lia) ltac:(lia) Next A Frame Ready) as (j & after & regs & bytes & J & End).
  exists j,after,regs,bytes. split;[lia|exact End].
Qed.
End Run.
Lemma rows_file events n out : n = Z.of_nat (length (lines events)) ->
  map ascii_of_byte out = map ascii_of_byte csv_header_bytes ++ lines_to events n ->
  map ascii_of_byte out = csv_bytes (Observation.csv_rows 1 events).
Proof.
  intros -> ->. unfold lines_to. rewrite Nat2Z.id,firstn_all. reflexivity.
Qed.
