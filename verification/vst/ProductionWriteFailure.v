From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessWritev ProductionExecution ProductionStartupFrame ProductionWriteSite
  ProductionWriteRetry TraceClight TraceWriteAll WriteAllEntry WriteAllErrors.
From SemFlow Require ProductionDiagnostics ProductionWaitFrame ProgramLink ProcessPrivateStore WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Section Run.
Context (points : _) (program : Clight.program) (call : Invocation) (run : ConcreteRun)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Fair : fairly_scheduled program (linux points) call run).

Theorem writev_failure_return origin view eb eo fd out caller regs jm R n :
  let ep := Vptr eb eo in let m := m_dry jm in
  let reply v m' := write_site call origin view ep fd out (Returnstate (Vlong v) (writev_cont caller regs) m') (at_state run n) in
  is_call_cont caller -> eb <> shared_block view -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared (Some view) m = Some m -> (errno_bytes eb eo * R)%logic (m_phi jm) ->
  (reply Int64.zero m \/ exists err m', 0 < err <= Int.max_signed /\ err <> 4 /\ Mem.storev Mint32 m ep (int_arg err) = Some m' /\
    import_shared (Some view) m' = Some m' /\ reply Int64.mone m') ->
  exists j after, (n <= j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (fun b _ => b <> eb) m (m_dry after) /\ (errno_bytes eb eo * R)%logic (m_phi after) /\
    (exists err, Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (Vint err)) /\
    write_site call origin view ep fd out (Returnstate (Vint Int.mone) caller (m_dry after)) (at_state run j).
Proof.
  intros ep m reply Caller Private Align Sync Own Outcome.
  assert (Exit : exists j err after, (n <= j)%nat /\ Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some after /\
    import_shared (Some view) after = Some after /\
    write_site call origin view ep fd out (Returnstate (Vint Int.mone) caller after) (at_state run j)).
  { destruct Outcome as [Zero|(err & after & Bounds & Other & Store & Import & Negative)].
    - set (pr := process None ep (Running (Returnstate (Vlong Int64.zero) (writev_cont caller regs) m))).
      pose proof (linked_write_all_zero_reaches_errno_store program (host_of (at_state run n)) (root_pid call) pr caller regs m Linked) as Check.
      destruct (write_site_readonly _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Zero Sync Check) as (t & Time & At).
      destruct (Mem.valid_access_store _ _ _ _ (int_arg 5) (errno_bytes_access _ _ _ _ Align Own)) as [after Store].
      pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Store) as Fresh.
      pose proof (zero_store_path (globalenv program) caller regs _ _ view eb eo Caller Sync Fresh Store) as Path.
      destruct (write_site_path _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ At Path) as (j & Later & Done).
      exists j,5,after. split; [lia|exact (conj Store (conj Fresh Done))].
    - set (pr := process None ep (Running (Returnstate (Vlong Int64.mone) (writev_cont caller regs) after))).
      change (Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg err) = Some after) in Store.
      pose proof (linked_write_all_negative_checks_errno program (host_of (at_state run n)) (root_pid call) pr caller regs after
        (Int.repr err) Linked Caller (Mem.load_store_same _ _ _ _ _ _ Store)) as Check.
      assert (Diff : Int.eq (Int.repr err) (Int.repr 4) = false).
      { apply Int.eq_false. intro Eq. apply Other. apply (f_equal Int.signed) in Eq. rewrite !Int.signed_repr in Eq by rep_lia. exact Eq. }
      unfold write_all_negative_target in Check. rewrite Diff in Check.
      destruct (write_site_readonly _ _ _ _ Linked Exec Fair _ _ _ _ _ _ _ _ Negative Import Check) as (j & Later & Done).
      exists j,err,after. exact (conj Later (conj Store (conj Import Done))). }
  destruct Exit as (j & err & after & Time & Store & Import & Done).
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Own Store) as (final & Dry & Frame).
  exists j,final. rewrite Dry. refine (conj Time (conj Import (conj _ (conj Frame (conj _ Done))))).
  - eapply Mem.store_unchanged_on; [exact Store|]. intros; congruence.
  - exists (Int.repr err). exact (Mem.load_store_same _ _ _ _ _ _ Store).
Qed.
End Run.
