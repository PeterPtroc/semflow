From Coq Require Import Lia List ZArith.
From compcert Require Import Clight Events Integers Maps Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessReadOnly ProcessSequential ProcessWritev ProductionExecution
  ProductionRootKernel ProductionSoloIO ProductionSoloPath WriteAllEntry.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionSingleRoot ProgramLink WaitOracle.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Record write_site call origin view ep fd out st s : Prop := {
  site_attached : attached_root call (host_of s) s;
  site_alone : root_alone call ep st (host_of s);
  site_view : mapping (host_of s) = Some view;
  site_file : written_frame call fd out origin s
}.

Lemma site_framed call origin view ep fd out st s w next t :
  write_site call origin view ep fd out st s -> attached_root call w t -> root_alone call ep next w ->
  attached_resources s t -> mapping w = mapping (host_of s) -> write_site call origin view ep fd out next t.
Proof.
  intros [_ _ Map (File & Disk & Input & Lib & Ledger & Handle & Signal & Sem & Adj & Region)] Here Alone
    (Active & Inp & Output & Library & Resources & Descriptor & Sig & Sems & Undo) Same.
  pose proof (attached_host _ _ _ Here) as Eq. subst w. constructor; try assumption.
  - exact (eq_trans Same Map).
  - unfold written_frame. repeat split; congruence.
Qed.

Section Run.
Context (points : _ ) (program : Clight.program) (call : Invocation) (run : _) (Linked : ProgramLink.linked = Some program)
  (Exec : execution program (linux points) call run) (Fair : fairly_scheduled program (linux points) call run).

Theorem write_site_path origin view ep fd out st next n :
  write_site call origin view ep fd out st (at_state run n) ->
  Smallstep.star ordinary_view_step (globalenv program) (st,Some view) E0 (next,Some view) ->
  exists j, n <= j /\ write_site call origin view ep fd out next (at_state run j).
Proof.
  intros Site Path. pose proof Site as [Here Alone Map File].
  rewrite <- Map in Path.
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Linked Exec Fair Here Alone Path)
    as (j & w & _ & Later & Root & Only & Frame & View & _).
  exists j. exact (conj Later (site_framed _ _ _ _ _ _ _ _ _ _ _ Site Root Only Frame View)).
Qed.

Theorem write_site_readonly origin view ep fd out st next n :
  let w := host_of (at_state run n) in let p := process None ep (Running st) in
  write_site call origin view ep fd out st (at_state run n) ->
  import_shared (Some view) (state_mem st) = Some (state_mem st) ->
  readonly_c_steps (globalenv program) (root_pid call) p w st next ->
  exists j, n <= j /\ write_site call origin view ep fd out next (at_state run j).
Proof.
  intros w p Site Sync Path. pose proof Site as [Here Alone Map File].
  assert (Found : PTree.get (root_pid call) (processes w) = Some p).
  { unfold root_alone in Alone. unfold w. rewrite Alone. apply PTree.gss. }
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path w p (Some view) eq_refl Found eq_refl Map Sync) as Steps.
  destruct (fair_attached_root_follows_c_steps _ _ _ _ _ _ _ _ _ Linked Exec Fair
    (stock_c_steps_are_linux_c_steps _ _ _ _ Steps) Here Alone) as (j & st' & Later & Root & Only & Frame & _).
  exists j. split; [exact Later|]. eapply site_framed; [exact Site|exact Root| |exact Frame|exact (eq_sym Map)].
  eapply root_alone_at; [exact Only|]. apply PTree.gss.
Qed.

Theorem write_site_choice origin view ep fd out caller regs table ofs count m vectors n :
  aliased_paths call = false ->
  write_site call origin view ep fd out (at_write_all_writev caller regs fd (Vptr table ofs) count m) (at_state run n) ->
  import_shared (Some view) m = Some m -> WaitOracle.private_wait_cell (Some view) ep ->
  (1 <= Int.signed count <= 1024)%Z ->
  read_write_vectors m table (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some vectors ->
  exists j, n <= j /\
    (((exists k, 0 < k <= length (List.concat vectors) /\ (Z.of_nat k <= Int64.max_signed)%Z /\
      action_at run j = Some (OutputEvent (root_pid call) (Transferred k)) /\
      write_site call origin view ep fd (out ++ firstn k (List.concat vectors))
        (Returnstate (Vlong (Int64.repr (Z.of_nat k))) (writev_cont caller regs) m) (at_state run (S j))) \/
     (exists m', Mem.storev AST.Mint32 m ep (int_arg 4) = Some m' /\ import_shared (Some view) m' = Some m' /\
      action_at run j = Some (OutputEvent (root_pid call) WritevInterrupted) /\
      write_site call origin view ep fd out (Returnstate (Vlong Int64.mone) (writev_cont caller regs) m') (at_state run (S j)))) \/
     (action_at run j = Some (OutputEvent (root_pid call) (Transferred O)) /\
      write_site call origin view ep fd out (Returnstate (Vlong Int64.zero) (writev_cont caller regs) m) (at_state run (S j))) \/
     (exists err m', (0 < err <= Int.max_signed)%Z /\ err <> 4%Z /\ Mem.storev AST.Mint32 m ep (int_arg err) = Some m' /\
      import_shared (Some view) m' = Some m' /\ action_at run j = Some (OutputEvent (root_pid call) (WritevFailed err)) /\
      write_site call origin view ep fd out (Returnstate (Vlong Int64.mone) (writev_cont caller regs) m') (at_state run (S j)))).
Proof.
  intros Separate [Root Alone Map (Open & Disk & Input & Lib & Ledger & Handle & Signal & Sem & Adj & Region)] Sync Private Range Read.
  destruct (fair_solo_writev _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Root Alone Map Sync Private Separate Open Range Read)
    as (j & result & value & m' & bytes & Later & Action & Effect & Synced & Here & Only & History &
      File & Output & Inp & Library & Resources & Descriptor & Sig & Sems & Undo & Same).
  assert (Site : write_site call origin view ep fd bytes (Returnstate value (writev_cont caller regs) m') (at_state run (S j))).
  { constructor; [exact Here|exact Only|exact (eq_trans Same Map)|]. unfold written_frame. repeat split; congruence. }
  exists j. split; [exact Later|]. destruct Effect as [k Upper Signed|m' Store|err m' Bound Other Store].
  - destruct k as [|k].
    + right. left. rewrite app_nil_r in Site. exact (conj Action Site).
    + left. left. exists (S k). split; [lia|exact (conj Signed (conj Action Site))].
  - left. right. exists m'. exact (conj Store (conj Synced (conj Action Site))).
  - right. right. exists err,m'. exact (conj Bound (conj Other (conj Store (conj Synced (conj Action Site))))).
Qed.

Theorem write_site_reply origin view ep fd out caller regs table ofs count m vectors n :
  ProductionComposition.fault_free run -> aliased_paths call = false ->
  write_site call origin view ep fd out (at_write_all_writev caller regs fd (Vptr table ofs) count m) (at_state run n) ->
  import_shared (Some view) m = Some m -> WaitOracle.private_wait_cell (Some view) ep ->
  (1 <= Int.signed count <= 1024)%Z ->
  read_write_vectors m table (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some vectors ->
  exists j, n <= j /\
    ((exists k, 0 < k <= length (List.concat vectors) /\ (Z.of_nat k <= Int64.max_signed)%Z /\
      action_at run j = Some (OutputEvent (root_pid call) (Transferred k)) /\
      write_site call origin view ep fd (out ++ firstn k (List.concat vectors))
        (Returnstate (Vlong (Int64.repr (Z.of_nat k))) (writev_cont caller regs) m) (at_state run (S j))) \/
     (exists m', Mem.storev AST.Mint32 m ep (int_arg 4) = Some m' /\ import_shared (Some view) m' = Some m' /\
      action_at run j = Some (OutputEvent (root_pid call) WritevInterrupted) /\
      write_site call origin view ep fd out (Returnstate (Vlong Int64.mone) (writev_cont caller regs) m') (at_state run (S j)))).
Proof.
  intros Healthy Separate Site Sync Private Range Read.
  destruct (write_site_choice _ _ _ _ _ _ _ _ _ _ _ _ _ Separate Site Sync Private Range Read)
    as (j & Later & [Result|[(Action & _)|(err & after & _ & _ & _ & _ & Action & _)]]).
  - exists j. exact (conj Later Result).
  - exfalso. apply Healthy. eexists j,_. exact (conj Action I).
  - exfalso. apply Healthy. eexists j,_. exact (conj Action I).
Qed.
End Run.
