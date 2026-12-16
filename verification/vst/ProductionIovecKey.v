From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionFormat ProductionFormatBranch
  ProductionFormatGuard ProductionFormatPrefix ProductionFormatSchedule ProductionIovecBuild ProductionIovecPath
  ProductionRecordImage ProductionWriteSite TraceCall TraceClight TraceFormatEntry TraceRecordProof TraceWriteAll.
From SemFlow Require ClightLocal ConfigLibc ProductionDiagnostics ProductionMainSignal ProgramLink TraceRecordWrite TraceRowsCall.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Local Notation linux := ProductionDiagnostics.linux_integration.
Definition key_stmt := first_stmt (second_stmt vector_code).
Definition len_expr := Etempvar _t'11 tulong.
Definition strlen_regs te (addr : val) := PTree.set _t'12 addr (PTree.set _t'13 addr te).
Definition strlen_cont k ve te addr := Kcall (Some _t'11) fn ve (strlen_regs te addr)
  (end_code ___compound__1 1 len_expr k).
Definition key_regs te addr len := PTree.set _t'11 (Vlong len) (strlen_regs te addr).
Definition key_load := field_expr _record _TraceRecord _id (tptr tuchar).
Definition strlen_expr := Evar (trace_rename _strlen) (Tfunction [tptr tuchar] tulong cc_default).
Definition strlen_code := Ssequence (Sset _t'12 key_load) (Scall (Some _t'11) strlen_expr [Etempvar _t'12 (tptr tuchar)]).
Definition key_base := Ecast (Etempvar _t'13 (tptr tuchar)) (tptr tvoid).

Lemma key_path p view k u v s te b r table row id ofs jm R :
  let addr := Vptr id ofs in let ve := format_env u v s in
  ProgramLink.linked = Some p -> v <> shared_block view -> v <> b -> 0 <= r < trace_cap ->
  te ! _record = Some (TraceRecordWrite.slot_ptr b r) -> Mem.load Mptr (m_dry jm) b (row_offset r+8) = Some addr ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> fresh_pair v table row 1 R (m_phi jm) ->
  exists mid, view_path (globalenv p) view (State fn key_stmt k ve te (m_dry jm))
    (Callstate strlen_fn [addr] (strlen_cont k ve te addr) (m_dry mid)) /\
    import_shared (Some view) (m_dry mid) = Some (m_dry mid) /\ Mem.store Mptr (m_dry jm) v 0 addr = Some (m_dry mid) /\
    partial_pair v table row 1 addr R (m_phi mid).
Proof.
  intros addr ve Link Private Apart Range Rec Read Sync Own.
  pose proof TraceRecordWrite.linked_layout as Layout. rewrite Link in Layout.
  pose proof format_symbols as Symbols. rewrite Link in Symbols. destruct Symbols as (_ & Len & _).
  set (regs := PTree.set _t'13 addr te).
  assert (Expr : @Clight.eval_expr (globalenv p) ve regs (m_dry jm) key_base addr).
  { eapply eval_Ecast with (v1 := addr); [apply eval_Etempvar,PTree.gss|reflexivity]. }
  destruct (begin_pair p view (Kseq strlen_code (end_code ___compound__1 1 len_expr k)) ve regs ___compound__1 v table row 1
    addr key_base jm R Link eq_refl Private Sync I Expr eq_refl Own) as (mid & First & Import & Base & Partial).
  assert (Read' : Mem.load Mptr (m_dry mid) b (row_offset r+8) = Some addr).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Base) by (left;congruence). exact Read. }
  destruct (ProductionMainSignal.linked_function_value p ve (strlen_regs te addr) (m_dry mid) (trace_rename _strlen)
    [tptr tuchar] tulong cc_default _ eq_refl Len) as (f & Func & Find).
  exists mid. split; [|exact (conj Import (conj Base Partial))].
  do 4 view_seq Sync.
  eapply view_next; [exact Sync|eapply ClightLocal.step_set with (v := addr)|exact Sync|].
  { eapply record_get with (z := 8) (ch := Mptr); [exact Layout|cbn [TraceRecordWrite.trace_members In];tauto|exact Rec|exact Range|lia|reflexivity|exact Read]. }
  view_skip Sync. eapply view_then; [exact First|]. view_skip Import. view_seq Import.
  eapply view_next; [exact Import|eapply ClightLocal.step_set with (v := addr)|exact Import|].
  { eapply record_get with (z := 8) (ch := Mptr); [exact Layout|cbn [TraceRecordWrite.trace_members In];tauto|
      unfold regs; rewrite PTree.gso by discriminate;exact Rec|exact Range|lia|reflexivity|exact Read']. }
  view_skip Import. apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry mid);
    [exact Import| |exact (shared_snapshot_round_trip _ _ _ Import)].
  eapply ClightLocal.step_call with (vf := Vptr f Ptrofs.zero) (tyargs := [tptr tuchar]) (tyres := tulong) (cconv := cc_default);
    [reflexivity|exact Func| |exact Find|reflexivity].
  eapply eval_Econs with (v1 := addr); [apply eval_Etempvar,PTree.gss|reflexivity|constructor].
Qed.

Lemma key_preserved m m' id ofs xs P : Mem.unchanged_on P m m' -> (forall z, P id z) ->
  ConfigLibc.dry_cstring m (Vptr id ofs) xs -> ConfigLibc.dry_cstring m' (Vptr id ofs) xs.
Proof.
  intros Keep Protect (Nonzero & Fits & Read). split; [exact Nonzero|]. split; [exact Fits|].
  eapply Mem.loadbytes_unchanged_on; [exact Keep|intros;apply Protect|exact Read].
Qed.
Theorem write_site_key points p call run origin view ep fd out i k u v s te b r table row id ofs key jm R :
  let addr := Vptr id ofs in let ve := format_env u v s in let len := Int64.repr (Zlength key) in
  ProgramLink.linked = Some p -> execution p (linux points) call run -> fairly_scheduled p (linux points) call run ->
  v <> shared_block view -> v <> b -> v <> table -> table <> shared_block view -> v <> id -> 0 <= r < trace_cap -> 0 <= row < 32 ->
  te ! _record = Some (TraceRecordWrite.slot_ptr b r) -> te ! _parts = Some (Vptr table (Ptrofs.repr (48*row))) ->
  Mem.load Mptr (m_dry jm) b (row_offset r+8) = Some addr -> ConfigLibc.dry_cstring (m_dry jm) addr key ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> fresh_pair v table row 1 R (m_phi jm) ->
  write_site call origin view ep fd out (State fn key_stmt k ve te (m_dry jm)) (at_state run i) ->
  exists j after, (i < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (pair_frame v table) (m_dry jm) (m_dry after) /\ built_pair v table row 1 addr len R (m_phi after) /\
    write_site call origin view ep fd out (State fn Sskip k ve (key_regs te addr len) (m_dry after)) (at_state run j).
Proof.
  intros addr ve len Link Exec Fair Private Apart Local Other Text Range Row Rec Parts Read CString Sync Own Site.
  destruct (key_path p view k u v s te b r table row id ofs jm R Link Private Apart Range Rec Read Sync Own)
    as (mid & First & Import & Base & Partial).
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Site First) as (t & T & Call).
  assert (Kept : Mem.unchanged_on (fun a _ => a <> v) (m_dry jm) (m_dry mid)).
  { eapply Mem.store_unchanged_on; [exact Base|intros;congruence]. }
  pose proof (key_preserved _ _ id ofs key _ Kept ltac:(intro;congruence) CString) as String.
  destruct (write_site_format _ _ _ _ _ _ _ _ _ _ _ t Exec Fair Call (Strlen _ _ _ _ String) Import Import)
    as (l & L & Returned).
  set (regs := key_regs te addr len).
  assert (P : regs ! _parts = Some (Vptr table (Ptrofs.repr (48*row)))).
  { unfold regs,key_regs,strlen_regs. do 3 rewrite PTree.gso by discriminate. exact Parts. }
  destruct (end_pair p view k ve regs ___compound__1 v table row 1 addr len len_expr _ mid R Link eq_refl P
    Private Other Local Row ltac:(lia) Import I Base ltac:(apply eval_Etempvar,PTree.gss) eq_refl Partial)
    as (after & End & Final & Frame & Built).
  assert (Last : view_path (globalenv p) view (Returnstate (Vlong len) (strlen_cont k ve te addr) (m_dry mid))
    (State fn Sskip k ve regs (m_dry after))).
  { eapply view_then; [|exact End]. apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry mid);
      [exact Import|apply ClightLocal.step_returnstate|exact (shared_snapshot_round_trip _ _ _ Import)]. }
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Returned Last) as (j & J & Done).
  exists j,after. split; [lia|]. exact (conj Final (conj Frame (conj Built Done))).
Qed.
