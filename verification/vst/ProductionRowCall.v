From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProductionCsvRecord ProductionExecution ProductionFormat ProductionFormatGuard
  ProductionFormatInputs ProductionFormatPair ProductionFormatStore ProductionFormatSuffix ProductionIovecKey
  ProductionRecordImage ProductionRowParts ProductionRowReturn ProductionTraceStorage ProductionWorkerDispatch
  ProductionWriteSite TraceClight TraceFormatEntry TraceRecordProof TraceRowsCall.
From SemFlow Require ConfigActors ConfigLibc ProductionDiagnostics ProgramLink TraceRecordWrite WritevMemory.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Definition except_row text table row a z := a <> table /\ outside_field text (144*row) 144 a z.
Definition row_frame table row text F := (row_parts table row * (text_buffer text * F))%logic.
Definition input_frame p cfg actors tasks ep (F : mpred) := forall jm (R : mpred),
  (F * R)%logic (m_phi jm) -> trace_image p ep (m_dry jm) /\ format_inputs p cfg actors tasks (m_dry jm).
Lemma row_bytes_frame m m' text row pre post P : Mem.unchanged_on P m m' -> (forall z, P text z) ->
  row_text_bytes m text row pre post -> row_text_bytes m' text row pre post.
Proof.
  intros Keep Protect [A B]. split; eapply Mem.loadbytes_unchanged_on;
    [exact Keep|intros;apply Protect|exact A|exact Keep|intros;apply Protect|exact B].
Qed.
Lemma row_inputs p cfg actors tasks ep F text table row u v s jm : input_frame p cfg actors tasks ep F ->
  (text_buffer text * (format_compounds u v s * (row_parts table row * F)))%logic (m_phi jm) ->
  trace_image p ep (m_dry jm) /\ format_inputs p cfg actors tasks (m_dry jm).
Proof.
  intros Static Own. apply (Static jm (text_buffer text * format_compounds u v s * row_parts table row)%logic).
  eapply WritevMemory.use_derives; [|exact Own]. cancel.
Qed.
Theorem write_site_row points p call run origin view ep fd out caller ve te b r text row table jm F
    cfg actors tasks cell id pid code result kind x y key i :
  let addr := Vptr id Ptrofs.zero in let k := format_row_cont caller ve te in
  let parts := Vptr table (Ptrofs.repr (48*row)) in
  let pre := row_prefix (r+1) code (Znth cell actors) pid in let post := row_suffix code kind x y result in
  ProgramLink.linked = Some p -> execution p (linux points) call run -> fairly_scheduled p (linux points) call run ->
  shared_block view = b -> text <> b -> table <> b -> text <> table -> table <> id ->
  Mem.valid_block (m_dry jm) b -> Mem.valid_block (m_dry jm) text -> Mem.valid_block (m_dry jm) table ->
  Mem.valid_block (m_dry jm) id -> 0 <= row < 32 -> 0 <= r < trace_cap -> 0 <= cell < Zlength actors ->
  0 <= code <= 5 -> 0 < pid <= Int.max_signed -> 0 <= kind <= 255 -> 0 <= x <= 32 -> 0 <= y <= 32 ->
  Zlength pre < 96 -> Zlength post < 48 -> id_source p tasks addr key ->
  image_at (m_dry jm) b r (actor_at cfg cell) addr (Int.repr pid) code result kind x y ->
  input_frame p cfg actors tasks ep F -> row_frame table row text F (m_phi jm) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  write_site call origin view ep fd out (at_format_row caller ve te b r text table row (m_dry jm)) (at_state run i) ->
  exists j after, (i < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (except_row text table row) (m_dry jm) (m_dry after) /\
    row_text_bytes (m_dry after) text row pre post /\
    (filled_parts table row text addr pre key post * (text_buffer text * F))%logic (m_phi after) /\
    write_site call origin view ep fd out (Returnstate (Vint Int.zero) k (m_dry after)) (at_state run j).
Proof.
  intros addr k parts pre post Link Exec Fair Shared Text Table Apart Id Live Lt Lp Li Row Range Cell Code Pid Kind X Y
    Fits Fits' Source Data Static Own Sync Site.
  destruct (linked_format_row_allocates_compounds p k (TraceRecordWrite.slot_ptr b r) (vint (r+1))
    (Vptr text (Ptrofs.repr (144*row))) parts jm view _ Link ltac:(now rewrite Shared) Sync Own)
    as (u & v & s & init & Path & Alloc & Fresh & U & V & S & A & _ & Stack).
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Site Path) as (t & T & Enter).
  set (G := (format_compounds u v s * (row_parts table row * F))%logic).
  assert (Frame : (text_buffer text * G)%logic (m_phi init)).
  { eapply WritevMemory.use_derives; [|exact Stack]. unfold G,row_frame. cancel. }
  pose proof (row_inputs _ _ _ _ _ _ _ _ _ _ _ _ init Static Frame) as [_ [Actors _]].
  pose proof (row_image_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Alloc (fun _ => I) Data) as Data1.
  destruct (write_site_pair points p call run origin view ep fd out k b r text row parts u v s init G
    cfg cell addr pid code result kind x y (Znth cell actors) t Link Exec Fair ltac:(congruence) Text Row Range Code Pid Kind X Y
    Fits Fits' Data1 (Actors _ Cell) (fun j H => proj1 (row_inputs p cfg actors tasks ep F text table row u v s j Static H))
    Frame A Enter) as (l & mid & regs & ret & L & Regs & Tmp & B & Printed & Bytes & Own1 & Done).
  pose proof (Zlength_nonneg pre) as Low.
  destruct (linked_format_guard (globalenv p) (root_pid call)
    (process None ep (Running (print_done post (suffix_cont k (format_env u v s) regs ret) (m_dry mid))))
    (host_of (at_state run l)) k (format_env u v s) regs b r text row parts (Zlength pre) post ret (m_dry mid)
    Regs Tmp ltac:(lia) Fits') as (regs' & Guard & Branch).
  destruct (write_site_readonly _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Done B Branch) as (h & H & Ready).
  destruct (Fresh _ Lp) as (Pu & Pv & Ps). destruct (Fresh _ Li) as (Iu & Iv & Is).
  pose proof (proj2 (proj2 (row_inputs _ _ _ _ _ _ _ _ _ _ _ _ mid Static Own1)) _ _ Source) as String.
  pose proof (row_image_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Printed (fun _ => or_introl (not_eq_sym Text)) Data1) as Data2.
  assert (Own2 : (format_compounds u v s * row_frame table row text F)%logic (m_phi mid)).
  { eapply WritevMemory.use_derives; [|exact Own1]. unfold row_frame,G. cancel. }
  destruct (write_site_parts points p call run origin view ep fd out h k u v s regs' b r text table row id Ptrofs.zero pre key post mid
    (text_buffer text * F)%logic Link Exec Fair (eq_sym Shared) Table Id ltac:(congruence) ltac:(congruence) ltac:(congruence)
    (not_eq_sym Pu) (not_eq_sym Pv) (not_eq_sym Ps) (not_eq_sym Iu) (not_eq_sym Iv) Range Row Guard Fits Fits'
    (proj1 (proj2 Data2)) String B Own2 Ready) as (q & endm & Q & C & Built & Own3 & End).
  destruct (format_return p view k u v s (key_regs regs' addr (Int64.repr (Zlength key))) endm _ Link I U V S C Own3)
    as (after & Return & D & Released & Final).
  destruct (write_site_path _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ End Return) as (j & J & Result).
  exists j,after. split; [lia|]. refine (conj D (conj _ (conj _ (conj Final Result)))).
  - eapply Mem.unchanged_on_implies with (P := fun a z => except_row text table row a z /\ Mem.valid_block (m_dry jm) a).
    2: { intros;split;assumption. }
    eapply Mem.unchanged_on_trans with (m2 := m_dry init); [eapply Mem.unchanged_on_implies; [exact Alloc|tauto]|].
    eapply Mem.unchanged_on_trans with (m2 := m_dry mid); [eapply Mem.unchanged_on_implies; [exact Printed|unfold except_row;tauto]|].
    eapply Mem.unchanged_on_trans with (m2 := m_dry endm); eapply Mem.unchanged_on_implies;
      [exact Built| |exact Released|]; intros a z [[Ne _] Valid] _;specialize (Fresh _ Valid);unfold parts_frame,off_compounds;tauto.
  - specialize (Fresh _ Lt). eapply row_bytes_frame; [exact Released|intro;exact Fresh|].
    eapply row_bytes_frame; [exact Built|intro;unfold parts_frame;tauto|exact Bytes].
Qed.
