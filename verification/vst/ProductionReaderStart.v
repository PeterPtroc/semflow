From Coq Require Import Lia List PArith Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Coqlib Globalenvs Maps Memdata.
From SemFlow Require Import ConfigClight ConfigReadEndStep InitialMemoryFrame ProcessCore ProductionConfigStorage
  ProductionExecution ProductionReaderBindings ProductionReaderLiterals ProductionReaderStorage ProductionTraceStorage.
From SemFlow Require ClightStackInit ConfigGetline ConfigGetlineCall ConfigHeapCalls ConfigId ConfigInit ConfigLex ConfigLibc
  ConfigLineInput ConfigNumber ConfigOwned ConfigReadEOF ConfigReadFieldStep ConfigReadOpen ConfigReadPrefix ConfigReadReport
  ConfigReadState ConfigReadWord ConfigRecordDispatchStep ConfigScan ConfigTask ConfigTokenizer ConfigWords DiagnosticHeap MainClight MainInput
  MainReadClose MainReadParser ProcessDiagnostics ProductionDiagnostics ProductionFileOpen ProductionMainRead ProductionOutputGuard
  ProductionPublicText ProductionReaderClose ProductionReaderEnd ProductionReaderEntry ProductionReaderLine ProductionReaderLoop ProductionReaderWidth
  ProductionReadOpen ProductionReadStat ProductionSingleRoot ProductionStartup ProgramLink StdioToken WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Definition reader_literal_frame gv wb label fmt close :=
  (fold_right_sepcon (ConfigReadState.parser_literals gv) *
   (cstring Ers (ConfigWords.bytes ConfigReadReport.report_format) (Vptr fmt Ptrofs.zero) *
    (ConfigTokenizer.delimiters_at (Vptr wb Ptrofs.zero) *
     (ProductionReaderLine.reader_local_literals gv label *
      (ConfigScan.embedded_nul_literal gv *
       (fold_right_sepcon (ConfigReadEOF.end_literals gv) *
        cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close Ptrofs.zero)))))))%logic.

Local Lemma reader_literal_frame_from_table program globals m cell wb label fmt close :
  reader_literal_memory program globals m cell ->
  parser_globals program _whitespace = Vptr wb Ptrofs.zero ->
  parser_globals program ___stringlit_22 = Vptr label Ptrofs.zero ->
  parser_globals program ___stringlit_23 = Vptr fmt Ptrofs.zero ->
  Genv.find_symbol (Clight.globalenv program) MainReadClose.read_close_label = Some close ->
  fold_right_sepcon (map (reader_literal_predicate program) reader_literal_texts) |--
    reader_literal_frame (parser_globals program) wb label fmt close * TT.
Proof.
  intros Memory White Label Format Close.
  assert (Address : forall id bytes, In (config_global id, bytes) reader_literal_texts ->
    Vptr (reader_literal_block program (config_global id)) Ptrofs.zero = parser_globals program id).
  { intros id bytes Known. unfold parser_globals. rewrite (proj1 (Memory _ _ Known)). reflexivity. }
  cbn [reader_literal_texts map app reader_literal_predicate].
  repeat match goal with
  | |- context[if ?test then _ else _] =>
      let result := (eval vm_compute in test) in
      lazymatch result with
      | true => change test with true; cbn beta iota
      | false => change test with false; cbn beta iota
      end
  end.
  repeat match goal with
  | |- context[Vptr (reader_literal_block program (config_global ?id)) Ptrofs.zero] =>
      let Bytes := fresh "Literal" in
      assert (Bytes : exists bytes, In (config_global id, bytes) reader_literal_texts)
        by (vm_compute; eexists; repeat first [solve [left; reflexivity] | right]);
      destruct Bytes as (bytes & Listed);
      rewrite (Address id bytes Listed); clear Listed bytes
  end.
  unfold reader_literal_block at 1. rewrite Close.
  rewrite White, Label, Format.
  unfold reader_literal_frame, ConfigReadState.parser_literals, ConfigInit.setup_literals, ConfigTask.type_literals,
    ConfigId.id_literals, ConfigTask.task_diagnostics, ConfigTask.literal_text, ConfigReadState.invalid_config,
    ConfigReadState.invalid_delay, ConfigTokenizer.delimiters_at, ProductionReaderLine.reader_local_literals,
    ConfigReadFieldStep.field_error_string, ConfigReadFieldStep.field_error_address, ProductionReaderWidth.reader_width_resources,
    ConfigWords.keywords, ConfigReadOpen.keyword_error_at, ConfigReadOpen.bad_keyword_symbol,
    ConfigScan.embedded_nul_literal, ConfigReadEOF.end_literals, ConfigReadEOF.diagnostic_literal.
  cbn [fold_right_sepcon concat].
  unfold WritevMemory.byte_array, WritevMemory.uchar_value, ConfigInit.role_chars, ConfigInit.kind_chars.
  cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Local Lemma main_config_slot program before m le cfg :
  ProgramLink.linked = Some program ->
  PTree.get MainClight._config le = Some (cfg, MainInput.t_config) ->
  ClightStackInit.stack_frame (Clight.globalenv program) ProductionMainRead.main_types le before m ->
  ~ Mem.valid_block before cfg /\ Mem.range_perm m cfg 0 3080 Cur Freeable.
Proof.
  intros Linked Config Stack.
  destruct ProductionMainRead.generated_main_read_prefix as (_ & ConfigType & _).
  destruct (Stack _ _ ConfigType) as (b & At & Fresh & Space).
  rewrite Config in At. injection At as <-.
  assert (Size : option_map (fun p => @Ctypes.sizeof (Clight.globalenv p) MainInput.t_config)
      ProgramLink.linked = Some 3080) by (vm_compute; reflexivity).
  rewrite Linked in Size. injection Size as Size.
  split; [exact Fresh|]. now rewrite <- Size.
Qed.

Local Lemma config_zero_loads_from_main m le cfg :
  PTree.get MainClight._config le = Some (cfg, MainInput.t_config) ->
  ProductionMainRead.stack_initial_loads le m -> config_zero_loads m cfg.
Proof.
  intros Config Initialized.
  assert (Load : forall ofs chunk value,
    In ((MainClight._config, ofs, chunk), value) ProductionMainRead.config_initial_loads ->
    Mem.load chunk m cfg ofs = Some value).
  { intros ofs chunk value Listed.
    exact (Initialized (MainClight._config, ofs, chunk) value Listed _ _ Config). }
  unfold config_zero_loads.
  do 3 (split; [apply Load; apply in_or_app; left; simpl; auto|]).
  intros i Bounds.
  assert (Index : In (Z.to_nat i) (seq 0 32)) by (apply in_seq; lia).
  pose proof (Z2Nat.id _ (proj1 Bounds)) as Signed.
  split; apply Load; apply in_or_app; right; apply in_flat_map;
    exists (Z.to_nat i).
  all: split; [exact Index|simpl; rewrite Signed; auto].
Qed.

Local Definition slice_at sh b ofs size : memory_slice :=
  {| slice_share := sh; slice_start := (b, ofs); slice_size := size |}.

Local Lemma different_slice_blocks first second :
  fst (slice_start first) <> fst (slice_start second) -> disjoint_slices first second.
Proof.
  unfold disjoint_slices.
  destruct (slice_start first) as [a x], (slice_start second) as [b y].
  intros Apart [c z] [First _] [Second _]. apply Apart.
  change (a = b). cbn in First, Second. congruence.
Qed.

Local Lemma literal_slices_avoid program globals m cell sh b ofs size :
  reader_literal_memory program globals m cell ->
  (b = cell \/ ~ Mem.valid_block globals b) ->
  Forall (disjoint_slices (slice_at sh b ofs size)) (map (reader_literal_slice program) reader_literal_texts).
Proof.
  intros Memory Apart. apply Forall_forall. intros s InList.
  apply in_map_iff in InList as ([id bytes] & <- & Listed).
  apply different_slice_blocks. cbn [slice_at reader_literal_slice slice_start fst]. intro Same.
  destruct (Memory id bytes Listed) as (_ & Other & Valid & _).
  rewrite Same in Apart. tauto.
Qed.

Local Lemma pairwise_slices_app left right :
  ForallOrdPairs disjoint_slices left -> ForallOrdPairs disjoint_slices right ->
  (forall a b, In a left -> In b right -> disjoint_slices a b) ->
  ForallOrdPairs disjoint_slices (left ++ right).
Proof.
  induction 1 as [|a left First Rest IH]; cbn [app]; intros Tail Apart; [exact Tail|].
  constructor.
  - apply Forall_app. split; [exact First|]. apply Forall_forall. intros b Listed.
    exact (Apart a b (or_introl eq_refl) Listed).
  - apply IH; [exact Tail|]. intros b c B C. exact (Apart b c (or_intror B) C).
Qed.

Local Definition caller_binding_slice (ge : Clight.genv) (binding : ident * (block * type)) :=
  let '(_, (b, ty)) := binding in slice_at Tsh b 0 (@Ctypes.sizeof ge ty).

Local Definition caller_bindings (le : Clight.env) :=
  filter (fun binding => negb (Pos.eqb (fst binding) MainClight._config)) (PTree.elements le).

Definition main_caller_slices ge le := map (caller_binding_slice ge) (caller_bindings le).

Definition main_caller_storage ge le m :=
  fold_right_sepcon (map (slice_predicate m) (main_caller_slices ge le)).

Local Lemma caller_bindings_spec le id b ty :
  In (id, (b, ty)) (caller_bindings le) <->
  PTree.get id le = Some (b, ty) /\ id <> MainClight._config.
Proof.
  unfold caller_bindings. rewrite filter_In. cbn [fst].
  rewrite Bool.negb_true_iff, Pos.eqb_neq.
  split; intros [Listed Other]; split; try exact Other.
  - now apply PTree.elements_complete in Listed.
  - now apply PTree.elements_correct.
Qed.

Local Lemma main_caller_slices_owned ge le te globals before m cfg eb :
  ProductionMainRead.main_cleanup_initialized le te m ->
  ClightStackInit.stack_blocks_disjoint le ->
  ClightStackInit.stack_frame ge ProductionMainRead.main_types le before m ->
  PTree.get MainClight._config le = Some (cfg, MainInput.t_config) ->
  Mem.valid_block before eb -> (forall b, Mem.valid_block globals b -> Mem.valid_block before b) ->
  ForallOrdPairs disjoint_slices (main_caller_slices ge le) /\
  (forall s, In s (main_caller_slices ge le) ->
    let '(b, ofs) := slice_start s in
    slice_share s = Tsh /\ Mem.range_perm m b ofs (ofs + slice_size s) Cur Freeable /\
    b <> cfg /\ b <> eb /\ ~ Mem.valid_block globals b /\ ~ Mem.valid_block before b).
Proof.
  intros Cleanup Distinct Stack Config Err Global. unfold main_caller_slices. split.
  - assert (Pairs : forall bindings, NoDup bindings -> incl bindings (PTree.elements le) ->
      ForallOrdPairs disjoint_slices (map (caller_binding_slice ge) bindings)).
    { intros bindings Unique. induction Unique as [|[id [b ty]] tail New Unique IH]; intro All.
      - constructor.
      - constructor; [|apply IH; intros x Listed; apply All; now right].
        apply Forall_forall. intros s Listed. apply in_map_iff in Listed as ([other [peer tty]] & <- & Listed).
        apply different_slice_blocks. cbn [caller_binding_slice slice_at slice_start fst].
        assert (First : PTree.get id le = Some (b, ty)).
        { apply PTree.elements_complete, All. now left. }
        assert (Next : PTree.get other le = Some (peer, tty)).
        { apply PTree.elements_complete, All. now right. }
        eapply Distinct; [exact First|exact Next|].
        intro Same. subst other. rewrite First in Next. injection Next as <- <-. contradiction. }
    apply Pairs.
    + unfold caller_bindings. apply NoDup_filter, (NoDup_map_inv fst).
      assert (Convert : forall keys : list positive, list_norepet keys -> NoDup keys).
      { induction 1; constructor; assumption. }
      apply Convert, PTree.elements_keys_norepet.
    + intros x InFilter. apply filter_In in InFilter. exact (proj1 InFilter).
  - intros s Listed. apply in_map_iff in Listed as ([id [b ty]] & <- & Listed).
    apply caller_bindings_spec in Listed as [At Other].
    pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup id) as Layout.
    rewrite At in Layout. symmetry in Layout.
    destruct (Stack _ _ Layout) as (slot & Found & Fresh & Perm).
    rewrite At in Found. injection Found as <-.
    cbn [caller_binding_slice slice_at slice_start slice_share slice_size]. rewrite Z.add_0_l.
    split; [reflexivity|]. split; [exact Perm|].
    split; [eapply Distinct; eassumption|].
    split; [intro Same; subst b; contradiction|].
    split; [intros Old; exact (Fresh (Global _ Old))|exact Fresh].
Qed.

Local Definition output_argument_slices call table offset path ofs :=
  [slice_at Ers table (argv_slot offset 2) (size_chunk Mptr);
   slice_at Ers path (Ptrofs.unsigned ofs) (Z.of_nat (S (List.length (output_path call))))].

Local Lemma output_argument_from_slices call te table offset path ofs m jm R :
  ProductionMainRead.output_argument_at call te table offset path ofs m ->
  (fold_right_sepcon (map (slice_predicate m) (output_argument_slices call table offset path ofs)) * R)%logic (m_phi jm) ->
  ProductionMainRead.output_argument_at call te table offset path ofs (m_dry jm).
Proof.
  intros (Argv & Word & NoNul & b & pos & Ptr & Bytes) (slices & frame & Together & Owned & _).
  injection Ptr as <- <-.
  destruct Owned as (table_cell & tail & ArgCells & Table & Path).
  destruct Path as (path_cells & empty & PathCells & Path & _).
  assert (Both : join_sub slices (m_phi jm)) by (now exists frame).
  assert (TableSub : join_sub table_cell (m_phi jm)).
  { exact (join_sub_trans (ex_intro _ tail ArgCells) Both). }
  assert (PathSub : join_sub path_cells (m_phi jm)).
  { exact (join_sub_trans (ex_intro _ empty PathCells)
      (join_sub_trans (ex_intro _ table_cell (join_comm ArgCells)) Both)). }
  split; [exact Argv|]. split.
  - destruct (Mem.load_loadbytes _ _ _ _ _ Word) as (encoded & Load & Decode).
    rewrite Decode. apply Mem.loadbytes_load; [|exact (proj2 (Mem.load_valid_access _ _ _ _ _ Word))].
    exact (readable_dry_slice_loadbytes _ _ _ _ _ _ _ TableSub Table Load).
  - split; [exact NoNul|]. exists path, ofs. split; [reflexivity|].
    exact (readable_dry_slice_loadbytes _ _ _ _ _ _ _ PathSub Path Bytes).
Qed.

Theorem main_caller_slice_owned ge le original jm (R : mpred) id b ty :
  PTree.get id le = Some (b, ty) -> id <> MainClight._config ->
  (main_caller_storage ge le original * R)%logic (m_phi jm) ->
  exists w, join_sub w (m_phi jm) /\ dry_slice original Tsh (b, 0) (@Ctypes.sizeof ge ty) w.
Proof.
  intros Lookup Other (slices & frame & Join & Owned & _).
  unfold main_caller_storage, main_caller_slices in Owned. rewrite map_map in Owned.
  assert (Listed : In (id, (b, ty)) (caller_bindings le)) by (apply caller_bindings_spec; auto).
  apply in_split in Listed as (prefix & suffix & Split). rewrite Split, map_app, fold_right_sepcon_app in Owned.
  destruct Owned as (before & rest & Together & _ & Owned).
  destruct Owned as (piece & after & Separated & Piece & _).
  exists piece. split.
  - eapply join_sub_trans; [exists after; exact Separated|].
    eapply join_sub_trans; [exists before; exact (join_comm Together)|exists frame; exact Join].
  - exact Piece.
Qed.

Local Lemma input_info_from_caller_slice program le original jm R info attrs :
  ProgramLink.linked = Some program -> PTree.get MainClight._input_info le = Some (info, MainInput.t_stat) ->
  ProductionOutputGuard.stat_loads original info attrs ->
  (main_caller_storage (Clight.globalenv program) le original * R)%logic (m_phi jm) ->
  ProductionOutputGuard.stat_loads (m_dry jm) info attrs.
Proof.
  intros Linked Slot (Device & Inode & Mode) Owned.
  destruct (main_caller_slice_owned _ _ _ _ _ _ _ _ Slot ltac:(discriminate) Owned) as (w & Sub & Slice).
  rewrite (ProductionReadStat.private_input_stat_size _ Linked) in Slice.
  split; [|split].
  all: eapply full_dry_slice_load; [exact Sub|exact Slice|lia|cbn; lia|eassumption].
Qed.

Local Lemma stderr_cell_from_slice m gv cell target ofs w :
  gv _stderr = Vptr cell Ptrofs.zero ->
  Mem.load Mptr m cell 0 = Some (Vptr target ofs) ->
  dry_slice m Ers (cell, 0) 8 w ->
  ConfigReadEOF.stderr_cell gv (Vptr target ofs) w.
Proof.
  intros Address Load Owned. unfold ConfigReadEOF.stderr_cell. rewrite Address.
  assert (Fit : field_compatible (tptr ConfigGetline.t_file) [] (Vptr cell Ptrofs.zero)).
  { unfold field_compatible, size_compatible, align_compatible.
    repeat split; try reflexivity; try exact I. apply la_env_cs_sound; reflexivity. }
  rewrite <- (mapsto_data_at' Ers (tptr ConfigGetline.t_file) (Vptr target ofs) (Vptr target ofs) _
    eq_refl eq_refl Fit (JMeq_refl _)).
  eapply dry_slice_scalar with (m := m) (ch := Mptr); try reflexivity; try exact readable_Ers; try exact I.
  - exact Load.
  - exact Owned.
Qed.

Theorem reader_call_storage_from_memory program globals m cfg eb eo err cell opened log depth caller_slices :
  let ep := Vptr eb eo in let gv := parser_globals program in
  ProgramLink.linked = Some program ->
  Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  ~ Mem.valid_block globals cfg -> ~ Mem.valid_block globals eb -> cfg <> eb ->
  Mem.range_perm m cfg 0 3080 Cur Freeable -> config_zero_loads m cfg ->
  Mem.valid_access m Mint32 eb (Ptrofs.unsigned eo) Writable -> Mem.loadv Mint32 m ep = Some (Vint err) ->
  Mem.load Mptr m cell 0 = Some (ProcessDiagnostics.stderr_pointer log) ->
  isptr (ProcessDiagnostics.stderr_pointer log) ->
  ForallOrdPairs disjoint_slices caller_slices ->
  (forall s, In s caller_slices ->
    let '(b, ofs) := slice_start s in
    exists p, slice_permission p (slice_share s) /\ Mem.range_perm m b ofs (ofs + slice_size s) Cur p /\
      b <> cfg /\ b <> eb /\ ~ Mem.valid_block globals b) ->
  exists jm wb label fmt close,
    m_dry jm = m /\ level (m_phi jm) = depth /\ ConfigHeapCalls.heap_matches [] jm /\
    ProductionReaderLine.ReaderLineSymbols (Clight.globalenv program) gv wb label fmt /\
    ProductionReaderEnd.reader_end_symbols (Clight.globalenv program) gv /\
    ConfigRecordDispatchStep.return_address_matches (Clight.globalenv program) gv ___stringlit_19 /\
    ProductionReaderLine.reader_report_bindings (Clight.globalenv program) gv log fmt /\
    Genv.find_symbol (Clight.globalenv program) MainReadClose.read_close_label = Some close /\
    ProductionReaderLoop.reader_call_storage (Vptr cfg Ptrofs.zero) gv ep opened log 0 1 wb label fmt [] err
      (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close Ptrofs.zero) *
        ((trace_storage (Vptr eb eo) * initial_config_padding cfg) * (fold_right_sepcon (map (slice_predicate m) caller_slices) * TT)))%logic (m_phi jm).
Proof.
  cbn zeta. intros Linked Loaded Stderr Globals CfgPrivate ErrPrivate CfgErr ConfigBytes Zeroes ErrWritable
    ErrLoad LogLoad LogPtr CallerPairs CallerBytes.
  set (gv := parser_globals program).
  set (f := stream_pointer opened).
  set (stream := stream_state opened).
  pose proof (linked_reader_literal_memory _ _ _ _ Linked Loaded Stderr Globals) as Literals.
  destruct (linked_parser_symbol_bundle program Linked)
    as (wb & label & fmt & close & cell' & Sites & EndSites & NulSite & White & Label & Format &
        Close & Stderr' & StderrAddr).
  change (Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell') in Stderr'.
  rewrite Stderr in Stderr'. injection Stderr' as <-.
  pose proof (parser_stderr_binds_report program log fmt cell Stderr StderrAddr
    (ProductionReaderLine.rls_format _ _ _ _ _ Sites) LogPtr) as Report.
  assert (StderrGlobal : Mem.valid_block globals cell).
  { eapply Genv.find_symbol_not_fresh; [exact Loaded|].
    rewrite ProductionStartup.loader_preserves_identifiers. exact Stderr. }
  destruct (dry_memory_with_reader_tokens m depth f stream log) as (jm & Dry & Level & Heap & Ghost & Owned).
  set (cfg_slice := slice_at Tsh cfg 0 3080).
  set (err_slice := slice_at Ews eb (Ptrofs.unsigned eo) 4).
  set (stderr_slice := slice_at Ers cell 0 8).
  set (literal_slices := map (reader_literal_slice program) reader_literal_texts).
  assert (Slices : Forall (fun s => readable_share (slice_share s) /\
    owns_slice m (m_phi jm) (slice_share s) (slice_start s) (slice_size s))
    ((cfg_slice :: err_slice :: stderr_slice :: literal_slices) ++ caller_slices)).
  { apply Forall_app. split.
    2: { apply Forall_forall. intros s Listed. specialize (CallerBytes s Listed).
         destruct (slice_start s) as [b ofs]. destruct CallerBytes as (p & Permission & Perm & _).
         split; [destruct Permission; auto using readable_share_top, readable_Ers,
          VST.veric.shares.writable_readable, writable_Ews|exact (Owned _ _ _ _ _ Permission Perm)]. }
    constructor; [split; [apply readable_share_top|exact (Owned _ _ _ _ _ SliceFreeable ConfigBytes)]|].
    constructor; [split; [apply VST.veric.shares.writable_readable, writable_Ews|
      exact (Owned _ _ _ _ _ SliceWritable (proj1 ErrWritable))]|].
    constructor.
    - split; [apply readable_Ers|].
      apply (Owned _ _ _ _ _ SliceReadable). exact (proj1 (Mem.load_valid_access _ _ _ _ _ LogLoad)).
    - apply Forall_forall. intros s Listed. apply in_map_iff in Listed as ([id bytes] & <- & Entry).
      split; [apply readable_Ers|]. destruct (Literals id bytes Entry) as (_ & _ & _ & _ & _ & Content).
      apply (Owned _ _ _ _ _ SliceReadable). rewrite Ptrofs.unsigned_zero in Content.
      eapply Mem.loadbytes_range_perm; exact Content. }
  assert (Disjoint : ForallOrdPairs disjoint_slices ((cfg_slice :: err_slice :: stderr_slice :: literal_slices) ++ caller_slices)).
  { apply pairwise_slices_app; [|exact CallerPairs|].
    2: { intros left right InLeft InRight. specialize (CallerBytes right InRight).
         apply different_slice_blocks. destruct (slice_start right) as [b ofs]. cbn [fst].
         destruct CallerBytes as (_ & _ & _ & Config & Errno & Private).
         destruct InLeft as [<-|[<-|[<-|Lit]]]; cbn [cfg_slice err_slice stderr_slice slice_at slice_start fst];
           [congruence|congruence| |].
         - intro Same. subst. contradiction.
         - apply in_map_iff in Lit as ([id bytes] & <- & Listed).
           destruct (Literals id bytes Listed) as (_ & _ & Valid & _).
           cbn [reader_literal_slice slice_start fst]. intro Same. subst. contradiction. }
    constructor.
    - constructor; [now apply different_slice_blocks|].
      constructor; [apply different_slice_blocks; cbn; congruence|].
      eapply literal_slices_avoid; [exact Literals|now right].
    - constructor.
      + constructor; [apply different_slice_blocks; cbn; congruence|].
        eapply literal_slices_avoid; [exact Literals|now right].
      + constructor.
        * eapply literal_slices_avoid; [exact Literals|now left].
        * eapply reader_literal_slices_disjoint; exact Literals. }
  set (old := (cfg_slice :: err_slice :: stderr_slice :: literal_slices) ++ caller_slices) in *.
  assert (Both : ForallOrdPairs disjoint_slices (trace_slices program ++ old)).
  { apply pairwise_slices_app; [eapply trace_disjoint; eassumption|exact Disjoint|].
    intros first second New Prior. apply in_map_iff in New as (id & <- & Listed).
    destruct (trace_loaded _ _ _ _ _ Linked Loaded Stderr Globals Listed) as (Symbol & Apart & Valid & Diff & _).
    apply different_slice_blocks. cbn [trace_slice slice_start fst]. unfold old in Prior.
    apply in_app_or in Prior as [Early|Stack].
    - destruct Early as [<-|[<-|[<-|Lit]]]; cbn [cfg_slice err_slice stderr_slice slice_at slice_start fst];
        [intros Eq; apply CfgPrivate; now rewrite <- Eq|intros Eq; apply ErrPrivate; now rewrite <- Eq|exact Apart|].
      apply in_map_iff in Lit as ([other bytes] & <- & Member). cbn [reader_literal_slice slice_start fst].
      intros Eq. rewrite Eq in Symbol. apply Diff.
      assert (id = other) as -> by (eapply Genv.genv_vars_inj; [exact Symbol|exact (proj1 (Literals _ _ Member))]).
      exact (in_map fst _ _ Member).
    - specialize (CallerBytes second Stack). destruct (slice_start second) as [b ofs].
      destruct CallerBytes as (_ & _ & _ & _ & _ & Private). cbn [fst]. intro Eq. apply Private. now rewrite <- Eq. }
  assert (Total : Forall (fun s => readable_share (slice_share s) /\
    owns_slice m (m_phi jm) (slice_share s) (slice_start s) (slice_size s)) (trace_slices program ++ old)).
  { apply Forall_app. split; [|exact Slices]. apply Forall_forall. intros s New.
    apply in_map_iff in New as (id & <- & Listed).
    destruct (trace_loaded _ _ _ _ _ Linked Loaded Stderr Globals Listed) as (_ & _ & _ & _ & _ & data & Bytes).
    split; [apply readable_Ers|]. apply (Owned _ _ _ _ _ SliceReadable). eapply Mem.loadbytes_range_perm; exact Bytes. }
  destruct (split_dry_slices _ _ _ Total Both) as (all & frame & Whole & Bundle & GhostFrame).
  rewrite map_app, fold_right_sepcon_app in Bundle.
  destruct Bundle as (static & physical & Split & StaticCells & Physical).
  assert (Trace : trace_storage (Vptr eb eo) static).
  { exists program,globals,m,cell. split; [|exact StaticCells].
    refine (conj Linked (conj Loaded (conj Stderr (conj Globals _)))). intros x ofs [= <- _]. exact ErrPrivate. }
  unfold old in Physical.
  destruct (reader_tokens_separate frame f stream log ltac:(now rewrite GhostFrame))
    as (tokens & tail & JoinedTokens & Tokens).
  destruct Physical as (c & rest & Jc & Config & Physical).
  destruct Physical as (e & rest' & Je & Errno & Physical).
  destruct Physical as (s & strings_and_caller & Js & StderrCell & StringsAndCaller).
  rewrite map_app, fold_right_sepcon_app in StringsAndCaller.
  destruct StringsAndCaller as (strings & caller & Jcaller & Strings & Caller).
  pose proof (initialized_config_from_slice _ _ Zeroes _ Config) as ConfigCells.
  assert (ErrnoCell : ConfigNumber.errno_at (Vptr eb eo) err e).
  { apply dry_slice_scalar with (m := m) (ch := Mint32); try reflexivity; try exact I.
    - apply VST.veric.shares.writable_readable, writable_Ews.
    - exact ErrLoad.
    - exact Errno. }
  assert (StderrOwner : ConfigReadEOF.stderr_cell gv (ProcessDiagnostics.stderr_pointer log) s).
  { destruct (ProcessDiagnostics.stderr_pointer log); try contradiction.
    eapply stderr_cell_from_slice; eassumption. }
  pose proof (reader_literal_separation _ _ _ _ _ Literals Strings) as LiteralCells.
  assert (Static : (reader_literal_frame gv wb label fmt close * TT)%logic strings).
  { pose proof (reader_literal_frame_from_table _ _ _ _ _ _ _ _ Literals White Label Format Close) as Pack.
    rewrite SeparationLogic.derives_eq in Pack. exact (Pack strings LiteralCells). }
  exists jm, wb, label, fmt, close.
  refine (conj Dry (conj Level (conj Heap (conj Sites (conj EndSites (conj NulSite (conj Report (conj Close _)))))))).
  assert (Together : ((trace_storage (Vptr eb eo) * ((initial_config_cells (Vptr cfg Ptrofs.zero) * initial_config_padding cfg) *
    (ConfigNumber.errno_at (Vptr eb eo) err * (ConfigReadEOF.stderr_cell gv (ProcessDiagnostics.stderr_pointer log) *
      ((reader_literal_frame gv wb label fmt close * TT) *
        fold_right_sepcon (map (slice_predicate m) caller_slices)))))) *
    ((ConfigOwned.heap_ids [] * (ConfigGetlineCall.input_stream_at 0 f stream *
      StdioToken.stdio_at 1 (ProcessDiagnostics.stderr_pointer log) log)) * TT))%logic (m_phi jm)).
  { exists all, frame. split; [exact Whole|]. split.
    - exists static, physical. split; [exact Split|]. split; [exact Trace|]. exists c, rest. split; [exact Jc|]. split; [exact ConfigCells|].
      exists e, rest'. split; [exact Je|]. split; [exact ErrnoCell|].
      exists s, strings_and_caller. split; [exact Js|]. split; [exact StderrOwner|].
      exists strings, caller. exact (conj Jcaller (conj Static Caller)).
    - exists tokens, tail. exact (conj JoinedTokens (conj Tokens I)). }
  eapply WritevMemory.use_derives; [|exact Together].
  unfold ProductionReaderLoop.reader_call_storage, ConfigReadState.phase_cells.
  cbn [ConfigReadState.phase_capacity ConfigReadState.phase_counts ConfigReadState.phase_actors ConfigReadState.phase_tasks].
  rewrite fold_right_sepcon_app. fold (initial_config_cells (Vptr cfg Ptrofs.zero)).
  unfold reader_literal_frame, ProductionReaderLine.reader_diag_frame, ProductionReaderLoop.reader_final_resources.
  fold f stream.
  replace ((trace_storage (Vptr eb eo) * initial_config_padding cfg) * (fold_right_sepcon (map (slice_predicate m) caller_slices) * TT))%logic
    with ((trace_storage (Vptr eb eo) * initial_config_padding cfg) * (fold_right_sepcon (map (slice_predicate m) caller_slices) * (TT * TT)))%logic
    by (f_equal; f_equal;
        first [apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _) |
          symmetry; apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _)]).
  cancel.
Qed.

(* Consume the actual open, stat, parser and close outcomes through to
   the return to the main continuation. *)
Definition parser_channel program run before ep log :=
  (exists j, diagnostics (libc (at_state run j)) = Some log) /\
  exists cell, Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell /\
    Mem.valid_block before cell /\ ProductionFileOpen.outside_errno ep cell /\
    (exists i initial, diagnostics (libc (at_state run i)) = Some initial /\
      ProductionMainRead.loader_channel before ep (ProcessDiagnostics.stderr_pointer initial)) /\
    (forall id b, Genv.find_symbol (globalenv program) id = Some b -> Mem.valid_block before b).

Theorem fair_execution_returns_from_initialized_parser points program call run :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  (exists n report j ep m after le te cfg info path tmps,
    let k := ProductionMainRead.main_read_cont le te in
    (n < report < j)%nat /\ action_at run n = Some (ExternalEvent (root_pid call) ExternalFailed) /\
    ProductionSingleRoot.single_root call ep
      (Clight.Callstate ProductionReadStat.perror_external [path] (ProductionReadStat.error_cont tmps k) m)
      (at_state run report) /\
    ProductionSingleRoot.single_root call ep (Clight.Returnstate (Vint Int.mone) k after) (at_state run j) /\
    disk_input (at_state run j) = input_image call /\ disk_output (at_state run j) = output_image call /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = [] /\
    PTree.get MainClight._config le = Some (cfg, MainInput.t_config) /\
    PTree.get MainClight._input_info le = Some (info, MainInput.t_stat) /\
    (exists before, ClightStackInit.stack_frame (Clight.globalenv program) ProductionMainRead.main_types le before after) /\
    ClightStackInit.stack_blocks_disjoint le /\
    ProductionMainRead.main_cleanup_initialized le te after /\
    Mem.load Mint64 after cfg 32 = Some (Vlong Int64.zero) /\
    ProductionFileOpen.input_memory_frame ep (fun _ => False) m after /\ acquired_resources (at_state run j) = []) \/
  exists j ep le te cfg info result close phase reply file log final_errno after wb label fmt close_label before original,
    let gv := parser_globals program in
    let k := ProductionMainRead.main_read_cont le te in
    let status := ProductionReaderClose.read_input_final_result result close in
    let ids := ConfigReadState.phase_ids phase in
    let initial := ConfigLineInput.input_stream (input_image call) false false in
    let retained := (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) *
      ProductionReaderClose.caller_after_close_resources (Vptr cfg Ptrofs.zero) gv phase reply log 1 wb label fmt
        ((trace_storage ep * initial_config_padding cfg) * (main_caller_storage (Clight.globalenv program) le original * TT)))%logic in
    PTree.get MainClight._config le = Some (cfg, MainInput.t_config) /\
    PTree.get MainClight._input_info le = Some (info, MainInput.t_stat) /\
    ClightStackInit.stack_frame (Clight.globalenv program) ProductionMainRead.main_types le before original /\
    ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.main_cleanup_initialized le te original /\
    ProductionSingleRoot.single_root call ep (Clight.Returnstate (Vint status) k (m_dry after)) (at_state run j) /\
    disk_input (at_state run j) = input_image call /\ disk_output (at_state run j) = output_image call /\
    input_stream (libc (at_state run j)) = None /\ output_handle (at_state run j) = None /\
    allocations (libc (at_state run j)) = ids /\
    ProductionReaderEnd.reader_finished_ok run initial status phase /\ (status = Int.zero -> reply = None) /\
    ConfigHeapCalls.heap_matches ids after /\
    (ProcessInputClose.closed_input_at 0 (stream_state file) * (ConfigOwned.heap_ids ids *
      (ConfigNumber.errno_at ep final_errno * retained)))%logic (m_phi after) /\
    diagnostics (libc (at_state run j)) = Some log /\ ProductionReadOpen.input_open_observed call run /\
    (status = Int.zero -> ProductionPublicText.public_inputs program cfg (ConfigReadState.phase_tasks phase) ep (m_dry after) /\
      ProductionOutputGuard.stat_loads (m_dry after) info (input_attributes call) /\
      (exists table offset path ofs, ProductionMainRead.output_argument_at call te table offset path ofs (m_dry after) /\
        Mem.valid_block before table /\ Mem.valid_block before path /\ (forall pos, ep <> Vptr path pos)) /\
      (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) /\ parser_channel program run before ep log).
Proof.
  intros Exec Fairly.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & m & fnblock & fn & argv & err & cell & Link & _)]; exact Link. }
  destruct (ProductionReadStat.fair_execution_reaches_read_boundary _ _ _ _ Exec Fairly)
    as (n & ep & m & le & te & cfg & info & Config & Info & In & Out & NoOutput & Heap & Memory & Boundary).
  destruct Memory as (origin & before & globals & cell & stderr & error_text & Loaded & Stderr & Globals & Diag &
    StderrPtr & StderrLoad & Distinct & Initialized & Stack & (eb & eo & ErrAt & ErrLive & ErrPrivate & ErrWritable) &
    (err & ErrLoad) & GlobalBefore & _ & ConfigImage & Cleanup & OutputArgument).
  destruct (main_config_slot _ _ _ _ _ Linked Config Stack) as (CfgFresh & ConfigSpace).
  pose proof (config_zero_loads_from_main _ _ _ Config Initialized) as ConfigZero.
  destruct Boundary as [(NoStream & NoAcquisitions & failed & path & reader_te & Earlier & Fault & Label & PerError) |
    (InputOpened & fb & fd & reader_te & Active & Input & _ & DefaultResult & Stat)].
  { set (k := ProductionMainRead.main_read_cont le te) in *.
    assert (Ready : ProductionReadStat.report_ready call (at_state run n)).
    { eexists. split; [exact Diag |]. split; [reflexivity |].
      destruct stderr; try contradiction. do 2 eexists. reflexivity. }
    destruct (ProductionReadStat.fair_failed_fopen_returns points program call run ep
      (String.string_of_list_ascii (input_path call)) path reader_te k m err n Linked Exec Fairly PerError Ready
      NoOutput Label ErrLoad (ex_intro _ eb (ex_intro _ eo (conj ErrAt ErrWritable))) NoStream)
      as (j & after & Later & Returned & In' & Out' & Closed & Heap' & Acquisitions & Handle & Frame).
    assert (FrameAfter : ClightStackInit.stack_frame (Clight.globalenv program) ProductionMainRead.main_types le before after).
    { intros id ty Local. destruct (Stack _ _ Local) as (slot & Lookup & Fresh & Perm).
      exists slot. split; [exact Lookup|]. split; [exact Fresh|].
      intros ofs Range. apply (proj1 (proj2 Frame)), Perm, Range. }
    assert (Preserved : forall slot, ~ Mem.valid_block before slot ->
      ProductionFileOpen.outside_errno ep slot /\ ~ False).
    { intros slot Fresh. split; [|tauto]. intros position Same.
      rewrite Same in ErrAt. injection ErrAt as <- _. contradiction. }
    assert (CleanAfter : ProductionMainRead.main_cleanup_initialized le te after).
    { eapply ProductionMainRead.main_cleanup_preserved_by_unchanged_memory; [exact Cleanup|exact (proj1 Frame)|].
      intros id slot ty _ Lookup ofs.
      pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup id) as Layout.
      rewrite Lookup in Layout. symmetry in Layout.
      destruct (FrameAfter _ _ Layout) as (p & At & Fresh & _).
      rewrite Lookup in At. injection At as <-. now apply Preserved. }
    assert (Zero : Mem.load Mint64 after cfg 32 = Some (Vlong Int64.zero)).
    { eapply Mem.load_unchanged_on; [exact (proj1 Frame)|intros ofs _; now apply Preserved|].
      exact (proj1 (proj2 (proj2 ConfigZero))). }
    left. exists failed, n, j, ep, m, after, le, te, cfg, info, path, reader_te. cbn zeta.
    split; [lia |]. rewrite In', Out', Heap', In, Out, Heap.
    refine (conj Fault (conj PerError (conj Returned (conj eq_refl (conj eq_refl (conj Closed _)))))).
    refine (conj Handle (conj eq_refl (conj Config (conj Info (conj (ex_intro _ before FrameAfter) _))))).
    exact (conj Distinct (conj CleanAfter (conj Zero (conj Frame (eq_trans Acquisitions NoAcquisitions))))). }
  assert (CfgPrivate : ~ Mem.valid_block globals cfg) by (intro Valid; exact (CfgFresh (GlobalBefore _ Valid))).
  assert (CfgErr : cfg <> eb) by (intro Same; subst eb; contradiction).
  subst ep.
  set (initial := ConfigLineInput.input_stream (input_image call) false false) in *.
  set (file := open_input (root_pid call) (Vptr fb Ptrofs.zero) fd (input_attributes call) initial) in *.
  set (log := ProcessDiagnostics.diagnostic_stream (root_pid call) stderr [] [] [] error_text) in *.
  set (k := ProductionMainRead.main_read_cont le te) in *.
  pose proof (main_caller_slices_owned _ _ _ _ _ _ _ _ Cleanup Distinct Stack Config ErrLive GlobalBefore) as [Pairs Extra].
  destruct OutputArgument as (Loader & table & offset & target & path_ofs & Argument & Private).
  pose proof Argument as (_ & Word & _ & path_block & path_pos & Address & PathBytes).
  injection Address as <- <-.
  set (arg_slices := output_argument_slices call table offset target path_ofs).
  assert (ArgBlock : forall s, List.In s arg_slices -> fst (slice_start s) = table \/ fst (slice_start s) = target).
  { intros s [<- | [<- | []]]; cbn [slice_at slice_start fst]; auto. }
  assert (ArgumentPairs : ForallOrdPairs disjoint_slices arg_slices).
  { constructor; [constructor; [|constructor]|constructor; constructor].
    eapply pointer_and_bytes_disjoint with (bytes := map byte_of_ascii (output_path call) ++ [Byte.zero]);
      [exact Word|].
    rewrite map_app, map_map. exact PathBytes. }
  assert (CallerPairs : ForallOrdPairs disjoint_slices
    (main_caller_slices (Clight.globalenv program) le ++ arg_slices)).
  { apply pairwise_slices_app; [exact Pairs|exact ArgumentPairs|].
    intros main_slice arg_slice Main Arg. apply different_slice_blocks.
    specialize (Extra main_slice Main). destruct (slice_start main_slice) as [main_block pos].
    destruct Extra as (_ & _ & _ & _ & _ & Fresh).
    cbn [fst]. intros Same. subst main_block. apply Fresh. exact (proj1 (Private _ (ArgBlock _ Arg))). }
  assert (CallerBytes : forall s, List.In s (main_caller_slices (Clight.globalenv program) le ++ arg_slices) ->
    let '(b, ofs) := slice_start s in
    exists p, slice_permission p (slice_share s) /\ Mem.range_perm m b ofs (ofs + slice_size s) Cur p /\
      b <> cfg /\ b <> eb /\ ~ Mem.valid_block globals b).
  { intros s Listed. apply in_app_or in Listed as [Main|Arg].
    - specialize (Extra s Main). destruct (slice_start s). destruct Extra as (Share & Perm & NotCfg & NotErr & NotGlobal & _).
      exists Freeable. rewrite Share. exact (conj SliceFreeable (conj Perm (conj NotCfg (conj NotErr NotGlobal)))).
    - destruct (Private _ (ArgBlock s Arg)) as (Old & NotGlobal & NotErrno).
      assert (NotConfig : fst (slice_start s) <> cfg) by (intro Same; rewrite Same in Old; contradiction).
      assert (NotErr : fst (slice_start s) <> eb).
      { intros Same. apply (NotErrno eo). now rewrite Same. }
      destruct Arg as [<- | [<- | []]]; exists Readable; split; [exact SliceReadable| |exact SliceReadable|].
      + split; [exact (proj1 (Mem.load_valid_access _ _ _ _ _ Word))|auto].
      + split; [eapply Mem.loadbytes_range_perm; exact PathBytes|auto]. }
  set (extra := main_caller_storage (Clight.globalenv program) le m).
  set (args_owned := fold_right_sepcon (map (slice_predicate m) arg_slices)).
  set (keep_stack := ((trace_storage (Vptr eb eo) * initial_config_padding cfg) * ((extra * args_owned) * TT))%logic).
  assert (Room : (TT * TT)%logic = (TT : mpred)).
  { apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). }
  destruct (reader_call_storage_from_memory _ _ _ _ _ _ _ _ file log 0%nat
    (main_caller_slices (Clight.globalenv program) le ++ arg_slices) Linked Loaded Stderr Globals CfgPrivate ErrPrivate CfgErr
    ConfigSpace ConfigZero ErrWritable ErrLoad StderrLoad StderrPtr CallerPairs CallerBytes)
    as (jm & wb & label & fmt & close_label & Dry & _ & Empty & Symbols & EndSymbols & NulSymbol & Report & CloseLabel & Own).
  rewrite map_app, fold_right_sepcon_app in Own.
  change (ProductionReaderLoop.reader_call_storage (Vptr cfg Ptrofs.zero) (parser_globals program) (Vptr eb eo)
    file log 0 1 wb label fmt [] err
    (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) * keep_stack)%logic (m_phi jm)) in Own.
  right. destruct Stat as [(Parser & StatLoads) | (failed & diagnostic & Earlier & Fault & Site & PerError)].
  - assert (At : ProductionReaderDelay.reader_number_current call run (Vptr eb eo) file log [] n
      (MainReadParser.parser_callstate (stream_pointer file) (Vptr cfg Ptrofs.zero) reader_te k (m_dry jm))).
    { split; [now rewrite Dry|]. exact (conj NoOutput (conj Active (conj Diag Heap))). }
    destruct (ProductionReaderClose.fair_read_input_completes_parser_and_close points program call run (Vptr eb eo)
      file log reader_te k jm cfg Ptrofs.zero (parser_globals program) wb label fmt close_label 0%nat 1%nat [] err
      keep_stack n Linked Exec Fairly eq_refl I eq_refl Input CloseLabel Symbols Report
      NulSymbol EndSymbols ltac:(discriminate) Empty Own At)
      as (j & result & close & phase & reply & closed_file & log' & final_errno & after & _ & _ & Returned & FinalIn &
        FinalOut & Closed & FinalIds & FinalHandle & Classified & Parsed & ParsedImage & HeapAfter & Resources & FinalLog).
    exists j, (Vptr eb eo), le, te, cfg, info, result, close, phase, reply, closed_file, log', final_errno, after,
      wb, label, fmt, close_label, before, m. cbn zeta in *.
    rewrite FinalIn, FinalOut, In, Out.
    split; [exact Config|]. split; [exact Info|]. split; [exact Stack|].
    split; [exact Distinct|]. split; [exact Cleanup|].
    refine (conj Returned (conj eq_refl (conj eq_refl (conj Closed (conj FinalHandle (conj FinalIds _)))))).
    refine (conj Classified (conj Parsed (conj HeapAfter (conj _ (conj FinalLog (conj InputOpened _)))))).
    + eapply WritevMemory.use_derives; [|exact Resources].
      rewrite <- Room.
      unfold ProcessInputClose.closed_input_frame, ProductionReaderClose.caller_after_close_resources,
        ProductionReaderClose.caller_config_frame, keep_stack.
      cbn [errno_cell app]. fold extra. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    + intros Success. split.
      { eapply ProductionPublicText.parsed_inputs; [exact Linked|exact Loaded|exact Stderr|exact Globals| |exact ConfigImage|exact CfgErr|exact ErrPrivate| |].
        - intro Live. apply CfgFresh. now apply GlobalBefore.
        - eapply Mem.perm_valid_block. exact (proj1 ErrWritable (Ptrofs.unsigned eo) ltac:(cbn; lia)).
        - rewrite <- Dry. exact (ParsedImage Success). }
      split.
      * eapply input_info_from_caller_slice with (R := TT); [exact Linked|exact Info|exact StatLoads|].
        eapply WritevMemory.use_derives; [|exact Resources].
        unfold ProcessInputClose.closed_input_frame, ProductionReaderClose.caller_after_close_resources,
          ProductionReaderClose.caller_config_frame, keep_stack.
        fold extra. rewrite <- (f_equal (fun tail => (extra * tail)%logic) Room).
        cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
      * split.
        -- exists table, offset, target, path_ofs. split.
           ++ eapply output_argument_from_slices with (R := TT); [exact Argument|].
              fold arg_slices args_owned. eapply WritevMemory.use_derives; [|exact Resources].
              unfold ProcessInputClose.closed_input_frame, ProductionReaderClose.caller_after_close_resources,
                ProductionReaderClose.caller_config_frame, keep_stack.
              rewrite <- (f_equal (fun tail => (args_owned * tail)%logic) Room).
              cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
           ++ split; [apply Private; now left|].
              destruct (Private target (or_intror eq_refl)) as (Old & _ & Apart). exact (conj Old Apart).
        -- split; [intros b ofs Equal; injection Equal as <- _; exact ErrLive|].
           split; [eexists; eassumption|]. exists cell. split; [exact Stderr|].
           assert (CellValid : Mem.valid_block globals cell).
           { eapply Genv.find_symbol_not_fresh; [exact Loaded|].
             rewrite ProductionStartup.loader_preserves_identifiers. exact Stderr. }
           split; [exact (GlobalBefore _ CellValid)|]. split.
           ++ intros pos Eq. injection Eq as E _. subst eb. contradiction.
           ++ split; [exists n,log; exact (conj Diag Loader)|]. intros id b Found. apply GlobalBefore.
              eapply Genv.find_symbol_not_fresh; [exact Loaded|].
              rewrite ProductionStartup.loader_preserves_identifiers. exact Found.
  - assert (Listed : List.In (ProductionReadStat.stat_error_label, ConfigWords.bytes "stat input"%string) reader_literal_texts).
    { unfold reader_literal_texts. apply in_or_app. right. now right; left. }
    destruct (linked_reader_literal_contents _ _ _ _ _ _ Linked Loaded Stderr Globals Listed)
      as (stat_label & Found & _ & _ & Text).
    assert (stat_label = diagnostic) as -> by congruence.
    set (ep := Vptr eb eo) in *.
    assert (Ready : ProductionReadStat.report_ready call (at_state run n)).
    { exists log. split; [exact Diag|]. split; [reflexivity|].
      change (isptr stderr) in StderrPtr. destruct stderr; try contradiction. do 2 eexists. reflexivity. }
    assert (Writable : exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable).
    { exists eb, eo. exact (conj eq_refl ErrWritable). }
    destruct (ProductionReadStat.fair_failed_fstat_requests_close points program call run ep (Vptr diagnostic Ptrofs.zero)
        file reader_te k m err fb Ptrofs.zero n Linked Exec Fairly PerError Ready NoOutput Text ErrLoad
        Writable Active eq_refl Input)
      as (at_close & m' & error & prior & attempt & emitted & Later & AtClose & In' & Out' & Open & Alloc & _ & NoHandle
        & Prior & Log' & Errno & _).
    assert (prior = log) as -> by congruence. subst m.
    set (log' := ProcessDiagnostics.after_end_report log attempt emitted) in *.
    set (gv := parser_globals program) in *.
    set (cfg_addr := Vptr cfg Ptrofs.zero) in *.
    set (close_msg := cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero)) in *.
    set (keep := ProductionReaderClose.caller_config_frame cfg_addr gv ConfigReadPrefix.BeforeHeader None
      (ProcessDiagnostics.stderr_pointer log) wb label fmt keep_stack).
    set (token := ConfigGetlineCall.input_stream_at 0 (stream_pointer file) (stream_state file)).
    assert (Frame : (ConfigNumber.errno_at ep err * (StdioToken.stdio_at 1 (ProcessDiagnostics.stderr_pointer log) log *
      (ConfigOwned.heap_ids [] * (token * (close_msg * keep)))))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold keep, token, ProductionReaderLoop.reader_call_storage,
        ProductionReaderLoop.reader_final_resources, ProductionReaderClose.caller_config_frame,
        ProductionReaderLine.reader_diag_frame. cbn [ProductionReaderLine.reader_result_cells].
      cancel; try apply VST.msl.seplog.derives_refl. }
    set (reporting := process None ep (Running
      (ProductionReadStat.stat_error_request (Vptr diagnostic Ptrofs.zero) reader_te k (m_dry jm)))).
    destruct (DiagnosticHeap.report_errno_realizes_heap jm reporting error m' 1 log log' [] err
      (token * (close_msg * keep))%logic Empty Frame Errno) as (reported & ReportDry & ReportHeap & ReportOwn).
    subst m'.
    set (reported_errno := match error with None => err | Some e => Int.repr e end) in *.
    assert (ReportPtr : exists b ofs, ProcessDiagnostics.stderr_pointer log' = Vptr b ofs).
    { change (isptr stderr) in StderrPtr. change (exists b ofs, stderr = Vptr b ofs).
      destruct stderr; try contradiction. do 2 eexists. reflexivity. }
    assert (Closing : ProcessInputClose.close_input_frame
      (process None ep (Running (ProductionReadStat.stat_failure_close_request (stream_pointer file) reader_te k (m_dry reported))))
      0 (stream_pointer file) (stream_state file) reported_errno []
      (close_msg * (StdioToken.stdio_at 1 (ProcessDiagnostics.stderr_pointer log') log' * keep))%logic (m_phi reported)).
    { eapply WritevMemory.use_derives; [|exact ReportOwn]. unfold ProcessInputClose.close_input_frame, token.
      replace (ProcessDiagnostics.stderr_pointer log') with (ProcessDiagnostics.stderr_pointer log) by reflexivity.
      change (errno_cell reporting) with ep. cbn [errno_cell]. cancel; try apply VST.msl.seplog.derives_refl. }
    destruct (ProductionReaderEntry.fair_read_input_closes points program call run ep file log' reader_te k Int.mone
      reported 0 1 reported_errno Ers close_label keep at_close Linked Exec Fairly AtClose NoHandle Open eq_refl Log'
      ltac:(exists fb, Ptrofs.zero; reflexivity) eq_refl ReportPtr CloseLabel readable_Ers DefaultResult
      ltac:(now rewrite Alloc, Heap) ltac:(now rewrite Alloc, Heap))
      as (closed_at & close & code & after & j & final_log & final_errno & _ & _ & _ & _ & FinalHeap & Resources & Returned
        & Closed & FinalIds & FinalIn & FinalOut & FinalHandle & FinalLog & SamePointer & _).
    rewrite Alloc, Heap in FinalHeap, Resources, FinalIds.
    exists j, ep, le, te, cfg, info, Int.mone, close, ConfigReadPrefix.BeforeHeader, None, file, final_log, final_errno,
      after, wb, label, fmt, close_label, before, (m_dry jm).
    cbn zeta. rewrite FinalIn, FinalOut, In', Out', In, Out.
    assert (Classified : ProductionReaderEnd.reader_finished_ok run initial
      (ProductionReaderClose.read_input_final_result Int.mone close) ConfigReadPrefix.BeforeHeader).
    { replace (ProductionReaderClose.read_input_final_result Int.mone close) with Int.mone by now destruct close.
      right. split; [reflexivity|]. split; [|now exists []].
      right. exists failed, (ExternalEvent (root_pid call) ExternalFailed). exact (conj Fault I). }
    split; [exact Config|]. split; [exact Info|]. split; [exact Stack|].
    split; [exact Distinct|]. split; [exact Cleanup|].
    refine (conj Returned (conj eq_refl (conj eq_refl (conj Closed (conj FinalHandle (conj FinalIds _)))))).
    refine (conj Classified (conj (fun _ => eq_refl) (conj FinalHeap (conj _ (conj FinalLog (conj InputOpened _)))))).
    + eapply WritevMemory.use_derives; [|exact Resources]. unfold ProcessInputClose.closed_input_frame,
        ProductionReaderClose.caller_after_close_resources, keep, ProductionReaderClose.caller_config_frame, keep_stack.
      rewrite SamePointer.
      replace (ProcessDiagnostics.stderr_pointer log') with (ProcessDiagnostics.stderr_pointer log) by reflexivity.
      cbn [errno_cell]. fold cfg_addr extra.
      rewrite <- (f_equal (fun tail => (extra * tail)%logic) Room).
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    + destruct close; discriminate.
Qed.
