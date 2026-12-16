From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProcessDiagnostics ProductionExecution ProductionSingleRoot
  ProductionMainOutput ProductionFailureOpen ProductionTraceStorage ProductionDiagnosticFrame ProductionStreamPrefix.
From SemFlow Require ConfigReadReportFrame ConfigNumber ConfigWords InitialMemoryFrame MainInput ProductionFileOpen
  ProductionMainRead ProductionMainReject ProductionSignalSetup ProductionStartupFrame ProductionEmptyCleanup
  ProductionReaderBindings ProductionReaderEntry ProductionOutputGuard ProductionDiagnostics ProgramLink WritevMemory.
Local Open Scope Z_scope.
Local Open Scope logic_derives.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition error_access ep m := ProductionFileOpen.errno_initialized m ep /\
  exists b ofs, ep = Vptr b ofs /\ Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs) Writable.
Definition output_diagnostics program run ep m := trace_image program ep m /\ error_access ep m /\
  exists cell stream, Genv.find_symbol (globalenv program) _stderr = Some cell /\
    ProductionFileOpen.outside_errno ep cell /\ Mem.load Mptr m cell 0 = Some (ptr stream) /\
    current_channel (at_state run O) = Some (root_pid (launch (at_state run O)),ptr stream).

Local Lemma initial_owner points program call run : execution program (linux points) call run ->
  launch (at_state run O) = call.
Proof. intro Exec. exact (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
  (execution_reaches_states _ _ _ _ Exec O))). Qed.

Theorem signal_diagnostics points program call conf records run ep le regs ready info n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  output_diagnostics program run ep ready /\ ProductionFileOpen.outside_errno ep info /\
  ProductionOutputGuard.stat_loads ready info (input_attributes call) /\ input_stream (libc (at_state run n)) = None.
Proof.
  intros Link Exec Context.
  destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & Config & Info & Action &
    Stack & Distinct & Cleanup & Signal & Access & Memory & Status & Input & Output & Closed & NoOutput & Ledger & Heap & Prefix &
    Owned & Image & Stat & ErrOld & Opened & log & ((j & Diag) & cell & Symbol & CellValid & CellOutside & _) & CellOwned).
  destruct (Stack _action ProductionSignalSetup.action_type eq_refl) as (a & Found & Fresh & _).
  rewrite Action in Found. injection Found as <-.
  assert (Separate : forall ofs, ep <> Vptr action ofs) by (intros pos Ptr; exact (Fresh (ErrOld _ _ Ptr))).
  split; [|split; [|exact (conj Stat Closed)]].
  2: { destruct (Stack _input_info MainInput.t_stat eq_refl) as (b & At & Private & _).
       rewrite Info in At. injection At as <-. intros pos Ptr. exact (Private (ErrOld _ _ Ptr)). }
  split.
  - destruct (ProductionMainReject.main_cleanup_registers _ _ _ _ _ Stack Cleanup) as (rb & flag & Run & Flag & _).
    destruct (ProductionStartupFrame.caller_startup_slices program le original action rb flag info Link Action Run Flag Info)
      as (tail & Slices).
    assert (Preserve : ((ConfigNumber.errno_at ep errno * InitialMemoryFrame.dry_slice original Tsh (action,0) 152) *
      (trace_storage ep * TT))%logic (m_phi parsed)).
    { rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
      rewrite Slices. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    destruct (ProductionStartupFrame.startup_preserves_resources _ ready _ _ _ _ _ Separate
      ltac:(eapply Mem.unchanged_on_implies; [exact Memory|intros b z [Safe _] _; exact Safe])
      ltac:(intros; rewrite Access; reflexivity) Preserve) as (jm & eb & eo & Dry & _ & _ & _ & _ & Saved).
    rewrite <- Dry. eapply storage_image with (F := TT); [exact Link|].
    rewrite <- ProductionEmptyCleanup.room. rewrite <- ProductionEmptyCleanup.room at 1. eapply WritevMemory.use_derives; [|exact Saved].
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - split.
    + assert (ErrOwned : (ConfigNumber.errno_at ep errno * TT)%logic (m_phi parsed)).
      { rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
        cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
      destruct (ProductionReaderEntry.errno_owned_access _ _ _ _ ErrOwned) as (Load & b & ofs & Addr & Write).
      split.
      * exists errno. rewrite Addr in Load |- *. eapply Mem.load_unchanged_on; [exact Memory| |exact Load].
        intros z _ Eq. subst b. contradiction (Separate ofs).
      * exists b,ofs. split; [exact Addr|]. unfold Mem.valid_access,Mem.range_perm,Mem.perm. now rewrite Access.
    + pose proof (run_channel _ _ _ _ j Exec) as Channel.
      unfold current_channel at 1 in Channel. rewrite Diag in Channel.
      destruct (proj1 Exec) as [_ (globals & m & main & fn & argv & addr & stderr & H)].
      repeat match type of H with _ /\ _ => destruct H as [_ H] end.
      destruct H as (stream & text & _ & _ & Libc & _).
      assert (Ptr : stderr_pointer log = ptr stream).
      { unfold current_channel in Channel. rewrite Libc in Channel. injection Channel as _ P. exact P. }
      exists cell,stream. refine (conj Symbol (conj CellOutside (conj _ _))).
      * assert (Addr : ProductionReaderBindings.parser_globals program ConfigClight._stderr = ptr cell).
        { unfold ProductionReaderBindings.parser_globals. change (match Genv.find_symbol (globalenv program) _stderr with
            Some b => ptr b | None => Vundef end = ptr cell). now rewrite Symbol. }
        pose proof (ConfigReadReportFrame.load_stderr_cell parsed _ cell (stderr_pointer log) _ ltac:(rewrite Ptr; exact I) Addr CellOwned) as Load.
        rewrite Ptr in Load. cbn [Mem.loadv] in Load. rewrite Ptrofs.unsigned_zero in Load.
        eapply Mem.load_unchanged_on; [exact Memory| |exact Load]. intros z _ Eq. subst cell. contradiction.
      * rewrite (initial_owner _ _ _ _ Exec). unfold current_channel. rewrite Libc. reflexivity.
Qed.

Lemma error_block_live ep m : error_access ep m -> forall b ofs, ep = Vptr b ofs -> Mem.valid_block m b.
Proof.
  intros (_ & b & ofs & -> & Write) b' ofs' Eq. injection Eq as <- _.
  exact (Mem.perm_valid_block _ _ _ _ _ (proj1 Write (Ptrofs.unsigned ofs) ltac:(cbn; lia))).
Qed.

Lemma diagnostic_frame program run ep m after writes : output_diagnostics program run ep m ->
  ProductionFileOpen.input_memory_frame ep writes m after ->
  (forall b, writes b -> ~ Mem.valid_block m b) -> output_diagnostics program run ep after.
Proof.
  intros ((Loaded & Image) & (Init & eb & eo & Err & Write) & cell & stream & Symbol & Apart & Read & Channel)
    (Same & Perm & Report) New.
  split.
  - split; [exact Loaded|]. intros id Listed. destruct (Image _ Listed) as (Found & Valid & Diff & Bytes).
    refine (conj Found (conj (Mem.valid_block_unchanged_on _ _ _ _ Same Valid) (conj Diff _))).
    intros globals Boot data Start. eapply Mem.loadbytes_unchanged_on; [exact Same| |exact (Bytes _ Boot _ Start)].
    intros z _. split; [intros ofs Addr; exact (Diff _ _ Addr eq_refl)|intros W; exact (New _ W Valid)].
  - split.
    + split.
      * apply Report; [|exact Init]. intros b W ofs Addr. apply (New b W).
        exact (error_block_live _ _ (conj Init (ex_intro _ eb (ex_intro _ eo (conj Err Write)))) _ _ Addr).
      * exists eb,eo. refine (conj Err (conj _ (proj2 Write))). intros z R. exact (Perm _ _ _ (proj1 Write _ R)).
    + exists cell,stream. refine (conj Symbol (conj Apart (conj _ Channel))).
      eapply Mem.load_unchanged_on; [exact Same| |exact Read]. intros z R. split; [exact Apart|].
      intro W. apply (New cell W). exact (Mem.perm_valid_block _ _ _ _ _ (proj1 (Mem.load_valid_access _ _ _ _ _ Read) _ R)).
Qed.

Lemma allocation_frame ep m allocated slot : Mem.alloc m 0 128 = (allocated,slot) ->
  ProductionFileOpen.input_memory_frame ep (fun _ => False) m allocated.
Proof.
  intros Alloc. split; [eapply Mem.alloc_unchanged_on; exact Alloc|].
  split; [intros; eapply Mem.perm_alloc_1; eassumption|].
  intros _ (e & Load). exists e. destruct ep; cbn [Mem.loadv] in *; try discriminate Load.
  eapply Mem.load_unchanged_on; [eapply Mem.alloc_unchanged_on; exact Alloc|intros; exact I|exact Load].
Qed.

Theorem active_output_stream points program call run n ep st :
  execution program (linux points) call run -> output_root call ep st (at_state run n) ->
  output_diagnostics program run ep (state_mem st) ->
  exists cell stream log, Genv.find_symbol (globalenv program) _stderr = Some cell /\
    Mem.load Mptr (state_mem st) cell 0 = Some (ptr stream) /\
    Mem.valid_pointer (state_mem st) stream 0 = true /\ diagnostics (libc (at_state run n)) = Some log /\
    stderr_owner log = root_pid call /\ stderr_pointer log = ptr stream.
Proof.
  intros Exec Root (_ & _ & cell & stream & Symbol & _ & Read & Channel).
  destruct (output_stream_valid _ _ _ _ _ _ _ _ Exec Root) as (b & At & Valid).
  rewrite (initial_owner _ _ _ _ Exec) in Channel.
  pose proof (run_channel _ _ _ _ n Exec) as Same. rewrite Channel,At in Same. injection Same as ->.
  unfold current_channel in At. destruct (diagnostics _) as [log|] eqn:Log; [|discriminate At].
  injection At as Owner Pointer. exists cell,stream,log. exact (conj Symbol (conj Read (conj Valid (conj eq_refl (conj Owner Pointer))))).
Qed.
