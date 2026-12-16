From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import ClightControl MainClight MainWait MainIpcReturn ProcessCore ProcessSequential ProcessLinuxFile
  ProductionExecution ProductionReportSites ProductionMainLiterals.
From SemFlow Require ClightLocal MainClose MainIpcEntry MainMmap ProcessPrivateStore ProductionMainRead
  ProductionMainSignal ProductionReadStat ProgramLink.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation code := MainMmap.linked_main.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition denied_regs le te b cap := PTree.set _t'23 (Vint Int.mone) (MainIpcReturn.returned_temps outer le te b cap Int.mone).
Definition denied_tail := Kseq MainIpcReturn.after_guard outer.
Definition denied_cont le ts := Kcall None code le ts (Kseq (Sgoto _cleanup) denied_tail).
Definition denied_message p le ts m := Callstate ProductionReadStat.perror_external [text_ptr p ___stringlit_22]
  (denied_cont le ts) m.
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Lemma perror_site_control program f le te k id len : ProgramLink.linked = Some program ->
  PTree.get _perror le = None -> PTree.get (MainMmap.main_rename id) le = None ->
  Genv.find_symbol (globalenv program) (MainMmap.main_rename id) = Some (text_block program id) ->
  control_path (globalenv program) (State f (error_site id len) k le te)
    (Callstate ProductionReadStat.perror_external [text_ptr program id] (Kcall None f le te k)).
Proof.
  intros Link Local Fn Symbol. destruct ProductionReadStat.generated_read_stat_sites as [_ Sites].
  rewrite Link in Sites. destruct Sites as (_ & _ & Perror).
  eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
  split; [intro m|split; intro; split; reflexivity].
  destruct (ProductionMainSignal.linked_function_value program le te m _perror [MainInput.path_type] tvoid cc_default _ Local Perror)
    as (b & Function & Callee).
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero) (tyargs := [MainInput.path_type])
    (tyres := tvoid) (cconv := cc_default); [reflexivity|exact Function| |exact Callee|reflexivity].
  eapply eval_Econs with (v1 := text_ptr program id); [|reflexivity|constructor].
  eapply eval_Elvalue with (loc := text_block program id) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma control_perror_site program f le te k m id len : ProgramLink.linked = Some program ->
  PTree.get _perror le = None -> PTree.get (MainMmap.main_rename id) le = None ->
  Genv.find_symbol (globalenv program) (MainMmap.main_rename id) = Some (text_block program id) ->
  unchanged_c_steps (globalenv program) (State f (error_site id len) k le te m)
    (Callstate ProductionReadStat.perror_external [text_ptr program id] (Kcall None f le te k) m).
Proof.
  intros Link Local Fn Symbol. apply control_path_at. exact (perror_site_control _ _ _ _ _ _ _ Link Local Fn Symbol).
Qed.

Lemma denied_guard p le te b cap rb m : ProgramLink.linked = Some p ->
  PTree.get _run le = Some (rb,MainClose.t_run) -> PTree.get _perror le = None ->
  PTree.get (MainMmap.main_rename ___stringlit_22) le = None ->
  Genv.find_symbol (globalenv p) (MainMmap.main_rename ___stringlit_22) = Some (text_block p ___stringlit_22) ->
  Mem.load Mint32 m rb 8 = Some (Vint Int.mone) ->
  unchanged_c_steps (globalenv p)
    (State code MainIpcEntry.after_create outer le (MainIpcReturn.returned_temps outer le te b cap Int.mone) m)
    (denied_message p le (denied_regs le te b cap) m).
Proof.
  intros Link Run Perror Slot Symbol Load.
  change MainIpcEntry.after_create with (Ssequence (Ssequence MainIpcReturn.save_semid MainIpcReturn.semid_guard) MainIpcReturn.after_guard).
  do 2 seq. control ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone);
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.repr 8) (bf := Full);
    [eapply MainIpcReturn.eval_semid_lhs; eassumption|eapply deref_loc_value with (chunk := Mint32); [reflexivity|exact Load]]).
  skip. control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  change MainIpcReturn.semid_failure with (Ssequence (error_site ___stringlit_22 22) (Sgoto _cleanup)). seq.
  exact (control_perror_site p code le (denied_regs le te b cap) (Kseq (Sgoto _cleanup) denied_tail) m
    ___stringlit_22 22 Link Perror Slot Symbol).
Qed.

Lemma errno_after_semid m after rb eb eo old :
  Mem.store Mint32 m rb 8 (Vint Int.mone) = Some after ->
  Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint old) -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  exists v, Mem.load Mint32 after eb (Ptrofs.unsigned eo) = Some (Vint v).
Proof.
  intros Store Load [z Align]. change (Ptrofs.unsigned eo = z * 4) in Align.
  destruct (Pos.eq_dec eb rb) as [->|Ne].
  - destruct (Z.eq_dec (Ptrofs.unsigned eo) 8) as [->|Ne].
    + exists Int.mone. rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
    + exists old. rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact Load|right; cbn [size_chunk]; lia].
  - exists old. rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact Load|now left].
Qed.

Theorem failed_create_path p le te rb cap jm view eb eo old F :
  let b := shared_block view in let args := MainClose.run_args Tsh (ptr rb) (ptr b) Int.mone in
  ProgramLink.linked = Some p -> PTree.get _run le = Some (rb,MainClose.t_run) ->
  PTree.get _perror le = None -> PTree.get (MainMmap.main_rename ___stringlit_22) le = None ->
  Genv.find_symbol (globalenv p) (MainMmap.main_rename ___stringlit_22) = Some (text_block p ___stringlit_22) ->
  rb <> b -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  Mem.load Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) = Some (Vint old) ->
  (align_chunk Mint32 | Ptrofs.unsigned eo) -> (args * F)%logic (m_phi jm) ->
  exists ready v, import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (Vint v) /\ (args * F)%logic (m_phi ready) /\
    Smallstep.star ordinary_view_step (globalenv p)
      (Returnstate (Vint Int.mone) (MainIpcEntry.create_cont outer le te b cap) (m_dry jm),Some view) E0
      (denied_message p le (denied_regs le te b cap) (m_dry ready),Some view).
Proof.
  intros b args Linked Run Perror Slot Symbol Private Imported Read Align Owned.
  destruct (MainIpcReturn.store_run_semid jm rb _ Int.mone Int.mone F Owned) as (ready & Store & Frame).
  destruct (errno_after_semid _ _ _ _ _ _ Store Read Align) as (v & Err).
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Imported Private Store) as Sync.
  pose proof (shared_snapshot_round_trip _ _ _ Imported) as Export.
  pose proof (shared_snapshot_round_trip _ _ _ Sync) as ExportReady.
  assert (Load : Mem.load Mint32 (m_dry ready) rb 8 = Some (Vint Int.mone)) by
    (rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity).
  pose proof (denied_guard p le te b cap rb (m_dry ready) Linked Run Perror Slot Symbol Load) as Guard.
  pose proof (unchanged_c_steps_view _ _ _ _ Guard Sync) as Tail.
  exists ready,v. refine (conj Sync (conj Err (conj Frame _))).
  do 2 (eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity];
    [eapply OrdinaryViewStep with (synchronized := m_dry jm);
      [exact Imported | first [apply ClightLocal.step_returnstate | apply ClightLocal.step_skip_seq] | exact Export] |]).
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
  - eapply OrdinaryViewStep with (synchronized := m_dry jm).
    + exact Imported.
    + unfold MainIpcEntry.store_semid. eapply ClightLocal.step_assign with (loc := rb) (ofs := Ptrofs.repr 8)
        (bf := Full) (v2 := Vint Int.mone) (v := Vint Int.mone).
      * eapply MainIpcReturn.eval_semid_lhs; eassumption.
      * apply eval_Etempvar, PTree.gss.
      * reflexivity.
      * eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
    + exact ExportReady.
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [|exact Tail | reflexivity].
    apply OrdinaryViewStep with (synchronized := m_dry ready); [exact Sync | apply ClightLocal.step_skip_seq | exact ExportReady].
Qed.
