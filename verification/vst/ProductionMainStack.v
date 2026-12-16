From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import MainClight ProductionMainChildren.
From SemFlow Require ClightStackInit InitialMemoryFrame MainClose MainInput MainReapFinish MainWait
  ProductionMainRead ProductionSignalSetup ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition stack_with_flag le b cfg run flag sid yes :=
  (memory_block Tsh 3080 (ptr cfg) * (MainClose.run_args Tsh (ptr run) (ptr b) sid *
    (MainReapFinish.reaped_flag flag yes * (main_aux b le * TT))))%logic.

Definition main_stack le b cfg run flag sid := stack_with_flag le b cfg run flag sid true.

Local Lemma stack_types : PTree.elements ProductionMainRead.main_types =
  [(_config, MainInput.t_config); (_input_info, MainInput.t_stat); (_action, ProductionSignalSetup.action_type);
    (_all_reaped, tbool); (_run, MainClose.t_run)].
Proof. vm_compute. reflexivity. Qed.
Local Lemma stack_sizes : match ProgramLink.linked with Some p =>
  let size := @Ctypes.sizeof (globalenv p) in
  size MainInput.t_config = 3080 /\ size MainInput.t_stat = 128 /\
  size ProductionSignalSetup.action_type = 152 /\ size MainClose.t_run = 16 | None => False end.
Proof. vm_compute. repeat split. Qed.
Local Lemma freeable jm b n : 0 <= n -> (memory_block Tsh n (ptr b) * TT)%logic (m_phi jm) ->
  Mem.range_perm (m_dry jm) b 0 n Cur Freeable.
Proof.
  intros Pos (w & rest & J & Block & _).
  pose proof (InitialMemoryFrame.full_memory_block_range_perm jm w b Ptrofs.zero n (ex_intro _ rest J) Pos Block) as Perm.
  now rewrite Ptrofs.unsigned_zero, Z.add_0_l in Perm.
Qed.

Local Lemma room : (TT * TT)%logic = (TT : mpred).
Proof. apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). Qed.
Local Ltac keep := cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Theorem free_stack_with_flag p le b cfg run flag sid yes jm :
  ProgramLink.linked = Some p -> main_layout le ->
  PTree.get _run le = Some (run, MainClose.t_run) -> PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _all_reaped le = Some (flag, tbool) -> stack_with_flag le b cfg run flag sid yes (m_phi jm) ->
  exists after, Mem.free_list (m_dry jm) (blocks_of_env (globalenv p) le) = Some after.
Proof.
  intros Link Layout Run Config Flag Own. pose proof stack_sizes as Sizes. rewrite Link in Sizes.
  cbn zeta in Sizes. destruct Sizes as (C & ISz & A & R).
  assert (Slots : (main_aux b le * TT)%logic (m_phi jm)).
  { rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold stack_with_flag. keep. }
  destruct Slots as (w & rest & Join & (action & info & [(Action & Info & Distinct & _) Aux]) & _).
  assert (Both : ((memory_block Tsh 152 (ptr action) * memory_block Tsh 128 (ptr info)) * TT)%logic (m_phi jm)).
  { exists w, rest. exact (conj Join (conj Aux I)). }
  eapply ClightStackInit.free_stack_frame with (before := Mem.empty); [exact Layout|exact Distinct|].
  intros id ty Found. apply PTree.elements_correct in Found. rewrite stack_types in Found.
  assert (Fresh : forall x, ~ Mem.valid_block Mem.empty x).
  { intro x. change (~ (x < 1)%positive). lia. }
  destruct Found as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as <- <-.
  - exists cfg. split; [exact Config|]. split; [apply Fresh|]. rewrite C. apply freeable; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold stack_with_flag. keep.
  - exists info. split; [exact Info|]. split; [apply Fresh|]. rewrite ISz. apply freeable; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Both]. keep.
  - exists action. split; [exact Action|]. split; [apply Fresh|]. rewrite A. apply freeable; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Both]. keep.
  - exists flag. split; [exact Flag|]. split; [apply Fresh|]. change (Mem.range_perm (m_dry jm) flag 0 1 Cur Freeable). apply freeable; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold stack_with_flag, MainReapFinish.reaped_flag.
    sep_apply (data_at_memory_block Tsh tbool (Val.of_bool yes) (ptr flag)). change (sizeof tbool) with 1. keep.
  - exists run. split; [exact Run|]. split; [apply Fresh|]. rewrite R. apply freeable; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold stack_with_flag, MainClose.run_args.
    sep_apply (data_at_memory_block Tsh MainClose.t_run (ptr b,Vint sid) (ptr run)). change (sizeof MainClose.t_run) with 16. keep.
Qed.

Theorem free_main_stack p le b cfg run flag sid jm :
  ProgramLink.linked = Some p -> main_layout le ->
  PTree.get _run le = Some (run, MainClose.t_run) -> PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _all_reaped le = Some (flag, tbool) -> main_stack le b cfg run flag sid (m_phi jm) ->
  exists after, Mem.free_list (m_dry jm) (blocks_of_env (globalenv p) le) = Some after.
Proof. exact (free_stack_with_flag p le b cfg run flag sid true jm). Qed.
