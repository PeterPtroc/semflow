From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential.
From SemFlow Require ClightControl ClightLocal ConfigActors ConfigClight ConfigOwned ConfigWords MainChildCounts MainChildEntry MainClose MainIpcReturn.
From SemFlow Require ProcessLinuxFile ProgramLink ScalarStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.

Local Definition code := MainIpcReturn.linked_run_children.
Local Definition config_type := MainClose.t_config.
Definition counter i := Vlong (Int64.repr i).
Local Definition actor_count_expr := Efield (Ederef (Etempvar _config (tptr config_type)) config_type) _actor_count tulong.
Local Definition test_index := Ebinop Olt (Etempvar _i tulong) (Etempvar _t'27 tulong) tint.
Local Definition test_iteration := Ssequence (Sset _t'27 actor_count_expr) (Sifthenelse test_index Sskip Sbreak).
Local Definition init_index := Sset _i (Ecast (Econst_int Int.zero tint) tulong).
Definition bump_index := Sset _i (Ebinop Oadd (Etempvar _i tulong) (Econst_int Int.one tint) tulong).
Definition fork_symbol := Evar _fork (Tfunction [] tint cc_default).
Definition fork_external : Clight.fundef := Ctypes.External
  (EF_external "fork" (mksignature [] AST.Xint cc_default)) [] tint cc_default.
Definition save_pid := Sset _pid (Etempvar _t'1 tint).
Definition spawn_tail :=
  match MainChildCounts.after_count_setup with
  | Ssequence (Ssequence _ (Sloop (Ssequence _ (Ssequence _ tail)) _)) _ => tail
  | _ => Sskip
  end.
Definition reap_tail :=
  match MainChildCounts.after_count_setup with Ssequence _ tail => tail | _ => Sskip end.
Definition spawn_case := Ssequence (Ssequence (Scall (Some _t'1) fork_symbol []) save_pid) spawn_tail.
Definition spawn_body := Ssequence test_iteration spawn_case.
Definition spawn_loop := Sloop spawn_body bump_index.
Definition spawn_iter_cont k := Kloop1 spawn_body bump_index k.
Definition fork_cont k ve te := Kcall (Some _t'1) code ve te (Kseq save_pid (Kseq spawn_tail (spawn_iter_cont k))).
Definition tested_temps te count := PTree.set _t'27 (counter count) te.
Definition fork_callstate k ve te m := Callstate fork_external [] (fork_cont k ve te) m.

Local Lemma spawn_statement :
  MainChildCounts.after_count_setup = Ssequence (Ssequence init_index spawn_loop) reap_tail.
Proof. reflexivity. Qed.

Local Definition count_member ge :=
  match PTree.get _Config (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _actor_count (co_members co) = OK (24, Full)
  | None => False
  end.
Local Lemma linked_actor_count_layout :
  match ProgramLink.linked with Some program => count_member (globalenv program) | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Lemma linked_fork_symbol :
  match ProgramLink.linked with
  | Some program => exists fn, Genv.find_symbol (globalenv program) _fork = Some fn /\
      Genv.find_funct_ptr (globalenv program) fn = Some fork_external
  | None => False
  end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Lemma load_actor_count jm cfg count F :
  app_pred (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F) (m_phi jm) ->
  Mem.load Mint64 (m_dry jm) cfg 24 = Some (counter count).
Proof.
  intro Owned. unfold ConfigActors.actor_count in Owned.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh ConfigOwned.t_config
    [StructField ConfigClight._actor_count] (ConfigOwned.size_word count) (Vptr cfg Ptrofs.zero)) Owned)
    as (part & rest & _ & [Field _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Field.
  change (app_pred (data_at Tsh tulong (counter count) (Vptr cfg (Ptrofs.repr 24)) * F) (m_phi jm)) in Owned.
  exact (ScalarStore.load_owned_scalar jm tulong Mint64 (Vptr cfg (Ptrofs.repr 24)) (counter count) _ (counter count)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

Local Lemma eval_actor_count ge ve te m cfg count :
  count_member ge -> te ! _config = Some (Vptr cfg Ptrofs.zero) -> Mem.load Mint64 m cfg 24 = Some (counter count) ->
  @Clight.eval_expr ge ve te m actor_count_expr (counter count).
Proof.
  intros Layout Config Load. unfold count_member in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Found; [|contradiction].
  eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr 24) (bf := Full).
  - change (Ptrofs.repr 24) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 24)).
    eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 24) (co := co);
      [|reflexivity | exact Found | exact Layout].
    eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Ederef. now apply eval_Etempvar.
    + apply deref_loc_copy. reflexivity.
  - eapply deref_loc_value with (chunk := Mint64); [reflexivity | exact Load].
Qed.

Local Ltac next_control transition :=
  eapply Relation_Operators.rt1n_trans; [split; [transition | reflexivity] |].

Theorem run_children_starts_spawn_loop ge k ve te m :
  ProcessLinuxFile.unchanged_c_steps ge
    (State code MainChildCounts.after_count_setup k ve te m)
    (State code spawn_loop (Kseq reap_tail k) ve (PTree.set _i (counter 0) te) m).
Proof.
  rewrite spawn_statement. do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(apply ClightLocal.step_set; apply eval_Ecast with (v1 := Vint Int.zero); [constructor | reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
Qed.

Definition count_loaded cfg count m := Mem.load Mint64 m cfg 24 = Some (counter count).
Local Lemma test_spawn_index program k ve te cfg count i :
  ProgramLink.linked = Some program -> 0 <= i <= count -> count <= 32 ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _i = Some (counter i) ->
  ClightControl.guarded_path (globalenv program) (count_loaded cfg count)
    (State code spawn_loop k ve te)
    (State code (if Z.ltb i count then Sskip else Sbreak) (Kseq spawn_case (spawn_iter_cont k)) ve
      (tested_temps te count)).
Proof.
  intros Linked Index Limit Config Counter.
  pose proof linked_actor_count_layout as Layout. rewrite Linked in Layout.
  assert ((tested_temps te count) ! _i = te ! _i) as Other by
    (unfold tested_temps; now rewrite PTree.gso by discriminate).
  assert (Compare : forall m, Cop.sem_binary_operation (globalenv program) Olt (counter i) tulong (counter count) tulong m
    = Some (Val.of_bool (Z.ltb i count))).
  { intro m. change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr count))) = Some (Val.of_bool (Z.ltb i count))).
    unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
    destruct (zlt i count) as [Less | End].
    - rewrite (proj2 (Z.ltb_lt i count) Less). reflexivity.
    - rewrite (proj2 (Z.ltb_ge i count) ltac:(lia)). reflexivity. }
  ClightControl.next_guarded ltac:(apply ClightLocal.step_loop).
  do 2 (ClightControl.next_guarded ltac:(apply ClightLocal.step_seq)).
  ClightControl.next_guarded ltac:(eapply ClightLocal.step_set; apply (eval_actor_count _ ve te _ cfg count Layout Config); assumption).
  ClightControl.next_guarded ltac:(apply ClightLocal.step_skip_seq).
  ClightControl.next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Z.ltb i count)) (b := Z.ltb i count);
    [eapply eval_Ebinop with (v1 := counter i) (v2 := counter count);
      [apply eval_Etempvar; exact (eq_trans Other Counter) | apply eval_Etempvar, PTree.gss | apply Compare]
    | destruct (Z.ltb i count); reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

(* One proof applies at every iteration, including the exit test. The loop
   guard reads the Config field and neither changes memory nor calls libc. *)
Definition spawn_decision k ve te count i : ClightControl.control :=
  if Z.ltb i count then fork_callstate k ve (tested_temps te count)
  else State code Sskip k ve (tested_temps te count).

Theorem spawn_test_control program k ve te cfg count i :
  ProgramLink.linked = Some program -> 0 <= i <= count -> count <= 32 ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _i = Some (counter i) -> ve ! _fork = None ->
  ClightControl.guarded_path (globalenv program) (count_loaded cfg count)
    (State code spawn_loop k ve te) (spawn_decision k ve te count i).
Proof.
  intros Linked Index Limit Config Counter NoShadow. unfold spawn_decision.
  pose proof (test_spawn_index program k ve te cfg count i Linked Index Limit Config Counter) as Test.
  pose proof linked_fork_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Test |].
  destruct (Z.ltb i count) eqn:Continue.
  - ClightControl.next_guarded ltac:(apply ClightLocal.step_skip_seq).
    do 2 (ClightControl.next_guarded ltac:(apply ClightLocal.step_seq)).
    unfold fork_callstate, fork_cont. ClightControl.next_guarded ltac:(
      eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := []) (tyres := tint) (cconv := cc_default);
        [reflexivity | | constructor | exact Function | reflexivity];
      eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference]).
    apply Relation_Operators.rt1n_refl.
  - ClightControl.next_guarded ltac:(apply ClightLocal.step_break_seq).
    ClightControl.next_guarded ltac:(apply ClightLocal.step_break_loop1). apply Relation_Operators.rt1n_refl.
Qed.

Theorem run_children_tests_spawn_loop program k ve te jm cfg count i F :
  ProgramLink.linked = Some program -> 0 <= i <= count -> count <= 32 ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _i = Some (counter i) -> ve ! _fork = None ->
  app_pred (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F) (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State code spawn_loop k ve te (m_dry jm))
    (if Z.ltb i count then fork_callstate k ve (tested_temps te count) (m_dry jm)
     else State code Sskip k ve (tested_temps te count) (m_dry jm)).
Proof.
  intros Linked Index Limit Config Counter NoShadow Own.
  pose proof (ClightControl.guarded_path_at _ _ _ _ (m_dry jm)
    (spawn_test_control _ k _ _ _ _ _ Linked Index Limit Config Counter NoShadow)
    (load_actor_count jm cfg count _ Own)) as Path.
  unfold spawn_decision in Path. now destruct (Z.ltb i count).
Qed.
