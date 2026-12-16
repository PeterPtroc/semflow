From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Memdata Maps Errors.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require Buffer BufferClight ClightLocal MainClose MainMapOwnership MainMmap MainSharedInit.
From SemFlow Require MainMapRequest ProcessCore ProcessLinuxFile ProcessSequential ProcessSleep ProcessWritev.
From SemFlow Require ProgramLink ScalarStore SharedInit.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.

Local Definition cap_field := [StructField _capacity].
Local Definition cap_expr := Efield (Evar _config MainClose.t_config) _capacity tuint.
Local Definition buffer_expr :=
  Efield (Ederef (Etempvar _t'26 (tptr MainClose.t_shared)) MainClose.t_shared) _buffer Buffer.t_buffer.
Local Definition buffer_args := [tptr Buffer.t_buffer; tuint].
Local Definition buffer_symbol := Evar _buffer_init (Tfunction buffer_args tvoid cc_default).
Local Definition buffer_call := Scall None buffer_symbol
  [Eaddrof buffer_expr (tptr Buffer.t_buffer); Etempvar _t'27 tuint].

Local Definition field_at_zero (ge : genv) tag fld :=
  match PTree.get tag ge.(genv_cenv) with
  | Some composite => Ctypes.field_offset ge fld (co_members composite) = OK (0, Full)
  | None => False
  end.

Local Lemma linked_layouts :
  match ProgramLink.linked with
  | Some program => field_at_zero (globalenv program) _Config _capacity /\
                    field_at_zero (globalenv program) _Shared _buffer
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma load_capacity jm cap config F :
  app_pred (MainSharedInit.capacity_at cap (Vptr config Ptrofs.zero) * F) (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) config 0 = Some (Vint (Int.repr cap)).
Proof.
  intro Owned. set (ptr := Vptr config Ptrofs.zero) in *.
  unfold MainSharedInit.capacity_at in Owned. fold cap_field in Owned.
  assert (Field : field_compatible MainClose.t_config cap_field ptr).
  { pose proof (WritevMemory.from_frame jm _ _ F
      (field_at_local_facts Tsh MainClose.t_config cap_field (Vint (Int.repr cap)) ptr) Owned) as Facts.
    destruct Facts as (part & rest & _ & [Compatible _] & _). exact Compatible. }
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Field.
  exact (ScalarStore.load_owned_scalar jm tuint Mint32 ptr (Vint (Int.repr cap)) _ (Vint (Int.repr cap))
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

Local Lemma eval_at_zero ge le te m tag attr base fld ty b :
  typeof base = Tstruct tag attr -> field_at_zero ge tag fld ->
  @Clight.eval_expr ge le te m base (Vptr b Ptrofs.zero) ->
  @Clight.eval_lvalue ge le te m (Efield base fld ty) b Ptrofs.zero Full.
Proof.
  intros Struct AtZero Eval. unfold field_at_zero in AtZero.
  destruct (PTree.get tag ge.(genv_cenv)) as [co |] eqn:Composite; [|contradiction].
  change Ptrofs.zero with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 0) (co := co); eassumption.
Qed.

Local Lemma eval_capacity ge le te m cfg cap :
  field_at_zero ge _Config _capacity -> le ! _config = Some (cfg, MainClose.t_config) ->
  Mem.load Mint32 m cfg 0 = Some (Vint (Int.repr cap)) ->
  @Clight.eval_expr ge le te m cap_expr (Vint (Int.repr cap)).
Proof.
  intros Layout Local Load. unfold cap_expr.
  eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
  - eapply eval_at_zero; [reflexivity | exact Layout |].
    eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_local. exact Local.
    + apply deref_loc_copy. reflexivity.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Local Lemma eval_buffer_args ge le te m b cap :
  field_at_zero ge _Shared _buffer -> te ! _t'26 = Some (Vptr b Ptrofs.zero) ->
  te ! _t'27 = Some (Vint (Int.repr cap)) ->
  @Clight.eval_exprlist ge le te m
    [Eaddrof buffer_expr (tptr Buffer.t_buffer); Etempvar _t'27 tuint] buffer_args
    [Vptr b Ptrofs.zero; Vint (Int.repr cap)].
Proof.
  intros Layout Ptr Cap. unfold buffer_args.
  eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
  - unfold buffer_expr. apply eval_Eaddrof.
    eapply eval_at_zero; [reflexivity | exact Layout |].
    eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Ederef. constructor. exact Ptr.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - eapply eval_Econs with (v1 := Vint (Int.repr cap)); [constructor; exact Cap | reflexivity | constructor].
Qed.

Definition captured_init_temps te b cap :=
  PTree.set _t'27 (Vint (Int.repr cap)) (PTree.set _t'26 (Vptr b Ptrofs.zero)
    (MainMmap.tested_temp te (Vptr b Ptrofs.zero))).
Definition buffer_continuation k le te b cap tail :=
  Kcall None MainMmap.linked_main le (captured_init_temps te b cap)
    (Kseq (Ssequence MainSharedInit.init_trace_count tail) k).
Definition buffer_entry_temps b cap :=
  PTree.set BufferClight._capacity (Vint (Int.repr cap))
    (PTree.set BufferClight._buffer (Vptr b Ptrofs.zero) (PTree.empty val)).
Definition at_buffer_entry k le te m b cap tail :=
  let callee := MainSharedInit.linked_buffer_init in
  State callee (fn_body callee) (buffer_continuation k le te b cap tail) empty_env (buffer_entry_temps b cap) m.

Local Lemma buffer_entry ge b cap m :
  @Clight.function_entry2 ge MainSharedInit.linked_buffer_init [Vptr b Ptrofs.zero; Vint (Int.repr cap)]
    m empty_env (buffer_entry_temps b cap) m.
Proof.
  constructor.
  - constructor.
  - repeat constructor; cbn; intuition discriminate.
  - unfold list_disjoint. cbn. tauto.
  - constructor.
  - reflexivity.
Qed.

(* Prepare the exact pair of arguments to the linked Buffer export and
   enter its body. The caller has already received a successful mmap. *)
Theorem main_buffer_initializer_entry program k le te jm run cfg b cap sid R :
  ProgramLink.linked = Some program ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None ->
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid *
    (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * R)) (m_phi jm) ->
  exists tail,
    MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count tail) /\
    ProcessLinuxFile.unchanged_c_steps (globalenv program)
      (MainMmap.at_shared_initializer k le te (m_dry jm) (Vptr b Ptrofs.zero))
      (at_buffer_entry k le te (m_dry jm) b cap tail).
Proof.
  intros Linked Run Config Global Owned.
  pose proof MainMmap.linked_main_mmap_sites as Sites. rewrite Linked in Sites.
  destruct Sites as (_ & _ & (tail & Tail) & _). exists tail. split; [exact Tail |].
  pose proof MainSharedInit.linked_main_shared_init as Init. rewrite Linked in Init.
  destruct Init as (_ & (g & Symbol & Resolve) & _).
  pose proof linked_layouts as Layouts. rewrite Linked in Layouts. destruct Layouts as (Cfg & Buffer).
  pose proof (MainMapOwnership.load_mapped_reply _ _ _ _ _ Owned) as LoadRun.
  rewrite <- sepcon_assoc, (sepcon_comm (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid))
    in Owned.
  rewrite sepcon_assoc in Owned. pose proof (load_capacity _ _ _ _ Owned) as LoadCap.
  unfold MainMmap.at_shared_initializer. rewrite Tail.
  unfold MainSharedInit.init_buffer.
  Ltac next tac := eapply Relation_Operators.rt1n_trans; [split; [tac | reflexivity] |].
  next ltac:(apply ClightLocal.step_seq).
  next ltac:(apply ClightLocal.step_seq).
  next ltac:(eapply ClightLocal.step_set with (v := Vptr b Ptrofs.zero);
     change (@Clight.eval_expr (globalenv program) le (MainMmap.tested_temp te (Vptr b Ptrofs.zero))
       (m_dry jm) MainMmap.run_shared (Vptr b Ptrofs.zero));
     eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full);
     [exact (MainMmap.eval_run_shared _ _ _ _ _ Linked Run) |
      eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact LoadRun]]).
  next ltac:(apply ClightLocal.step_skip_seq).
  next ltac:(apply ClightLocal.step_seq).
  next ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr cap));
     exact (eval_capacity _ _ _ _ _ _ Cfg Config LoadCap)).
  next ltac:(apply ClightLocal.step_skip_seq).
  change (ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State MainMmap.linked_main buffer_call (Kseq (Ssequence MainSharedInit.init_trace_count tail) k)
      le (captured_init_temps te b cap) (m_dry jm))
    (at_buffer_entry k le te (m_dry jm) b cap tail)).
  next ltac:(eapply ClightLocal.step_call with (vf := Vptr g Ptrofs.zero)
    (tyargs := buffer_args) (tyres := tvoid) (cconv := cc_default)
    (vargs := [Vptr b Ptrofs.zero; Vint (Int.repr cap)])
    (fd := Internal MainSharedInit.linked_buffer_init);
    [reflexivity |
     eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; assumption | apply deref_loc_reference; reflexivity] |
     eapply eval_buffer_args;
       [exact Buffer | unfold captured_init_temps; rewrite PTree.gso by discriminate; apply PTree.gss | apply PTree.gss] |
     exact Resolve | reflexivity]).
  unfold at_buffer_entry.
  next ltac:(apply ClightLocal.step_internal_function; apply buffer_entry).
  apply Relation_Operators.rt1n_refl.
Qed.

(* The incoming successful mmap event supplies the Shared allocation.
   The same dry memory and caller frame reach the linked callee. *)
From SemFlow Require Import ScalarImage.

Theorem main_mmap_event_enters_buffer_initializer_synced program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> PTree.get pid sleeps = None ->
  app_pred (MainClose.run_args Tsh run_addr Vundef sid * (capacity * R)) (m_phi jm) ->
  exists callee host_after tail,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host replied now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host host_after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes host_after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (at_buffer_entry k le te (m_dry callee) b cap tail))) /\
    ProcessCore.mapping host_after = Some (ProcessCore.shared_view b (SharedInit.zero_bytes SharedInit.shared_size)) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid * (capacity * (SharedInit.zero_shared addr * R))) (m_phi callee) /\
    ProcessCore.import_shared (ProcessCore.mapping host_after) (m_dry callee) = Some (m_dry callee) /\
    scalar_image (m_dry callee) b /\ MainMapOwnership.mapped_frame b (m_dry jm) (m_dry callee) /\
    writes_only [run;b] (m_dry jm) (m_dry callee) /\
    MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count tail).
Proof.
  cbn zeta. intros Linked Event Present Waiting Run Config Global Idle Owned.
  destruct (MainMapOwnership.main_mmap_event_owns_initializer _ _ _ _ _ _ _ _ _ _ _ _ _
    Linked Event Present Waiting Run Owned) as (callee & here & Prefix & Found & AtInit & Map & Synced & Image & Publish & Writes).
  rewrite <- (sepcon_assoc (SharedInit.zero_shared (Vptr b Ptrofs.zero))),
    (sepcon_comm (SharedInit.zero_shared (Vptr b Ptrofs.zero)) (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero))),
    sepcon_assoc in AtInit.
  destruct (main_buffer_initializer_entry program k le te callee run cfg b cap sid _
    Linked Run Config Global AtInit)
    as (tail & Tail & Entry).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Entry Synced) as ViewPath.
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ ViewPath here _ Found eq_refl eq_refl) as Call.
  exists callee. eexists. exists tail. split.
  - apply Operators_Properties.clos_rt_rt1n.
    eapply Relation_Operators.rt_trans with (y := ProcessWritev.file_host (ProcessSleep.timed_host here now sleeps) out);
      apply Operators_Properties.clos_rt1n_rt.
    + exact (ProcessLinuxFile.linux_c_steps_schedule_with_file program pid _ _ now sleeps out Linked Idle Prefix).
    + exact (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid _ _ now sleeps out Linked Idle Call).
  - split; [apply PTree.gss |]. split; [exact Map |].
    split; [exact AtInit |]. split; [exact Synced|exact (conj Image (conj Publish (conj Writes Tail)))].
Qed.

Theorem main_mmap_event_enters_buffer_initializer program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> PTree.get pid sleeps = None ->
  app_pred (MainClose.run_args Tsh run_addr Vundef sid * (capacity * R)) (m_phi jm) ->
  exists callee host_after tail,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host replied now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host host_after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes host_after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (at_buffer_entry k le te (m_dry callee) b cap tail))) /\
    ProcessCore.mapping host_after = Some (ProcessCore.shared_view b (SharedInit.zero_bytes SharedInit.shared_size)) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid * (capacity * (SharedInit.zero_shared addr * R))) (m_phi callee).
Proof.
  cbn zeta. intros Linked Mapped Present Waiting Run Config Global Awake Owns.
  destruct (main_mmap_event_enters_buffer_initializer_synced program w replied pid p k le te run cfg b cap sid jm R now sleeps out
    Linked Mapped Present Waiting Run Config Global Awake Owns)
    as (callee & host_after & tail & Steps & At & Map & Owned & _ & _).
  exists callee, host_after, tail. split; [exact Steps |]. split; [exact At | now split].
Qed.
