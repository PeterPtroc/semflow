From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From compcert Require Import Maps.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require Buffer BufferClight MainClose SharedInit ProgramLink.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

#[local] Instance buffer_to_main : change_composite_env Buffer.CompSpecs CompSpecs.
Proof. make_cs_preserve Buffer.CompSpecs CompSpecs. Defined.

Definition shared_type := MainClose.t_shared.
Definition buffer_field := [StructField _buffer].
Definition trace_count_field := [StructField _trace_count].
Definition zero_buffer : reptype Buffer.t_buffer := fst (zero_val shared_type).
Definition zero_slots : Buffer.slots_type := snd (snd zero_buffer).
Definition initialized_shared_value (cap : Z) : reptype shared_type.
Proof.
  refine (Buffer.fields cap 0 0 zero_slots, _).
  exact (snd (zero_val shared_type)).
Defined.
Definition initialized_shared cap shared := data_at Tsh shared_type (initialized_shared_value cap) shared.

Local Lemma concrete_shared_zero : @zero_val CompSpecs shared_type = @zero_val' CompSpecs shared_type.
Proof. apply JMeq_eq. exact (@JMeq_zero_val_zero_val' CompSpecs shared_type). Qed.

Local Definition trace_count_of (v : @reptype CompSpecs shared_type) : val := fst (snd (snd v)).

Local Lemma initialized_count cap :
  trace_count_of (initialized_shared_value cap) = Vint (Int.repr 0).
Proof.
  unfold trace_count_of, initialized_shared_value. cbn [fst snd].
  rewrite concrete_shared_zero. reflexivity.
Qed.

Local Lemma zero_buffer_contents : zero_buffer =
  ltac:(exact (Vint Int.zero, ([Vint Int.zero; Vint Int.zero], zero_slots))).
Proof. unfold zero_slots, zero_buffer. fold shared_type. rewrite concrete_shared_zero. reflexivity. Qed.

Local Lemma zero_buffer_field p :
  @field_at CompSpecs Tsh MainClose.t_shared buffer_field
    ltac:(change (@reptype CompSpecs Buffer.t_buffer); exact zero_buffer) p =
  data_at Tsh Buffer.t_buffer
    (Vint Int.zero, ([Vint Int.zero; Vint Int.zero], zero_slots))
    (field_address shared_type buffer_field p).
Proof. rewrite field_at_data_at, zero_buffer_contents. reflexivity. Qed.

Local Definition run_shared := Efield (Evar _run MainClose.t_run) _shared (tptr shared_type).
Local Definition config_capacity := Efield (Evar _config MainClose.t_config) _capacity tuint.
Local Definition shared_field temp field t := Efield (Ederef (Etempvar temp (tptr shared_type)) shared_type) field t.

Definition init_buffer :=
  Ssequence (Sset _t'26 run_shared)
    (Ssequence (Sset _t'27 config_capacity)
      (Scall None (Evar _buffer_init (Tfunction [tptr Buffer.t_buffer; tuint] tvoid cc_default))
        [Eaddrof (shared_field _t'26 _buffer Buffer.t_buffer) (tptr Buffer.t_buffer);
         Etempvar _t'27 tuint])).
Definition init_trace_count := Ssequence (Sset _t'25 run_shared)
  (Sassign (shared_field _t'25 _trace_count tuint) (Econst_int (Int.repr 0) tint)).

(* Extract the two consecutive statements before ipc_create, from the
   generated main function. Nothing here changes the production AST. *)
Fixpoint initialization_pair (s : statement) : option (statement * statement) :=
  match s with
  | Ssequence first tail =>
      match first, tail with
      | Ssequence (Sset _ _) (Ssequence (Sset _ _) (Scall _ (Evar id _) _)), Ssequence count _ =>
        if Pos.eqb id _buffer_init then Some (first, count) else initialization_pair tail
      | _, _ =>
        match initialization_pair first with
        | Some found => Some found
        | None => initialization_pair tail
        end
      end
  | Slabel _ body => initialization_pair body
  | _ => None
  end.

Theorem main_shared_init_generated :
  initialization_pair (fn_body f_main) = Some (init_buffer, init_trace_count).
Proof. reflexivity. Qed.

Definition linked_buffer_init :=
  ProgramLink.rename_func (ProgramLink.renamed_global BufferClight.prog
    (ProgramLink.ceiling ProgramLink.units) 1) BufferClight.f_buffer_init.

Theorem linked_main_shared_init :
  match ProgramLink.linked with
  | Some program =>
    (match PTree.get _main (prog_defmap program) with
     | Some (Gfun (Ctypes.Internal caller)) => initialization_pair (fn_body caller) = Some (init_buffer, init_trace_count)
     | _ => False
     end) /\
    (exists b, Genv.find_symbol (globalenv program) _buffer_init = Some b /\
               Genv.find_funct_ptr (globalenv program) b = Some (Ctypes.Internal linked_buffer_init)) /\
    @Ctypes.sizeof (prog_comp_env program) shared_type = SharedInit.shared_size
  | None => False
  end.
Proof. vm_compute. split; [reflexivity |]. split; [eexists; split; reflexivity | reflexivity]. Qed.

Definition capacity_at cap config :=
  field_at Tsh MainClose.t_config [StructField _capacity] (Vint (Int.repr cap)) config.
Definition init_context := func_tycontext f_main Vprog [Buffer.init_spec] nil.
Definition main_init_pre cap run config shared sid F :=
  PROP (2 <= cap <= 32)
  LOCAL (lvar _run MainClose.t_run run; lvar _config MainClose.t_config config)
  SEP (MainClose.run_args Tsh run shared sid; capacity_at cap config; SharedInit.zero_shared shared; F).
Definition main_init_post cap run config shared sid F :=
  PROP () LOCAL (lvar _run MainClose.t_run run; lvar _config MainClose.t_config config)
  SEP (MainClose.run_args Tsh run shared sid; capacity_at cap config; initialized_shared cap shared; F).

(* The initializer reuses the buffer.c export, transporting its data_at
   across the main/Buffer composite environments. *)
Theorem main_initializes_zero_shared {Espec : OracleKind} cap run config shared sid F :
  semax init_context (main_init_pre cap run config shared sid F)
    (Ssequence init_buffer init_trace_count)
    (normal_ret_assert (main_init_post cap run config shared sid F)).
Proof.
  unfold init_context, main_init_pre, init_buffer, init_trace_count, run_shared, config_capacity, shared_field.
  simplify_func_tycontext. abbreviate_semax. Intros.
  unfold SharedInit.zero_shared, MainClose.run_args, capacity_at.
  forward.
  forward.
  unfold_data_at (data_at Tsh MainClose.t_shared (zero_val MainClose.t_shared) shared).
  assert_PROP (field_compatible shared_type buffer_field shared)
    by (unfold shared_type, buffer_field; entailer!).
  forward_call (Tsh, field_address shared_type buffer_field shared, cap,
      Vint Int.zero, Vint Int.zero, Vint Int.zero, zero_slots).
  - entailer!.
    unfold buffer_field, shared_type. rewrite field_address_offset by exact H5.
    destruct shared; try solve [destruct H5 as [? _]; contradiction]; reflexivity.
  - rewrite zero_buffer_field.
    lazymatch goal with
    | |- derives ?owned (sepcon _ (fold_right_sepcon _)) =>
      let rec frame_of parts :=
        lazymatch parts with
        | @data_at _ _ Buffer.t_buffer _ _ => constr:(@nil mpred)
        | sepcon ?left ?right =>
          let l := frame_of left in let r := frame_of right in
          eval cbn [app] in (l ++ r)
        | _ => constr:([parts])
        end in
      let frame := frame_of owned in instantiate (Frame := frame)
    end.
    unfold Frame. cbn [fold_right_sepcon]. cancel.
    change_compspecs' CompSpecs Buffer.CompSpecs. apply derives_refl.
  - try change_compspecs' CompSpecs Buffer.CompSpecs.
    forward.
    forward.
    unfold main_init_post, MainClose.run_args, capacity_at, initialized_shared.
    unfold_data_at (data_at Tsh shared_type (initialized_shared_value cap) shared).
    entailer!.
    rewrite (field_at_data_at Tsh shared_type buffer_field).
    apply sepcon_derives; [apply derives_refl |].
    rewrite <- (initialized_count cap). apply derives_refl.
Qed.

From VST.msl Require Import predicates_hered.

From VST.veric Require Import juicy_mem.

From SemFlow Require IpcCreateInit ProcessCore ProcessMutex MutexLifecycle Protocol.

(* SETALL reads only its private argument. The same initialized pool is
   available on return, when the System V owner and credits are empty. *)
Theorem setall_preserves_initialized_pool {Job} program w pid p original jm k cap sid old
    b ofs arg shared F (pa pb : list (list Job)) ca cb :
  let values := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let init_args := IpcCreateInit.setall_memory cap (Vptr b ofs) arg in
  ProgramLink.linked = Some program ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running original ->
  ProcessCore.with_mem original (m_dry jm) = IpcCreateInit.setall_request sid arg k (m_dry jm) ->
  ProcessCore.import_shared (ProcessCore.mapping w) (ProcessCore.state_mem original) = Some (m_dry jm) ->
  2 <= cap <= 32 -> ProcessCore.semaphore_set w = Some (sid, old) ->
  app_pred (init_args * (initialized_shared cap shared * F)) (m_phi jm) ->
  exists w',
    ProcessCore.clight_production_fragment w pid (ProcessCore.SemaphoreConfigured values) w' /\
    ProcessCore.semaphore_set w' = Some (sid, values) /\
    ProcessMutex.mutex_refines w' sid None /\
    PTree.get pid (ProcessCore.processes w') =
      Some (ProcessCore.process (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
               (ProcessCore.Running (Returnstate (Vint Int.zero) k (m_dry jm)))) /\
    app_pred (initialized_shared cap shared * (init_args * F)) (m_phi jm) /\
    ProcessCore.mapping w' = ProcessCore.mapping w.
Proof.
  cbn zeta. intros Linked Present Live At Import Bounds ExistingSet Own.
  pose proof (IpcCreateInit.ipc_create_setall_scheduled (globalenv program) pid p w original jm k
    cap sid old b ofs arg (initialized_shared cap shared * F) pa pb ca cb
    Present Live At Import Bounds ExistingSet Own) as Step.
  set (values := Protocol.permits (Protocol.initial cap pa pb ca cb)) in *.
  set (w' := ProcessCore.update_life (IpcCreateInit.configured_set w sid values) pid p
    (ProcessCore.Running (Returnstate (Vint Int.zero) k (m_dry jm)))) in *.
  assert (Fragment : ProcessCore.clight_production_fragment w pid (ProcessCore.SemaphoreConfigured values) w').
  { exists program. split; assumption. }
  assert (SetAfter : ProcessCore.semaphore_set w' = Some (sid, values)) by reflexivity.
  destruct (MutexLifecycle.configured_mutex_is_free w pid values w' Fragment eq_refl) as (found & Free).
  assert (found = sid) as -> by (destruct Free as (? & ? & _); congruence).
  exists w'. split; [exact Fragment |]. split; [exact SetAfter |]. split; [exact Free |].
  split.
  - unfold w', ProcessCore.update_life. cbn [ProcessCore.processes ProcessCore.replace_processes].
    apply PTree.gss.
  - split; [|reflexivity].
    rewrite <- !sepcon_assoc in Own |- *.
    now rewrite (sepcon_comm (IpcCreateInit.setall_memory cap (Vptr b ofs) arg)
      (initialized_shared cap shared)) in Own.
Qed.
