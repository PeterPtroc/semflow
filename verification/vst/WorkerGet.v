From VST.floyd Require Import proofauto.
From VST.msl Require predicates_hered.
From VST.veric Require juicy_mem.
From SemFlow Require Import WorkerClight.
From compcert Require Import Maps.
From SemFlow Require BufferClight Buffer WorkerDelay BufferLock ProgramLink ClightCallSoundness ClightLocal.

#[local] Existing Instance WorkerDelay.CompSpecs.
Local Open Scope logic.

Fixpoint get_calls (s : statement) : list statement :=
  match s with
  | Scall _ (Evar id _) _ => if Pos.eqb id _buffer_get then [s] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => get_calls s1 ++ get_calls s2
  | _ => []
  end.

Definition shared_type := Tstruct _Shared noattr.
Definition get_types := [tptr Buffer.t_buffer; tint; tptr Buffer.t_task].
Definition get_operands :=
  [Eaddrof (Efield (Ederef (Etempvar _t'26 (tptr shared_type)) shared_type) _buffer Buffer.t_buffer)
     (tptr Buffer.t_buffer);
   Etempvar _type tint;
   Eaddrof (Evar _task Buffer.t_task) (tptr Buffer.t_task)].
Definition get_call :=
  Scall (Some _t'5) (Evar _buffer_get (Tfunction get_types tbool cc_default)) get_operands.

Theorem consume_get_generated : get_calls (fn_body f_consume) = [get_call].
Proof. reflexivity. Qed.

Local Definition rename_worker :=
  ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6.
Local Definition scoped_consume := rename_worker _consume.
Definition consume_code := ProgramLink.rename_func rename_worker f_consume.
Definition scoped_get :=
  ProgramLink.rename_func (ProgramLink.renamed_global BufferClight.prog
    (ProgramLink.ceiling ProgramLink.units) 1) BufferClight.f_buffer_get.

(* The application link resolves the call to buffer.c after scoping private
   names. The scoping also changes helper names inside the resolved body. *)
Theorem linked_consume_get_call :
  match ProgramLink.linked with
  | Some program =>
      (match PTree.get scoped_consume (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal caller)) => get_calls (fn_body caller) = [get_call]
       | _ => False
       end) /\
      (exists b, Genv.find_symbol (globalenv program) _buffer_get = Some b /\
                 Genv.find_funct_ptr (globalenv program) b = Some (Ctypes.Internal scoped_get))
  | None => False
  end.
Proof. vm_compute. split; [reflexivity | eexists; split; reflexivity]. Qed.

Local Definition layout (program : Clight.program) tag :=
  option_map (fun co => (co_su co, co_members co, co_sizeof co, co_alignof co))
    (PTree.get tag (prog_comp_env program)).

Local Definition same_layout source target tag :=
  exists fields, layout source tag = Some fields /\ layout target tag = Some fields.

Theorem linked_consume_get_layouts :
  match ProgramLink.linked with
  | Some program => same_layout BufferClight.prog program _Task /\
                    same_layout BufferClight.prog program _Buffer /\
                    same_layout WorkerClight.prog program _Task /\
                    same_layout WorkerClight.prog program _Buffer /\
                    same_layout WorkerClight.prog program _Shared
  | None => False
  end.
Proof. vm_compute. repeat (split || (eexists; split; reflexivity)). Qed.

Definition buffer_field := [StructField _buffer].
Definition buffer_ptr shared := field_address shared_type buffer_field shared.
Definition get_tycontext := func_tycontext f_consume WorkerDelay.Vprog [Buffer.get_spec] nil.
Definition get_values shared dst lane := [buffer_ptr shared; Buffer.lane_value lane; dst].

Definition get_args (shared dst : val) (lane : bool) (k na nb : Z)
    (live : list Buffer.item) (spare : Buffer.slots_type) (old : Buffer.slot_type) :=
  (Tsh, Tsh, buffer_ptr shared, dst, lane, k, na, nb, live, spare, old).

Definition consume_pre shared dst lane k na nb live spare old F :=
  PROP (field_compatible shared_type buffer_field shared; Buffer.buffer_ok k na nb live;
        Zlength (Buffer.slot_repr live spare) = 32)
  LOCAL (temp _t'26 shared; temp _type (Buffer.lane_value lane); lvar _task Buffer.t_task dst)
  SEP (@data_at Buffer.CompSpecs Tsh Buffer.t_buffer
         (Buffer.fields k na nb (Buffer.slot_repr live spare)) (buffer_ptr shared);
       @data_at Buffer.CompSpecs Tsh Buffer.t_task old dst; F).

Definition get_effect shared dst lane k na nb live spare old found : mpred :=
  BufferLock.buffer_get_post nil (get_args shared dst lane k na nb live spare old)
    (make_args [ret_temp] [Val.of_bool found] any_environ).

Definition consume_post shared dst lane k na nb live spare old F :=
  EX found : bool,
  PROP () LOCAL (temp _t'5 (Val.of_bool found); temp _t'26 shared;
                 temp _type (Buffer.lane_value lane); lvar _task Buffer.t_task dst)
  SEP (get_effect shared dst lane k na nb live spare old found; F).

Local Lemma get_casts_match shared dst lane :
  field_compatible shared_type buffer_field shared -> isptr dst ->
  [eval_cast (tptr Buffer.t_buffer) (tptr Buffer.t_buffer) (eval_field shared_type _buffer shared);
   eval_cast tint tint (Buffer.lane_value lane);
   eval_cast (tptr Buffer.t_task) (tptr Buffer.t_task) dst] = get_values shared dst lane.
Proof.
  intros Compatible TaskPtr. unfold get_values, buffer_ptr.
  rewrite field_address_offset by exact Compatible.
  destruct Compatible as [SharedPtr _].
  destruct shared, dst, lane; try contradiction; reflexivity.
Qed.

Theorem consume_get_uses_buffer_spec {Espec : OracleKind} shared dst lane k na nb live spare old F :
  semax get_tycontext (consume_pre shared dst lane k na nb live spare old F)
    (hd Sskip (get_calls (fn_body f_consume)))
    (normal_ret_assert (consume_post shared dst lane k na nb live spare old F)).
Proof.
  rewrite consume_get_generated. cbn [hd].
  unfold get_tycontext, get_call, get_types, get_operands, consume_pre.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_call (get_args shared dst lane k na nb live spare old).
  - entailer!.
    apply get_casts_match; assumption.
  - Intros found. unfold consume_post. Exists found.
    unfold get_effect, BufferLock.buffer_get_post, get_args.
    cbn [Buffer.get_spec snd Post_of_funspec NDmk_funspec].
    entailer!.
    rewrite exp_unfold. apply (exp_right found).
    rewrite !andp_unfold. unfold_lift.
    cbn [fold_right List.map fold_right_sepcon].
    rewrite !lift_prop_unfold. normalize.
    destruct found.
    + Intros result. destruct result as [i spare']. Exists i spare'. entailer!; discriminate.
    + entailer!; discriminate.
Qed.

Local Lemma linked_worker_cenv program :
  ProgramLink.linked = Some program -> cenv_sub cenv_cs (genv_cenv (globalenv program)).
Proof.
  intro Linked. apply ClightCallSoundness.cenv_sub_from_layouts.
  assert (Check : match ProgramLink.linked with
    | Some linked =>
        let entries := PTree.elements (@cenv_cs WorkerDelay.CompSpecs) in
        map (fun entry => Some (ClightCallSoundness.composite_layout (snd entry))) entries =
        map (fun entry => option_map ClightCallSoundness.composite_layout
          (PTree.get (fst entry) (prog_comp_env linked))) entries
    | None => False
    end) by (vm_compute; reflexivity).
  now rewrite Linked in Check.
Qed.

Local Lemma linked_consume_code :
  match ProgramLink.linked with
  | Some program => PTree.get scoped_consume (prog_defmap program) = Some (Gfun (Ctypes.Internal consume_code))
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma consume_get_checks_operands shared dst lane k na nb live spare old F :
  ENTAIL get_tycontext, consume_pre shared dst lane k na nb live spare old F
  |-- tc_exprlist get_tycontext get_types get_operands.
Proof.
  unfold get_tycontext, get_types, get_operands, consume_pre.
  entailer!.
Qed.

Local Lemma consume_get_operand_values shared dst lane k na nb live spare old F :
  ENTAIL get_tycontext, consume_pre shared dst lane k na nb live spare old F
  |-- local (lift1 (eq (get_values shared dst lane))
       (expr.eval_exprlist get_types get_operands)).
Proof.
  unfold get_tycontext, get_types, get_operands, consume_pre.
  go_lowerx. apply prop_right.
  unfold_lift. unfold liftx in H4, H5. cbn in H4, H5.
  destruct H4 as [SharedValue _], H5 as [LaneValue _].
  rewrite <- SharedValue, <- LaneValue.
  unfold lvar_denote in H6. unfold eval_var.
  destruct (Map.get (ve_of rho) _task) as [[b ty] |]; [|contradiction].
  destruct H6 as [<- ->]. rewrite eqb_type_refl.
  symmetry. apply get_casts_match; [exact H0|exact I].
Qed.

Definition at_get k ve te m := State consume_code get_call k ve te m.
Definition get_entry k ve te m shared dst lane :=
  Callstate (Ctypes.Internal scoped_get) (get_values shared dst lane)
    (Kcall (Some _t'5) consume_code ve te k) m.

(* The actual linked call enters buffer_get with the argument values from
   its verified funspec instance and the same synchronized dry memory. *)
Theorem linked_consume_calls_buffer_get program k ve te jm shared dst lane cap na nb live spare old F :
  let ge := globalenv program in
  let rho := construct_rho (filter_genv ge) ve te in
  ProgramLink.linked = Some program -> ve ! _buffer_get = None ->
  typecheck_environ get_tycontext rho ->
  predicates_hered.app_pred (consume_pre shared dst lane cap na nb live spare old F rho) (juicy_mem.m_phi jm) ->
  get_calls (fn_body consume_code) = [get_call] /\
  ClightLocal.ordinary_step ge (at_get k ve te (juicy_mem.m_dry jm))
    (get_entry k ve te (juicy_mem.m_dry jm) shared dst lane).
Proof.
  cbv zeta. intros Linked Local Typed Owned.
  pose proof linked_consume_get_call as Link. rewrite Linked in Link.
  destruct Link as [Caller (block & Symbol & Callee)].
  pose proof linked_consume_code as CallerDef. rewrite Linked in CallerDef.
  rewrite CallerDef in Caller. split; [exact Caller|].
  assert (Pre : predicates_hered.app_pred
      ((local (tc_environ get_tycontext) && consume_pre shared dst lane cap na nb live spare old F)
       (construct_rho (filter_genv (globalenv program)) ve te)) (juicy_mem.m_phi jm)).
  { rewrite andp_unfold. split; [exact Typed | exact Owned]. }
  pose proof (consume_get_checks_operands shared dst lane cap na nb live spare old F) as CheckOperands.
  pose proof (consume_get_operand_values shared dst lane cap na nb live spare old F) as EvalOperands.
  specialize (CheckOperands (construct_rho (filter_genv (globalenv program)) ve te)).
  specialize (EvalOperands (construct_rho (filter_genv (globalenv program)) ve te)).
  rewrite derives_eq in CheckOperands, EvalOperands.
  pose proof (CheckOperands _ Pre) as Args.
  pose proof (EvalOperands _ Pre) as Values.
  change (get_values shared dst lane =
    expr.eval_exprlist get_types get_operands (construct_rho (filter_genv (globalenv program)) ve te)) in Values.
  unfold at_get, get_call, get_entry. rewrite Values.
  eapply ClightCallSoundness.checked_direct_call;
    [now apply linked_worker_cenv | exact Typed | exact Args | exact Local | exact Symbol | exact Callee | reflexivity].
Qed.
