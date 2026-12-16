From Coq Require Import Classical_Prop List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require juicy_mem semax_call.
From compcert Require Import Clight Maps.
From SemFlow Require ClightLocal.

Definition composite_layout (co : composite) :=
  (co_su co, co_members co, co_attr co, co_sizeof co, co_alignof co, co_rank co).

(* Compare the computable fields of the source composites. The proof fields
   are identified with Coq's derivation of proof irrelevance from classic. *)
Theorem cenv_sub_from_layouts source target :
  let entries := PTree.elements source in
  map (fun entry => Some (composite_layout (snd entry))) entries =
  map (fun entry => option_map composite_layout (target ! (fst entry))) entries ->
  cenv_sub source target.
Proof.
  cbv zeta. intros Layout id. unfold sub_option.
  destruct (source ! id) as [co |] eqn:Source; [|exact I].
  apply PTree.elements_correct in Source.
  assert (Same : Some (composite_layout co) = option_map composite_layout (target ! id)).
  { revert Source Layout. generalize (PTree.elements source) as entries.
    induction entries as [|entry entries IH]; cbn; [contradiction|].
    intros [Head | Present] Equal.
    - subst entry. now injection Equal.
    - apply IH; [exact Present | now injection Equal]. }
  destruct (target ! id) as [co' |]; [|discriminate].
  unfold composite_layout in Same.
  destruct co, co'; cbn in Same. inversion Same; subst.
  f_equal; f_equal; apply Classical_Prop.proof_irrelevance.
Qed.

(* The fixed-arity call rule needs only expression soundness. The resolved
   callee can be internal or a request handled by the production scheduler. *)
Theorem checked_direct_call {CS : compspecs} Delta ge ve te jm caller dst id
    types result cc expressions k callee_block callee :
  let rho := construct_rho (filter_genv ge) ve te in
  cenv_sub (@cenv_cs CS) (genv_cenv ge) ->
  typecheck_environ Delta rho ->
  app_pred (tc_exprlist Delta types expressions rho) (juicy_mem.m_phi jm) ->
  ve ! id = None -> Genv.find_symbol ge id = Some callee_block ->
  Genv.find_funct_ptr ge callee_block = Some callee ->
  type_of_fundef callee = Tfunction types result cc ->
  ClightLocal.ordinary_step ge
    (State caller (Scall dst (Evar id (Tfunction types result cc)) expressions) k ve te
      (juicy_mem.m_dry jm))
    (Callstate callee (expr.eval_exprlist types expressions rho) (Kcall dst caller ve te k)
      (juicy_mem.m_dry jm)).
Proof.
  cbv zeta. intros Layout Typed Args Local Global Callee SameType.
  eapply ClightLocal.step_call with (vf := Vptr callee_block Ptrofs.zero).
  - reflexivity.
  - eapply eval_Elvalue with (bf := Full).
    + apply eval_Evar_global; eassumption.
    + apply deref_loc_reference. reflexivity.
  - eapply semax_call.eval_exprlist_relate; eassumption || reflexivity.
  - exact Callee.
  - exact SameType.
Qed.
