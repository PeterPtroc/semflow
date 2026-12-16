(* Optional comparison with the full VST core. Its assumption report
   includes CompCert external semantics outside the production allowlist. *)
From Coq Require Import List Bool.
From compcert Require Import AST Clight Ctypes Maps.
From VST.veric Require Clight_core semax semax_prog.
From SemFlow Require Import ClightLocal ProgramLink.

Local Lemma ordinary_step_to_vst ge s t :
  ClightLocal.ordinary_step ge s t ->
  let '(q, m) := Clight_core.CC_state_to_CC_core s in
  let '(q', m') := Clight_core.CC_state_to_CC_core t in
  Clight_core.step ge q m q' m'.
Proof. destruct 1; cbn; solve [econstructor; eassumption | constructor]. Qed.

Local Lemma ordinary_step_from_vst ge q m q' m' :
  Clight_core.step ge q m q' m' -> ClightLocal.local_c_state (Clight_core.CC_core_to_CC_state q m) ->
  ClightLocal.ordinary_step ge (Clight_core.CC_core_to_CC_state q m) (Clight_core.CC_core_to_CC_state q' m').
Proof. destruct 1; cbn; intro Local; solve [contradiction | econstructor; eassumption | constructor]. Qed.

Theorem ordinary_step_vst_core ge s t :
  let '(q, m) := Clight_core.CC_state_to_CC_core s in
  let '(q', m') := Clight_core.CC_state_to_CC_core t in
  ClightLocal.ordinary_step ge s t <->
    ClightLocal.local_c_state s /\ Clight_core.step ge q m q' m'.
Proof.
  destruct (Clight_core.CC_state_to_CC_core s) as [q m] eqn:Source.
  destruct (Clight_core.CC_state_to_CC_core t) as [q' m'] eqn:Target.
  split.
  - intro Step. split; [eapply ordinary_step_has_local_source; exact Step |].
    generalize (ordinary_step_to_vst _ _ _ Step). now rewrite Source, Target.
  - intros [Local Step]. apply Clight_core.CC_core_CC_state_2 in Source, Target. subst s t.
    now apply ordinary_step_from_vst.
Qed.

Local Fixpoint no_builtin s :=
  match s with
  | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => no_builtin a && no_builtin b
  | Slabel _ body => no_builtin body
  | Sswitch _ cases => no_case_builtin cases
  | _ => true
  end
with no_case_builtin cases :=
  match cases with
  | LSnil => true
  | LScons _ body tail => no_builtin body && no_case_builtin tail
  end.

Local Definition noninline_target (p : Clight.program) e :=
  match e with
  | Evar id _ =>
      match PTree.get id (prog_defmap p) with
      | Some (Gfun (Ctypes.Internal _)) => true
      | Some (Gfun (Ctypes.External ef _ _ _)) => negb (ef_inline ef)
      | _ => false
      end
  | _ => false
  end.

(* Test the call sites as well as the statement forms. The generated
   programs also declare unused CompCert builtins in their global tables. *)
Theorem linked_bodies_have_no_inline_calls :
  match linked with
  | Some p => forallb (fun '(_, def) => match def with
      | Gfun (Ctypes.Internal f) =>
          no_builtin (fn_body f) && forallb (noninline_target p) (call_targets (fn_body f))
      | _ => true
      end) (Ctypes.prog_defs p)
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions ordinary_step_vst_core.
Print Assumptions linked_bodies_have_no_inline_calls.
Print Assumptions Clight_core.cl_corestep_not_at_external.
Print Assumptions semax.believe_internal.
Print Assumptions semax.semax.
Print Assumptions semax_prog.semax_prog_entry_point.
