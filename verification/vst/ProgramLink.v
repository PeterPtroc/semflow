From Coq Require Import List PArith Bool.
From compcert Require Import AST Ctypes Clight Linking Maps Errors.
From SemFlow Require BufferClight ConfigClight IpcClight MainClight TraceClight WorkerClight.
Import ListNotations.

(* Clight's linking operation intentionally rejects colliding private
   identifiers. Scope those identifiers to their original translation unit
   before linking, without altering local variables, type tags or public names. *)
Definition units : list Clight.program :=
  [BufferClight.prog; ConfigClight.prog; IpcClight.prog; MainClight.prog; TraceClight.prog; WorkerClight.prog].

Definition binders (d : globdef Clight.fundef type) :=
  match d with Gfun (Internal f) => map fst (fn_vars f) | _ => [] end.
Definition used_names (p : Clight.program) :=
  Ctypes.prog_public p ++ map fst (Ctypes.prog_defs p) ++
  flat_map (fun def => binders (snd def)) (Ctypes.prog_defs p).

Definition ceiling (ps : list Clight.program) :=
  fold_right Pos.max 1%positive (flat_map used_names ps).
Definition fresh_ident bound unit i :=
  Pos.add (Pos.mul (Pos.succ bound) unit) i.
Definition listed (i : ident) (names : list ident) := existsb (Pos.eqb i) names.
Definition renamed_global (p : Clight.program) bound unit (i : ident) :=
  if listed i (Ctypes.prog_public p) || negb (listed i (map fst (Ctypes.prog_defs p)))
  then i else fresh_ident bound unit i.

Fixpoint rename_expr (rename : ident -> ident) (e : expr) : expr :=
  match e with
  | Evar i t => Evar (rename i) t
  | Ederef x t => Ederef (rename_expr rename x) t
  | Eaddrof x t => Eaddrof (rename_expr rename x) t
  | Eunop op x t => Eunop op (rename_expr rename x) t
  | Ebinop op x y t => Ebinop op (rename_expr rename x) (rename_expr rename y) t
  | Ecast x t => Ecast (rename_expr rename x) t
  | Efield x f t => Efield (rename_expr rename x) f t
  | _ => e
  end.

Fixpoint rename_stmt rename s : statement :=
  let r := rename_expr rename in
  match s with
  | Sassign lhs rhs => Sassign (r lhs) (r rhs)
  | Sset id rhs => Sset id (r rhs)
  | Scall ret target args => Scall ret (r target) (map r args)
  | Sbuiltin ret ef ty args => Sbuiltin ret ef ty (map r args)
  | Ssequence a b => Ssequence (rename_stmt rename a) (rename_stmt rename b)
  | Sifthenelse b s1 s2 => Sifthenelse (r b) (rename_stmt rename s1) (rename_stmt rename s2)
  | Sloop a b => Sloop (rename_stmt rename a) (rename_stmt rename b)
  | Sreturn v => Sreturn (option_map r v)
  | Sswitch v cases => Sswitch (r v) (rename_cases rename cases)
  | Slabel l body => Slabel l (rename_stmt rename body)
  | _ => s
  end
with rename_cases rename cs : labeled_statements :=
  match cs with
  | LSnil => LSnil
  | LScons z code tail => LScons z (rename_stmt rename code) (rename_cases rename tail)
  end.

Definition rename_func rename f :=
  let local i := if listed i (map fst (fn_vars f)) then i else rename i in
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f) (fn_temps f)
             (rename_stmt local (fn_body f)).

Definition rename_init rename i :=
  match i with Init_addrof id offset => Init_addrof (rename id) offset | _ => i end.
Definition rename_definition rename (d : globdef Clight.fundef type) :=
  match d with
  | Gfun (Internal f) => Gfun (Internal (rename_func rename f))
  | Gfun (External ef args ret cc) => Gfun (External ef args ret cc)
  | Gvar g => Gvar (mkglobvar (gvar_info g) (map (rename_init rename) (gvar_init g))
                             (gvar_readonly g) (gvar_volatile g))
  end.
Definition scope_private bound unit (p : Clight.program) : Clight.program :=
  let ren := renamed_global p bound unit in
  {| Ctypes.prog_defs := map (fun d => (ren (fst d), rename_definition ren (snd d))) (Ctypes.prog_defs p);
     Ctypes.prog_public := Ctypes.prog_public p;
     Ctypes.prog_main := Ctypes.prog_main p;
     prog_types := prog_types p;
     prog_comp_env := prog_comp_env p;
     prog_comp_env_eq := prog_comp_env_eq p |}.

Fixpoint scope_all bound i ps :=
  match ps with
  | [] => []
  | p :: tail => scope_private bound i p :: scope_all bound (Pos.succ i) tail
  end.

(* Use CompCert's symbol and composite linkers, then compute the resulting
   composite environment directly. Ctypes.link_program computes the latter
   through an opaque soundness proof, which does not reduce by vm_compute. *)
Definition link_pair (p q : Clight.program) : option Clight.program :=
  match link (program_of_program p) (program_of_program q), link_composite_defs (prog_types p) (prog_types q) with
  | Some core, Some types =>
      match make_program types (AST.prog_defs core) (AST.prog_public core) (AST.prog_main core) with
      | OK linked => Some linked
      | Error _ => None
      end
  | _, _ => None
  end.

Fixpoint link_units (ps : list Clight.program) : option Clight.program :=
  match ps with
  | [] => None
  | [p] => Some p
  | p :: tail =>
      match link_units tail with
      | None => None
      | Some q => link_pair p q
      end
  end.

Definition scoped_units := scope_all (ceiling units) 1%positive units.
Definition linked := link_units scoped_units.

Definition links (p : option Clight.program) := match p with Some _ => true | None => false end.
Theorem semflow_units_link : links linked = true.
Proof. vm_compute. reflexivity. Qed.

Fixpoint call_targets s : list expr :=
  match s with
  | Scall _ f _ => [f]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => call_targets a ++ call_targets b
  | Sswitch _ cases => case_targets cases
  | Slabel _ body => call_targets body
  | _ => []
  end
with case_targets cs : list expr :=
  match cs with LSnil => [] | LScons _ body tail => call_targets body ++ case_targets tail end.

Definition correct_call (p : Clight.program) target :=
  match target with
  | Evar id t =>
      match PTree.get id (prog_defmap p) with
      | Some (Gfun f) => if type_eq t (type_of_fundef f) then true else false
      | _ => false
      end
  | _ => false  (* all SemFlow calls should be direct *)
  end.
Definition correct_calls (p : Clight.program) (d : ident * globdef Clight.fundef type) :=
  match snd d with
  | Gfun (Internal f) => forallb (correct_call p) (call_targets (fn_body f))
  | _ => true
  end.

Definition has_entry (p : Clight.program) :=
  match PTree.get (Ctypes.prog_main p) (prog_defmap p) with
  | Some (Gfun (Internal _)) => true
  | _ => false
  end.

Theorem semflow_linked_calls :
  match linked with
  | Some p => has_entry p && forallb (correct_calls p) (Ctypes.prog_defs p)
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Definition internal_names_kept (p : Clight.program) (d : ident * globdef Clight.fundef type) :=
  match snd d with
  | Gfun (Internal f) =>
      match PTree.get (fst d) (prog_defmap p) with
      | Some (Gfun (Internal f')) =>
          if type_eq (type_of_function f) (type_of_function f') then true else false
      | _ => false
      end
  | _ => true
  end.

Theorem semflow_application_symbols_internal :
  match linked with
  | Some p => forallb (fun u => forallb (internal_names_kept p) (Ctypes.prog_defs u)) scoped_units
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma links_sound o : links o = true -> exists p, o = Some p.
Proof. destruct o; simpl; eauto; discriminate. Qed.

Lemma linked_exists : exists p, linked = Some p.
Proof. exact (links_sound linked semflow_units_link). Qed.
