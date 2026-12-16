From Coq Require Import ZArith Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import WorkerClight.
From SemFlow Require Input WorkerDelay.

#[export] Instance CompSpecs : compspecs := WorkerDelay.CompSpecs.

(* Extract the whole calculation, including the load from the local Task.
   The shape/uniqueness check below is against the generated f_consume. *)
Fixpoint find_result (s : statement) : list statement :=
  match s with
  | Ssequence (Sset before _ as load) (Sset dst _) =>
      (if peq before _result then [load] else []) ++ (if peq dst _result then [s] else [])
  | Sset dst _ => if peq dst _result then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_result p ++ find_result q
  | _ => []
  end.
Definition calculate :=
  Ssequence (Sset _t'20 (Efield (Evar _task (Tstruct _Task noattr)) _value tint))
    (Sset _result (Ebinop Oadd (Ebinop Omul (Econst_int (Int.repr 2) tint)
      (Etempvar _t'20 tint) tint) (Econst_int (Int.repr 1) tint) tint)).
Theorem calculation_occurs_in_consume : find_result (fn_body f_consume) = [calculate].
Proof. reflexivity. Qed.

Definition consumer_context := func_tycontext f_consume WorkerDelay.Vprog WorkerDelay.Gprog nil.
Definition task_type := Tstruct _Task noattr.

Theorem consume_calculation {Espec : OracleKind} sh p job :
  semax consumer_context
    (PROP (readable_share sh; -1000 <= Input.task_value job <= 1000)
     LOCAL (lvar _task task_type p)
     SEP (field_at sh task_type [StructField _value] (Vint (Int.repr (Input.task_value job))) p))
    (hd Sskip (find_result (fn_body f_consume)))
    (normal_ret_assert
      (PROP () LOCAL (temp _result (Vint (Int.repr (Input.process_task job))); lvar _task task_type p)
       SEP (field_at sh task_type [StructField _value] (Vint (Int.repr (Input.task_value job))) p))).
Proof.
  rewrite calculation_occurs_in_consume.
  cbn [hd]. unfold calculate, task_type, consumer_context.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward.
  forward.
  entailer!.
Qed.
