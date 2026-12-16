From Coq Require Import ZArith Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import TraceClight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_actor := Tstruct _Actor noattr.
Definition t_task := Tstruct _Task noattr.
Definition t_run := Tstruct _Run noattr.
Definition t_shared := Tstruct _Shared noattr.
Definition t_record := Tstruct _TraceRecord noattr.
Definition trace_cap : Z := 548.
Definition count_path := [StructField _trace_count].
Definition slot_path i := [ArraySubsc i; StructField _trace].
Definition occupancy_path i := [ArraySubsc i; StructField _count; StructField _buffer].
Definition count_address p := field_address t_shared count_path p.
Definition record_address p i := field_address t_shared (slot_path i) p.

Definition vint z := Vint (Int.repr z).
Definition kind_code (b : bool) : Z := if b then 1 else 0.
Definition kind_byte ev (b : bool) : Z := if Z.eqb ev 5 then 45 else if b then 66 else 65.
Definition no_id : list byte := [Byte.repr 45].
Record LoggedTask := logged_task { task_ptr : val; id_ptr : val; b_task : bool }.
Definition task_param (j : option LoggedTask) := match j with Some x => task_ptr x | None => nullval end.
Definition record_id (j : option LoggedTask) dash := match j with Some x => id_ptr x | None => dash end.
Definition record_kind (j : option LoggedTask) b := match j with Some x => b_task x | None => b end.
Definition task_fields (j : option LoggedTask) : mpred :=
  match j with
  | Some x => (field_at Tsh t_task [StructField _type] (vint (kind_code (b_task x))) (task_ptr x) *
              field_at Tsh t_task [StructField _id] (id_ptr x) (task_ptr x))%logic
  | None => emp
  end.
Definition record_fields actor id pid ev result kind na nb : reptype t_record :=
  (actor, (id, (Vint pid, (vint ev, (Vint result, (vint kind, (vint na, vint nb))))))).
Definition uncommitted p i :=
  if zlt i trace_cap then data_at_ Tsh t_record (record_address p i) else emp.
Definition trace_count p i := field_at Tsh t_shared count_path (vint i) p.
Definition record_slot p i actor id pid ev result kind na nb :=
  data_at Tsh t_record (record_fields actor id pid ev result kind na nb) (record_address p i).
Definition errno_at ep e := data_at Tsh tint (Vint e) ep.

Definition errno_spec := DECLARE ___errno_location
  WITH ep : val, e : int
  PRE [] PROP () PARAMS () SEP (errno_at ep e)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_at ep e).
Definition atomic_load_spec := DECLARE ___atomic_load_4
  WITH ptr : val, n : Z
  PRE [ tptr tvoid, tint ] PROP () PARAMS (ptr; vint 2) SEP (data_at Tsh tuint (vint n) ptr)
  POST [ tuint ] PROP () RETURN (vint n) SEP (data_at Tsh tuint (vint n) ptr).
Definition atomic_store_spec := DECLARE ___atomic_store_4
  WITH ptr : val, n : Z, n' : Z
  PRE [ tptr tvoid, tuint, tint ] PROP () PARAMS (ptr; vint n'; vint 3) SEP (data_at Tsh tuint (vint n) ptr)
  POST [ tvoid ] PROP () RETURN () SEP (data_at Tsh tuint (vint n') ptr).

Definition fixed_inputs run p actor b j na nb gv : list mpred :=
  [field_at Tsh t_run [StructField _shared] p run;
   field_at Tsh t_actor [StructField _type] (vint (kind_code b)) actor;
   task_fields j;
   field_at Tsh t_shared (occupancy_path 0) (vint na) p;
   field_at Tsh t_shared (occupancy_path 1) (vint nb) p;
   cstring Ers no_id (gv ___stringlit_1)].
Definition trace_locked_spec := DECLARE _trace_locked
  WITH run : val, p : val, actor : val, b : bool, j : option LoggedTask, pid : int,
       ev : Z, result : int, na : Z, nb : Z, i : Z, ep : val, e : int, gv : globals
  PRE [ tptr t_run, tint, tptr t_actor, tint, tptr t_task, tint ]
    PROP (0 <= i <= Int.max_unsigned; 0 <= ev <= 5; 0 <= na <= 32; 0 <= nb <= 32;
          match j with Some x => isptr (id_ptr x) | None => True end)
    PARAMS (run; vint ev; actor; Vint pid; task_param j; Vint result) GLOBALS (gv)
    SEP (trace_count p i; uncommitted p i; errno_at ep e;
         fold_right_sepcon (fixed_inputs run p actor b j na nb gv))
  POST [ tint ]
    PROP () RETURN (if zlt i trace_cap then vint 0 else vint (-1))
    SEP ((if zlt i trace_cap then
           trace_count p (i + 1) *
           record_slot p i actor (record_id j (gv ___stringlit_1)) pid ev result
             (kind_byte ev (record_kind j b)) na nb * errno_at ep e
         else trace_count p i * uncommitted p i * errno_at ep (Int.repr 75))%logic;
         fold_right_sepcon (fixed_inputs run p actor b j na nb gv)).

Definition Gprog : funspecs :=
  ltac:(with_library prog [errno_spec; atomic_load_spec; atomic_store_spec; trace_locked_spec]).

Lemma dash_is_literal : gvar_init v___stringlit_1 = [Init_int8 (Int.repr 45); Init_int8 Int.zero].
Proof. reflexivity. Qed.

Ltac trace_if register value :=
  lazymatch goal with
  | |- semax _ (PROPx ?ps (LOCALx ?qs (SEPx ?rs))) _ _ =>
      forward_if (PROPx ps (LOCALx (temp register value :: qs) (SEPx rs)))
  end.

Lemma compatible_record p i : field_compatible t_shared count_path p ->
  0 <= i < trace_cap -> field_compatible t_shared (slot_path i) p.
Proof.
  intros Count Space.
  unfold count_path in Count. unfold slot_path.
  rewrite !field_compatible_cons in *. split.
  - change (0 <= i < 548). exact Space.
  - rewrite field_compatible_cons.
    change (in_members _trace (co_members (get_co _Shared)) /\ field_compatible t_shared [] p).
    split; [vm_compute; auto | exact (proj2 Count)].
Qed.

Lemma record_address_eval p i : 0 <= i < trace_cap -> field_compatible t_shared (slot_path i) p ->
  force_val (sem_binary_operation' Oadd (tarray t_record 548) tuint
    (eval_field t_shared _trace p) (Vint (Int.repr i))) = record_address p i.
Proof.
  intros Space Compatible. unfold record_address.
  rewrite field_compatible_field_address by exact Compatible.
  destruct Compatible as [Pointer _]. destruct p; try contradiction.
  change (Vptr b (Ptrofs.add (Ptrofs.add i0 (Ptrofs.repr 792))
    (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.repr (Int.unsigned (Int.repr i))))) =
    offset_val (792 + 32 * i) (Vptr b i0)).
  rewrite Int.unsigned_repr by (unfold trace_cap in Space; rep_lia).
  rewrite ptrofs_mul_repr.
  exact (offset_offset_val (Vptr b i0) 792 (32 * i)).
Qed.

Lemma task_id_valid job jid :
  field_at Tsh t_task [StructField _id] jid job |-- valid_pointer job.
Proof.
  apply field_at_valid_ptr0; [auto with valid_pointer | reflexivity | reflexivity].
Qed.
#[local] Hint Resolve task_id_valid : valid_pointer.

Lemma kind_byte_bound ev b : 0 <= kind_byte ev b <= 255.
Proof. unfold kind_byte; destruct (ev =? 5), b; lia. Qed.

Ltac atomic_address Count :=
  entailer!; unfold count_address;
  rewrite field_compatible_field_address by exact Count;
  match type of Count with
  | field_compatible _ _ ?p => destruct p; try contradiction; reflexivity
  end.

Ltac trace_begin_record p i Space Record :=
  do 2 forward;
  lazymatch goal with
  | |- context [temp _record ?address] =>
      replace address with (record_address p i)
        by (symmetry; exact (record_address_eval p i Space Record))
  end;
  forward.

Lemma byte_store_range z : 0 <= z <= 255 -> Int.zero_ext 8 (Int.repr z) = Int.repr z.
Proof.
  intro Range. apply zero_ext_inrange. change (two_p 8 - 1) with 255.
  rewrite Int.unsigned_repr by rep_lia. lia.
Qed.

Ltac publish_record p i Count ev b :=
  unfold vint in *; do 5 forward;
  forward_call (count_address p, i, i + 1);
  [ atomic_address Count | ]; forward;
  unfold record_slot, record_fields, vint;
  rewrite (field_at_data_at Tsh t_shared [StructField _trace_count]);
  unfold count_address, count_path;
  pose proof (kind_byte_bound ev b);
  rewrite !byte_store_range by lia;
  cancel.

Theorem body_trace_locked : semax_body Vprog Gprog f_trace_locked trace_locked_spec.
Proof.
  start_function.
  unfold fixed_inputs, fold_right_sepcon, trace_count, occupancy_path, count_path in *.
  repeat progress flatten_sepcon_in_SEP. normalize.
  forward.
  assert_PROP (field_compatible t_shared count_path p) as Count by (unfold count_path; entailer!).
  rewrite (field_at_data_at Tsh t_shared [StructField _trace_count]).
  forward_call (count_address p, i).
  { atomic_address Count. }
  unfold vint in *.
  forward_if.
  - assert (trace_cap <= i) as Full by (unfold trace_cap; rep_lia).
    forward_call (ep,e).
    unfold errno_at. forward. fold (errno_at ep (Int.repr 75)).
    forward.
    unfold fixed_inputs, fold_right_sepcon, trace_count, count_path, occupancy_path.
    destruct (zlt i trace_cap); [lia |].
    rewrite (field_at_data_at Tsh t_shared [StructField _trace_count]).
    unfold count_address, count_path, vint in *. entailer!.
  - assert (0 <= i < trace_cap) as Space by (unfold trace_cap; rep_lia).
    unfold uncommitted; if_tac; [|lia].
    pose proof (compatible_record p i Count Space) as Record.
    destruct j as [[job jid bt] |]; cbn [task_param task_fields task_ptr id_ptr b_task record_kind record_id] in *.
    + repeat progress flatten_sepcon_in_SEP.
      assert_PROP (isptr job) as JobPtr by entailer!.
      trace_if _t'3 (Vint (Int.repr (kind_code bt))).
      * subst job. contradiction.
      * unfold vint in *. do 2 forward. entailer!.
      * trace_begin_record p i Space Record.
        trace_if _t'4 jid.
        -- subst job. contradiction.
        -- do 2 forward. entailer!.
        -- do 4 forward.
           trace_if _t'5 (vint (kind_byte ev bt)).
           ++ forward. entailer!.
           ++ assert (Z.eqb ev 5 = false) as NoReap by now apply Z.eqb_neq.
              destruct bt; cbn [kind_code] in *; forward_if;
                try solve [exfalso; intuition congruence]; do 2 forward; entailer!;
                unfold kind_byte; now rewrite NoReap.
           ++ publish_record p i Count ev bt.
    + trace_if _t'3 (Vint (Int.repr (kind_code b))).
      * do 2 forward. entailer!.
      * contradiction.
      * trace_begin_record p i Space Record.
        trace_if _t'4 (gv ___stringlit_1).
        -- forward. entailer!.
        -- contradiction.
        -- do 4 forward.
           trace_if _t'5 (vint (kind_byte ev b)).
           ++ forward. entailer!.
           ++ assert (Z.eqb ev 5 = false) as NoReap by now apply Z.eqb_neq.
              destruct b; cbn [kind_code] in *; forward_if;
                try solve [exfalso; intuition congruence]; do 2 forward; entailer!;
                unfold kind_byte; now rewrite NoReap.
           ++ publish_record p i Count ev b.
Qed.
