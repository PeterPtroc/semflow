From Coq Require Import Bool List ZArith Lia.
From compcert Require Import AST Ctypes Clight Cop Integers Values Memory Memdata Maps Clightdefs.
From VST.veric Require Import Clight_lemmas.
From SemFlow Require Import ProcessCore.
From SemFlow Require ClightLocal.

Local Open Scope Z_scope.

Definition map_failed_expr : expr :=
  Ecast (Eunop Oneg (Econst_int Int.one tint) tint) (tptr tvoid).
Definition map_failed_value : val := Vptrofs Ptrofs.mone.

Local Lemma map_failed_encoding : map_failed_value = Vlong Int64.mone.
Proof.
  change (Vlong (Int64.repr (Ptrofs.unsigned Ptrofs.mone)) = Vlong Int64.mone).
  rewrite Ptrofs.unsigned_mone.
  change (Vlong (Int64.repr (Int64.modulus - 1)) = Vlong Int64.mone).
  now rewrite <- Int64.unsigned_mone, Int64.repr_unsigned.
Qed.

Definition guard_operator (test_failed : bool) := if test_failed then Oeq else One.
Definition guard_expr test_failed tmp ty :=
  Ebinop (guard_operator test_failed) (Etempvar tmp (tptr ty)) map_failed_expr tint.
Definition guard_stmt test_failed tmp ty yes no := Sifthenelse (guard_expr test_failed tmp ty) yes no.

Local Lemma eval_map_failed ge le te m :
  eval_expr ge le te m map_failed_expr map_failed_value.
Proof.
  eapply eval_Ecast with (v1 := Vint Int.mone).
  - eapply eval_Eunop with (v1 := Vint Int.one); constructor || reflexivity.
  - change (Some (Vlong (Int64.repr (Int.signed Int.mone))) = Some map_failed_value).
    rewrite Int.signed_mone, map_failed_encoding. reflexivity.
Qed.

(* CompCert 3.15 does not compare a memory block against the nonzero
   integer used by the Linux ABI to encode MAP_FAILED. *)
Theorem stock_map_comparison_undefined ge le te m b ofs test_failed tmp ty v :
  PTree.get tmp te = Some (Vptr b ofs) ->
  ~ eval_expr ge le te m (guard_expr test_failed tmp ty) v.
Proof.
  intros Loaded Eval.
  assert (eval_expr ge le te m (Etempvar tmp (tptr ty)) (Vptr b ofs)) as Ptr
    by (constructor; exact Loaded).
  unfold guard_expr in Eval. inversion Eval; subst;
    try solve [match goal with Lv : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion Lv end].
  match goal with
  | L : eval_expr _ _ _ _ (Etempvar tmp _) _, R : eval_expr _ _ _ _ map_failed_expr _ |- _ =>
    pose proof (eval_expr_fun Ptr L); pose proof (eval_expr_fun (eval_map_failed ge le te m) R); subst
  end.
  destruct test_failed; discriminate.
Qed.

(* This representation is used only at the two equality observations.
   Linux returns a page-aligned address on success and the all-ones word
   on failure. Parity is the part of alignment needed by this comparison. *)
Inductive mmap_word (m : mem) : val -> int64 -> bool -> Prop :=
| FailedWord : mmap_word m map_failed_value Int64.mone true
| MappedWord b address :
    Mem.valid_pointer m b 0 = true -> (2 | Int64.unsigned address) ->
    mmap_word m (Vptr b Ptrofs.zero) address false.

Theorem linux_mmap_word_test m v address failed :
  mmap_word m v address failed -> Int64.eq address Int64.mone = failed.
Proof.
  intros Rep. inversion Rep; subst.
  - apply Int64.eq_true.
  - apply Int64.eq_false. intro Same. subst address.
    match goal with D : (2 | Int64.unsigned Int64.mone) |- _ => destruct D as [n Even] end.
    rewrite Int64.unsigned_mone in Even.
    change (18446744073709551615 = n * 2) in Even. lia.
Qed.

(* Execute the comparison on the concrete address word using the stock
   CompCert evaluator. The abstract block is retained outside this test. *)
Theorem mmap_guard_on_address_word ge le te m v address failed test_failed tmp ty :
  mmap_word m v address failed ->
  eval_expr ge le (PTree.set tmp (Vlong address) te) m (guard_expr test_failed tmp ty)
    (Val.of_bool (Bool.eqb test_failed failed)).
Proof.
  intro Encodes. rewrite <- (linux_mmap_word_test _ _ _ _ Encodes).
  eapply eval_Ebinop with (v1 := Vlong address) (v2 := map_failed_value).
  - constructor. apply PTree.gss.
  - apply eval_map_failed.
  - rewrite map_failed_encoding. destruct test_failed.
    + change (Some (Val.of_bool (Int64.eq address Int64.mone)) =
        Some (Val.of_bool (Bool.eqb true (Int64.eq address Int64.mone)))).
      now destruct (Int64.eq address Int64.mone).
    + change (Some (Val.of_bool (negb (Int64.eq address Int64.mone))) =
        Some (Val.of_bool (Bool.eqb false (Int64.eq address Int64.mone)))).
      now destruct (Int64.eq address Int64.mone).
Qed.

Inductive linux_step (ge : genv) : state -> state -> Prop :=
| LinuxOrdinary s s' : ClightLocal.ordinary_step ge s s' -> linux_step ge s s'
| LinuxMappedGuard f k le te m b test_failed tmp ty yes no :
    PTree.get tmp te = Some (Vptr b Ptrofs.zero) ->
    Mem.valid_pointer m b 0 = true ->
    linux_step ge (State f (guard_stmt test_failed tmp ty yes no) k le te m)
      (State f (if test_failed then no else yes) k le te m).

Theorem mapped_guard_matches_abi ge f k le te m b test_failed tmp ty yes no address :
  PTree.get tmp te = Some (Vptr b Ptrofs.zero) ->
  mmap_word m (Vptr b Ptrofs.zero) address false ->
  linux_step ge (State f (guard_stmt test_failed tmp ty yes no) k le te m)
    (State f (if test_failed then no else yes) k le te m) /\
  ClightLocal.ordinary_step ge
    (State f (guard_stmt test_failed tmp ty yes no) k le (PTree.set tmp (Vlong address) te) m)
    (State f (if test_failed then no else yes) k le (PTree.set tmp (Vlong address) te) m).
Proof.
  intros Loaded Rep. split.
  - eapply LinuxMappedGuard; [exact Loaded | now inversion Rep].
  - replace (if test_failed then no else yes) with (if Bool.eqb test_failed false then yes else no)
      by (now destruct test_failed).
    eapply ClightLocal.step_ifthenelse.
    + exact (mmap_guard_on_address_word _ _ _ _ _ _ _ _ _ _ Rep).
    + destruct test_failed; reflexivity.
Qed.

Theorem failed_guard_uses_stock_step ge f k le te m test_failed tmp ty yes no :
  PTree.get tmp te = Some map_failed_value ->
  ClightLocal.ordinary_step ge (State f (guard_stmt test_failed tmp ty yes no) k le te m)
    (State f (if test_failed then yes else no) k le te m).
Proof.
  intro Loaded. eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool test_failed).
  - eapply eval_Ebinop with (v1 := map_failed_value) (v2 := map_failed_value).
    + constructor. exact Loaded.
    + apply eval_map_failed.
    + rewrite map_failed_encoding. destruct test_failed; reflexivity.
  - destruct test_failed; reflexivity.
Qed.

Theorem stock_schedule_is_linux_schedule ge w pid event w' :
  schedule clight_internal_step ge w pid event w' -> schedule linux_step ge w pid event w'.
Proof.
  destruct 1 as [w w' pid p s imported event l region Present Live Import Reduce Export].
  eapply Scheduled; [exact Present | exact Live | exact Import | | exact Export].
  destruct Reduce; try solve [econstructor; eassumption].
  apply ReduceC; [assumption | now apply LinuxOrdinary].
Qed.

(* The scheduler obtains validity from a nonempty active mapping and
   the usual import, then exports the same bytes across the guard. *)
Theorem mapped_guard_schedules ge w pid p f k le te m imported view test_failed tmp ty yes no :
  PTree.get pid (processes w) = Some p ->
  life p = Running (State f (guard_stmt test_failed tmp ty yes no) k le te m) ->
  mapping w = Some view -> shared_bytes view <> nil ->
  PTree.get tmp te = Some (Vptr (shared_block view) Ptrofs.zero) ->
  import_shared (mapping w) m = Some imported ->
  schedule linux_step ge w pid CStep
    (update_life w pid p (Running (State f (if test_failed then no else yes) k le te imported))).
Proof.
  intros Present Live Map Nonempty Loaded Import.
  pose proof (shared_snapshot_round_trip _ _ _ Import) as Export.
  assert (Mem.valid_pointer imported (shared_block view) 0 = true) as Valid.
  { apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies with (p1 := Readable); [|constructor].
    rewrite Map in Import.
    pose proof (imported_view_is_current _ _ _ Import) as Bytes.
    apply Mem.loadbytes_range_perm in Bytes. apply Bytes. destruct (shared_bytes view); cbn in *; lia || contradiction. }
  destruct w as [procs region current ledger].
  eapply Scheduled with (w' := host procs region current ledger);
    [exact Present | exact Live | exact Import | | exact Export].
  apply ReduceC; [exact I |]. eapply LinuxMappedGuard; eassumption.
Qed.
