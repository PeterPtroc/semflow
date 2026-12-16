From Coq Require Import List ZArith Lia Relation_Operators Strings.String.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Coqlib Errors Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProcessLinuxFile.
From SemFlow Require Buffer ClightLocal ProgramLink WorkerGet.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation rename := BufferCheckExecution.rename_buffer.
Local Notation get := WorkerGet.scoped_get.
Local Notation buf := (Tstruct _Buffer noattr).
Local Notation task := (Tstruct _Task noattr).
Local Notation word x := (Vint (Int.repr x)).
Definition assertion_fn : Clight.fundef := External
  (EF_external "__assert_fail"%string (mksignature [AST.Xptr;AST.Xptr;AST.Xint;AST.Xptr] AST.Xvoid cc_default))
  [tptr tuchar;tptr tuchar;tuint;tptr tuchar] tvoid cc_default.

(* A shift from [A,B] to [B,B] has copied the second slot, but the
   decrement of count[A] has not run. The ordinary check reads only counts. *)
Definition interrupted_words m b := buffer_words m b 2 1 1 /\
  Mem.load Mint32 m b 24 = Some (word 1) /\ Mem.load Mint32 m b 48 = Some (word 1).

Definition get_layout (ge : genv) :=
  (match PTree.get _Buffer ge.(genv_cenv) with Some co => field_offset ge _slots (co_members co) = OK (16, Full) | None => False end) /\
  (match PTree.get _Task ge.(genv_cenv) with Some co => field_offset ge _type (co_members co) = OK (8, Full) | None => False end) /\
  @Ctypes.sizeof ge task = 24.

Local Lemma get_sites : match ProgramLink.linked with Some program =>
  let ge := globalenv program in get_layout ge /\
  (match Genv.find_symbol ge ___assert_fail with Some fn => Genv.find_funct_ptr ge fn = Some assertion_fn | None => False end) /\
  exists test file func,
    Genv.find_symbol ge (rename ___stringlit_14) = Some test /\
    Genv.find_symbol ge (rename ___stringlit_1) = Some file /\
    Genv.find_symbol ge (rename ___func____2) = Some func
  | None => False end.
Proof. vm_compute. split; [repeat split|split; [reflexivity|do 3 eexists; repeat split]]. Qed.

Local Definition slot_type := Efield (Ederef (Ebinop Oadd
  (Efield (Ederef (Etempvar _buffer (tptr buf)) buf) _slots (tarray task 32))
  (Etempvar _index tuint) (tptr task)) task) _type tint.

Lemma read_slot_type ge le te m b i :
  get_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _index te = Some (word i) -> (i = 0 \/ i = 1) ->
  Mem.load Mint32 m b (24+24*i) = Some (word 1) ->
  eval_expr ge le te m slot_type (word 1).
Proof.
  intros [Off [TypeOff Size]] Base Ix Small Load.
  destruct (PTree.get _Buffer ge.(genv_cenv)) as [bc|] eqn:B; [|contradiction].
  destruct (PTree.get _Task ge.(genv_cenv)) as [tc|] eqn:T; [|contradiction].
  unfold slot_type. eapply eval_Elvalue with (bf := Full) (loc := b)
    (ofs := Ptrofs.add (Ptrofs.repr (16+24*i)) (Ptrofs.repr 8)).
  - eapply eval_Efield_struct with (co := tc); [|reflexivity|exact T|exact TypeOff].
    eapply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr (16+24*i)); [|apply deref_loc_copy; reflexivity].
    apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 16)) (v2 := word i).
    + eapply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr 16).
      * exact (BufferCheckExecution.field_lvalue _ _ _ _ _ _ _ _ _ Base B Off).
      * apply deref_loc_reference. reflexivity.
    + apply eval_Etempvar. exact Ix.
    + cbn [sem_binary_operation sem_add classify_add typeof sem_add_ptr_int].
      Show. rewrite Size. destruct Small as [->| ->]; reflexivity.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|]. destruct Small as [->| ->]; exact Load.
Qed.
