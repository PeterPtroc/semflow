From Coq Require Import List Relation_Operators ZArith.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionSharedPath.
From SemFlow Require Buffer ClightLocal ProcessLinuxFile ProgramLink TraceRecordWrite.
Import ListNotations.
Local Open Scope Z_scope.

Definition buffer_name := ProgramLink.renamed_global BufferClight.prog (ProgramLink.ceiling ProgramLink.units) 1.
Definition copy_fn := ProgramLink.rename_func buffer_name f_task_copy.
Definition copy_layout ge :=
  resolves ge (buffer_name _task_copy) copy_fn /\
  @Ctypes.sizeof (genv_cenv ge) Buffer.t_task = 24 /\
  TraceRecordWrite.member_at ge _Buffer _slots 16 /\
  TraceRecordWrite.member_at ge _Task _id 0 /\
  TraceRecordWrite.member_at ge _Task _type 8 /\
  TraceRecordWrite.member_at ge _Task _value 12 /\
  TraceRecordWrite.member_at ge _Task _producer 16.

Lemma mapped_trans ge b n allowed s mid :
  mapped_path ge b n allowed s mid -> forall last,
  mapped_path ge b n allowed mid last -> mapped_path ge b n allowed s last.
Proof.
  induction 1 as [s|s next mid Step Tail IH]; intros last Rest; [exact Rest|].
  eapply rt1n_trans; [exact Step|exact (IH _ Rest)].
Qed.

Definition buffer_helper reg id ty := Scall reg
  (Evar (buffer_name id) (Tfunction [tptr Buffer.t_buffer] ty cc_default))
  [Etempvar _buffer (tptr Buffer.t_buffer)].

Local Lemma helper_call ge f k e te b m n allowed reg id ty fn result :
  resolves ge (buffer_name id) fn -> type_of_function fn = Tfunction [tptr Buffer.t_buffer] ty cc_default ->
  PTree.get (buffer_name id) e = None -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  ProcessLinuxFile.unchanged_c_steps ge
    (Callstate (Internal fn) [Vptr b Ptrofs.zero] (Kcall reg f e te k) m)
    (Returnstate result (Kcall reg f e te k) m) ->
  mapped_path ge b n allowed (State f (buffer_helper reg id ty) k e te m)
    (State f Sskip k e (set_opttemp reg result te) m).
Proof.
  unfold resolves. destruct (Genv.find_symbol ge (buffer_name id)) as [g|] eqn:Symbol; [|contradiction].
  intros Found TypeEq Global Reg Steps. apply unchanged_mapped_path.
  eapply rt1n_trans with (y := Callstate (Internal fn) [Vptr b Ptrofs.zero] (Kcall reg f e te k) m);
    [split; [|reflexivity]|].
  - eapply ClightLocal.step_call with (vf := Vptr g Ptrofs.zero) (tyargs := [tptr Buffer.t_buffer])
      (tyres := ty) (cconv := cc_default) (fd := Internal fn) (vargs := [Vptr b Ptrofs.zero]);
      [reflexivity| | |exact Found|exact TypeEq].
    + eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; assumption|now apply deref_loc_reference].
    + eapply eval_Econs with (v1 := Vptr b Ptrofs.zero); [constructor; exact Reg|reflexivity|constructor].
  - eapply BufferCheckExecution.prepend_control_path; [exact Steps|].
    eapply rt1n_trans; [split; [apply ClightLocal.step_returnstate|reflexivity]|constructor].
Qed.

Theorem mapped_check program f k te b m n allowed cap na nb :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  mapped_path (globalenv program) b n allowed (State f (buffer_helper None _check tvoid) k empty_env te m)
    (State f Sskip k empty_env te m).
Proof.
  intros Linked Counts Words Reg. pose proof linked_buffer_check_symbols as Symbols. rewrite Linked in Symbols.
  exact (helper_call _ f k empty_env te b m n allowed None _check tvoid linked_check Vundef
    (proj2 (proj2 Symbols)) eq_refl eq_refl Reg (linked_buffer_check_executes _ _ _ _ _ _
      (Kcall None f empty_env te k) Linked Counts Words I)).
Qed.

Theorem mapped_size program f k te b m n allowed cap na nb reg :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  mapped_path (globalenv program) b n allowed (State f (buffer_helper (Some reg) _size tuint) k empty_env te m)
    (State f Sskip k empty_env (PTree.set reg (Vint (Int.repr (na + nb))) te) m).
Proof.
  intros Linked Counts Words Reg. pose proof linked_buffer_check_symbols as Symbols. rewrite Linked in Symbols.
  exact (helper_call _ f k empty_env te b m n allowed (Some reg) _size tuint linked_size _
    (proj1 (proj2 Symbols)) eq_refl eq_refl Reg (linked_buffer_size_executes _ _ _ _ _ _
      (Kcall (Some reg) f empty_env te k) (proj1 Symbols) Counts Words)).
Qed.

Theorem linked_copy_layout : match ProgramLink.linked with Some p => copy_layout (globalenv p) | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
