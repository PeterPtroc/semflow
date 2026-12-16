From Coq Require Import List ZArith Lia Relation_Operators.
From Coq Require Strings.String.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Coqlib Errors Globalenvs Integers Maps Memdata Memory Values.
From compcert Require Import Events.
From compcert Require Smallstep.
From SemFlow Require Import BufferClight.
From SemFlow Require Buffer ClightLocal ClightProjection MainBufferEntry MainSharedInit.
From SemFlow Require ProcessCore ProcessLinuxFile ProcessSequential ProgramLink SharedStoreView.

Import ListNotations.
Local Open Scope Z_scope.

Local Definition rename_buffer := ProgramLink.renamed_global BufferClight.prog
  (ProgramLink.ceiling ProgramLink.units) 1.
Definition linked_size := ProgramLink.rename_func rename_buffer f_size.
Definition linked_check := ProgramLink.rename_func rename_buffer f_check.
Local Definition buffer_type := Tstruct _Buffer noattr.
Local Definition buffer_pointer := tptr buffer_type.
Local Definition buffer_base := Ederef (Etempvar _buffer buffer_pointer) buffer_type.
Local Definition capacity_expr := Efield buffer_base _capacity tuint.
Local Definition counts_expr := Efield buffer_base _count (tarray tuint 2).
Local Definition lane_expr i := Ederef (Ebinop Oadd counts_expr (Econst_int (Int.repr i) tint) (tptr tuint)) tuint.

Definition buffer_layout (ge : genv) :=
  match PTree.get _Buffer ge.(genv_cenv) with
  | Some co => field_offset ge _capacity (co_members co) = OK (0, Full) /\
                field_offset ge _count (co_members co) = OK (4, Full)
  | None => False
  end.

Definition resolves (ge : genv) id body :=
  match Genv.find_symbol ge id with
  | Some b => Genv.find_funct_ptr ge b = Some (Internal body)
  | None => False
  end.

Theorem linked_buffer_check_symbols :
  match ProgramLink.linked with
  | Some program =>
    buffer_layout (globalenv program) /\
    resolves (globalenv program) (rename_buffer _size) linked_size /\
    resolves (globalenv program) (rename_buffer _check) linked_check
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition buffer_words m b cap na nb :=
  Mem.load Mint32 m b 0 = Some (Vint (Int.repr cap)) /\
  Mem.load Mint32 m b 4 = Some (Vint (Int.repr na)) /\
  Mem.load Mint32 m b 8 = Some (Vint (Int.repr nb)).

Local Lemma eval_base ge le te m b :
  PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  eval_expr ge le te m buffer_base (Vptr b Ptrofs.zero).
Proof.
  intro Buf. unfold buffer_base. eapply eval_Elvalue with (bf := Full).
  - apply eval_Ederef. constructor. exact Buf.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma field_lvalue ge le te m b fld ty co ofs :
  PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _Buffer ge.(genv_cenv) = Some co -> field_offset ge fld (co_members co) = OK (ofs, Full) ->
  eval_lvalue ge le te m (Efield buffer_base fld ty) b (Ptrofs.repr ofs) Full.
Proof.
  intros Buf InEnv Offset.
  rewrite <- Ptrofs.add_zero_l with (x := Ptrofs.repr ofs).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := ofs) (co := co);
    [exact (eval_base _ _ _ _ _ Buf) | reflexivity | exact InEnv | exact Offset].
Qed.

Local Lemma eval_capacity ge le te m b cap :
  buffer_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  Mem.load Mint32 m b 0 = Some (Vint (Int.repr cap)) ->
  eval_expr ge le te m capacity_expr (Vint (Int.repr cap)).
Proof.
  intros Layout Buf Load. unfold buffer_layout in Layout.
  destruct (PTree.get _Buffer ge.(genv_cenv)) as [co|] eqn:InEnv; [|contradiction].
  destruct Layout as (Offset & _). unfold capacity_expr.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - exact (field_lvalue _ _ _ _ _ _ _ _ _ Buf InEnv Offset).
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Local Lemma eval_lane_address ge le te m b i :
  buffer_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  (i = 0 \/ i = 1) ->
  eval_lvalue ge le te m (lane_expr i) b (Ptrofs.repr (4 + 4*i)) Full.
Proof.
  intros Layout Buf Lane. unfold buffer_layout in Layout.
  destruct (PTree.get _Buffer ge.(genv_cenv)) as [co|] eqn:InEnv; [|contradiction].
  destruct Layout as (_ & Offset). unfold lane_expr.
  apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 4)) (v2 := Vint (Int.repr i)).
  - unfold counts_expr. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr 4) (bf := Full).
    + exact (field_lvalue _ _ _ _ _ _ _ _ _ Buf InEnv Offset).
    + apply deref_loc_reference. reflexivity.
  - constructor.
  - destruct Lane as [-> | ->]; reflexivity.
Qed.

Local Lemma eval_lane ge le te m b i n :
  buffer_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) ->
  (i = 0 \/ i = 1) ->
  Mem.load Mint32 m b (4 + 4*i) = Some (Vint (Int.repr n)) ->
  eval_expr ge le te m (lane_expr i) (Vint (Int.repr n)).
Proof.
  intros Layout Buf Lane Load. eapply eval_Elvalue with (bf := Full).
  - exact (eval_lane_address _ _ _ _ _ _ Layout Buf Lane).
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
    destruct Lane as [-> | ->]; exact Load.
Qed.

Local Definition compare_op c :=
  match c with Ceq => Oeq | Cne => One | Clt => Olt | Cle => Ole | Cgt => Ogt | Cge => Oge end.

Local Lemma positive_unsigned_guard ge f k le te m cmp a b x y yes no :
  typeof a = tuint -> (typeof b = tuint \/ typeof b = tint) ->
  eval_expr ge le te m a (Vint (Int.repr x)) -> eval_expr ge le te m b (Vint (Int.repr y)) ->
  Int.cmpu cmp (Int.repr x) (Int.repr y) = true ->
  ClightLocal.ordinary_step ge (State f (Sifthenelse (Ebinop (compare_op cmp) a b tint) yes no) k le te m)
    (State f yes k le te m).
Proof.
  intros A Types Left Right Holds.
  eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Val.of_bool true); [|reflexivity].
  rewrite <- Holds. eapply eval_Ebinop; [exact Left | exact Right |].
  rewrite A. destruct Types as [-> | ->]; destruct cmp; reflexivity.
Qed.

Local Ltac next_step solve_step :=
  eapply rt1n_trans; [split; [solve_step | reflexivity] |].
Local Ltac next_seq := next_step ltac:(apply ClightLocal.step_seq).
Local Ltac next_skip := next_step ltac:(apply ClightLocal.step_skip_seq).

Local Definition buf_temps f b :=
  PTree.set _buffer (Vptr b Ptrofs.zero) (create_undef_temps (fn_temps f)).

Local Lemma size_entry ge b m :
  function_entry2 ge linked_size [Vptr b Ptrofs.zero] m empty_env (buf_temps linked_size b) m.
Proof.
  constructor.
  - constructor.
  - repeat constructor. cbn. tauto.
  - change (list_disjoint [_buffer] [_t'2; _t'1]).
    unfold list_disjoint. intros x y InParam InTemp Same. subst y.
    destruct InParam as [<- | []]. cbn in InTemp.
    repeat (destruct InTemp as [Distinct | InTemp]; [discriminate Distinct |]). contradiction.
  - constructor.
  - reflexivity.
Qed.

Local Lemma check_entry ge b m :
  function_entry2 ge linked_check [Vptr b Ptrofs.zero] m empty_env (buf_temps linked_check b) m.
Proof.
  constructor.
  - constructor.
  - repeat constructor. cbn. tauto.
  - change (list_disjoint [_buffer] [_t'1; _t'10; _t'9; _t'8; _t'7; _t'6; _t'5; _t'4; _t'3; _t'2]).
    unfold list_disjoint. intros x y InParam InTemp Same. subst y.
    destruct InParam as [<- | []]. cbn in InTemp.
    repeat (destruct InTemp as [Distinct | InTemp]; [discriminate Distinct |]). contradiction.
  - constructor.
  - reflexivity.
Qed.

(* This path is independent of task slots and the caller's continuation. *)
Theorem linked_buffer_size_executes ge b m cap na nb k :
  buffer_layout ge -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  ProcessLinuxFile.unchanged_c_steps ge (Callstate (Internal linked_size) [Vptr b Ptrofs.zero] k m)
    (Returnstate (Vint (Int.repr (na + nb))) (call_cont k) m).
Proof.
  intros Layout (Cap & CountA & CountB & Sum) (_ & LoadA & LoadB).
  assert (RangeA : 0 <= na <= Int.max_unsigned) by (change Int.max_unsigned with 4294967295; lia).
  assert (RangeB : 0 <= nb <= Int.max_unsigned) by (change Int.max_unsigned with 4294967295; lia).
  next_step ltac:(apply ClightLocal.step_internal_function; exact (size_entry ge b m)).
  next_seq.
  next_step ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr na));
    exact (eval_lane _ _ _ _ _ 0 _ Layout (PTree.gss _ _ _) (or_introl eq_refl) LoadA)).
  next_skip. next_seq.
  next_step ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr nb));
    apply (eval_lane ge _ _ m b 1 nb);
      [exact Layout | rewrite PTree.gso by discriminate; apply PTree.gss | now right | exact LoadB]).
  next_skip.
  next_step ltac:(eapply ClightLocal.step_return_1 with (v := Vint (Int.repr (na + nb)));
    [eapply eval_Ebinop with (v1 := Vint (Int.repr na)) (v2 := Vint (Int.repr nb));
      [constructor; rewrite PTree.gso by discriminate; apply PTree.gss | constructor; apply PTree.gss |
       change (Some (Vint (Int.add (Int.repr na) (Int.repr nb))) = Some (Vint (Int.repr (na + nb))));
       unfold Int.add; now rewrite !Int.unsigned_repr by assumption]
    | reflexivity | reflexivity]).
  apply rt1n_refl.
Qed.

Local Lemma prepend_control_path ge s mid :
  ProcessLinuxFile.unchanged_c_steps ge s mid -> forall last,
  ProcessLinuxFile.unchanged_c_steps ge mid last -> ProcessLinuxFile.unchanged_c_steps ge s last.
Proof.
  induction 1 as [s |s next mid Step Tail IH]; intros last Rest; [exact Rest |].
  eapply rt1n_trans with (y := next); [exact Step | exact (IH _ Rest)].
Qed.

Local Ltac lookup_buf_temp :=
  unfold buf_temps; cbn [set_opttemp];
  let rec lookup :=
    lazymatch goal with
    | |- PTree.get ?key (PTree.set ?id ?word ?env) = _ =>
      first [constr_eq key id; exact (@PTree.gss _ key word env)
        | rewrite (@PTree.gso _ key id word env) by discriminate; lookup]
    end in lookup.
Local Ltac eval_buf_temp := apply eval_Etempvar; lookup_buf_temp.
Local Ltac load_buf_cap b cap :=
  next_step ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr cap));
    lazymatch goal with
    | |- eval_expr ?ge ?le ?te ?m _ _ => apply (eval_capacity ge le te m b cap)
    end;
    [assumption | lookup_buf_temp | assumption]).
Local Ltac load_buf_lane b i n :=
  next_step ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr n));
    lazymatch goal with
    | |- eval_expr ?ge ?le ?te ?m _ _ => apply (eval_lane ge le te m b i n)
    end;
    [assumption | lookup_buf_temp | auto | assumption]).
Local Ltac eval_unsigned_condition :=
  cbn [Int.cmpu]; unfold Int.ltu;
  repeat rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia);
  destruct (zlt _ _); simpl; try reflexivity; exfalso; lia.
Local Ltac positive_guard comparison lhs rhs :=
  next_step ltac:(eapply positive_unsigned_guard with (cmp := comparison) (x := lhs) (y := rhs);
    [reflexivity | (left; reflexivity) || (right; reflexivity) | eval_buf_temp | eval_buf_temp || constructor |
     eval_unsigned_condition]).

(* The count marker is tested before capacity, size or any task field. *)
Local Lemma marker_guard ge f k le te m tmp x yes no take :
  PTree.get tmp te = Some (Vint (Int.repr x)) ->
  Int.eq (Int.repr x) (Int.repr 32) = take ->
  ClightLocal.ordinary_step ge
    (State f (Sifthenelse (Ebinop Oeq (Etempvar tmp tuint) (Econst_int (Int.repr 32) tint) tint)
      yes no) k le te m)
    (State f (if take then yes else no) k le te m).
Proof.
  intros Value Test. eapply ClightLocal.step_ifthenelse with (b := take) (v1 := Val.of_bool take).
  - rewrite <- Test. eapply eval_Ebinop with (v1 := Vint (Int.repr x)) (v2 := Vint (Int.repr 32));
      [constructor; exact Value | constructor | reflexivity].
  - destruct take; reflexivity.
Qed.

Local Lemma ordinary_count n : 0 <= n < 32 -> Int.eq (Int.repr n) (Int.repr 32) = false.
Proof.
  intro Range. apply Int.eq_false. intro Eq. apply (f_equal Int.unsigned) in Eq.
  rewrite !Int.unsigned_repr in Eq by (change Int.max_unsigned with 4294967295; lia). lia.
Qed.

Local Ltac marker_test count branch test :=
  next_step ltac:(eapply marker_guard with (x := count) (take := branch); [lookup_buf_temp | test]).

Definition marker_exit : Clight.fundef := External
  (EF_external "_exit"%string (mksignature [AST.Xint] AST.Xvoid cc_default)) [tint] tvoid cc_default.

Local Lemma linked_marker_exit :
  match ProgramLink.linked with
  | Some program =>
    match Genv.find_symbol (globalenv program) (rename_buffer __exit) with
    | Some g => Genv.find_funct_ptr (globalenv program) g = Some marker_exit
    | None => False
    end
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Local Ltac call_marker_exit g Symbol Def :=
  next_step ltac:(eapply ClightLocal.step_call with (vf := Vptr g Ptrofs.zero)
    (tyargs := [tint]) (tyres := tvoid) (cconv := cc_default)
    (fd := marker_exit) (vargs := [Vint Int.one]);
    [reflexivity |
     eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
       [apply eval_Evar_global; [reflexivity | exact Symbol] | apply deref_loc_reference; reflexivity] |
     eapply eval_Econs with (v1 := Vint Int.one); [constructor | reflexivity | constructor] |
     exact Def | reflexivity]); apply rt1n_refl.

(* Even a partially copied slot is allowed here. The first marked lane
   sends control directly to the real linked _exit, with no writes. *)
Theorem linked_marked_check_executes program b m na nb k :
  ProgramLink.linked = Some program ->
  Mem.load Mint32 m b 4 = Some (Vint (Int.repr na)) ->
  Mem.load Mint32 m b 8 = Some (Vint (Int.repr nb)) ->
  (na = 32 \/ nb = 32) ->
  exists cont, ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal linked_check) [Vptr b Ptrofs.zero] k m)
    (Callstate marker_exit [Vint Int.one] cont m).
Proof.
  intros Linked LoadA LoadB Mark.
  pose proof linked_buffer_check_symbols as Sites. rewrite Linked in Sites.
  destruct Sites as (Layout & _).
  pose proof linked_marker_exit as Def. rewrite Linked in Def.
  destruct (Genv.find_symbol (globalenv program) (rename_buffer __exit)) as [g |] eqn:Symbol; [|contradiction].
  destruct (Int.eq (Int.repr na) (Int.repr 32)) eqn:Test.
  - eexists. next_step ltac:(apply ClightLocal.step_internal_function; exact (check_entry _ b m)).
    next_seq. next_seq. load_buf_lane b 0 na. next_skip.
    marker_test na true ltac:(exact Test). call_marker_exit g Symbol Def.
  - assert (nb = 32) as -> by (destruct Mark as [-> | ->]; [discriminate Test | reflexivity]).
    eexists. next_step ltac:(apply ClightLocal.step_internal_function; exact (check_entry _ b m)).
    next_seq. next_seq. load_buf_lane b 0 na. next_skip.
    marker_test na false ltac:(exact Test). next_skip.
    next_seq. next_seq. load_buf_lane b 1 32. next_skip.
    marker_test 32 true ltac:(reflexivity). call_marker_exit g Symbol Def.
Qed.

(* The same checked assertions are used by init, put and get. Slot
   ownership is framed out because the generated check does not inspect it. *)
Theorem linked_buffer_check_executes program b m cap na nb k :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  is_call_cont k ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal linked_check) [Vptr b Ptrofs.zero] k m) (Returnstate Vundef k m).
Proof.
  intros Linked Counts Words Kcall.
  pose proof linked_buffer_check_symbols as Sites. rewrite Linked in Sites.
  destruct Sites as (Layout & Size & _).
  unfold resolves in Size.
  destruct (Genv.find_symbol (globalenv program) (rename_buffer _size)) as [g |] eqn:Symbol; [|contradiction].
  destruct Counts as (Cap & CountA & CountB & Sum).
  destruct Words as (LoadCap & LoadA & LoadB).
  next_step ltac:(apply ClightLocal.step_internal_function; exact (check_entry _ b m)).
  next_seq. next_seq. load_buf_lane b 0 na. next_skip.
  marker_test na false ltac:(apply ordinary_count; lia). next_skip.
  next_seq. next_seq. load_buf_lane b 1 nb. next_skip.
  marker_test nb false ltac:(apply ordinary_count; lia). next_skip.
  next_seq. next_seq. load_buf_cap b cap. next_skip.
  positive_guard Cge cap 2. next_skip.
  next_seq. next_seq. load_buf_cap b cap. next_skip.
  positive_guard Cle cap 32. next_skip.
  next_seq. next_seq. load_buf_lane b 0 na. next_skip. next_seq. load_buf_cap b cap. next_skip.
  positive_guard Clt na cap. next_skip.
  next_seq. next_seq. load_buf_lane b 1 nb. next_skip. next_seq. load_buf_cap b cap. next_skip.
  positive_guard Clt nb cap. next_skip.
  next_seq.
  next_step ltac:(eapply ClightLocal.step_call with (vf := Vptr g Ptrofs.zero)
    (tyargs := [buffer_pointer]) (tyres := tuint) (cconv := cc_default)
    (fd := Internal linked_size) (vargs := [Vptr b Ptrofs.zero]);
    [reflexivity |
     eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
       [apply eval_Evar_global; [reflexivity | exact Symbol] | apply deref_loc_reference; reflexivity] |
     eapply eval_Econs with (v1 := Vptr b Ptrofs.zero); [eval_buf_temp | reflexivity | constructor] |
     exact Size | reflexivity]).
  eapply prepend_control_path.
  - assert (Safe : Buffer.legal_counts cap na nb) by (repeat split; lia).
    assert (Words : buffer_words m b cap na nb) by (repeat split; assumption).
    lazymatch goal with
    | |- ProcessLinuxFile.unchanged_c_steps _ (Callstate _ _ ?size_cont _) _ =>
      exact (linked_buffer_size_executes (globalenv program) b m cap na nb size_cont Layout Safe Words)
    end.
  - cbn [call_cont]. next_step ltac:(apply ClightLocal.step_returnstate).
    next_skip. next_seq. load_buf_cap b cap. next_skip.
    positive_guard Cle (na + nb) cap.
    next_step ltac:(eapply ClightLocal.step_skip_call; [exact Kcall | reflexivity]).
    apply rt1n_refl.
Qed.

Local Lemma synchronized_view_step ge s t view next :
  ProcessCore.import_shared view (ProcessCore.state_mem s) = Some (ProcessCore.state_mem s) ->
  ClightLocal.ordinary_step ge s t ->
  ProcessCore.export_shared view (ProcessCore.state_mem t) = Some next ->
  ProcessSequential.ordinary_view_step ge (s, view) E0 (t, next).
Proof.
  intros Import Step Export. eapply ProcessSequential.OrdinaryViewStep; [exact Import | | exact Export].
  replace (ProcessCore.with_mem s (ProcessCore.state_mem s)) with s by now destruct s. exact Step.
Qed.

Local Lemma control_view_step ge s t view :
  ClightLocal.ordinary_step ge s t -> ProcessCore.state_mem s = ProcessCore.state_mem t ->
  ProcessCore.import_shared view (ProcessCore.state_mem s) = Some (ProcessCore.state_mem s) ->
  ProcessSequential.ordinary_view_step ge (s, view) E0 (t, view).
Proof.
  intros Step Same Import. apply synchronized_view_step; try assumption.
  rewrite <- Same. exact (ProcessCore.shared_snapshot_round_trip _ _ _ Import).
Qed.

Local Ltac next_view solve_step :=
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [solve_step | | reflexivity].
Local Ltac view_control Sync solve_step :=
  next_view ltac:(eapply control_view_step; [solve_step | reflexivity | exact Sync]).

Definition initializer_body entry b cap m :=
  let callee := MainSharedInit.linked_buffer_init in
  State callee (fn_body callee) entry empty_env (MainBufferEntry.buffer_entry_temps b cap) m.

Local Lemma writable_word m view b ofs :
  ProcessCore.import_shared (Some view) m = Some m -> ProcessCore.shared_block view = b ->
  0 <= ofs -> ofs + 4 <= Z.of_nat (length (ProcessCore.shared_bytes view)) -> (4 | ofs) ->
  Mem.valid_access m Mint32 b ofs Writable.
Proof.
  destruct view as [shared bytes]. cbn. intros Import <- Nonnegative Ends Aligned. split; [|exact Aligned].
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Import) as W.
  intros z Range. apply W. change (ofs <= z < ofs + 4) in Range. lia.
Qed.

Local Lemma init_buffer_words m b cap a c final :
  Mem.store Mint32 m b 0 (Vint (Int.repr cap)) = Some a ->
  Mem.store Mint32 a b 4 (Vint Int.zero) = Some c ->
  Mem.store Mint32 c b 8 (Vint Int.zero) = Some final ->
  buffer_words final b cap 0 0.
Proof.
  intros Cap A B. unfold buffer_words. split; [|split].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ B Mint32 b 0) by (right; left; change (4 <= 8); lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ A Mint32 b 0) by (right; left; change (4 <= 4); lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Cap). reflexivity.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ B Mint32 b 4) by (right; left; change (8 <= 8); lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ A). reflexivity.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ B). reflexivity.
Qed.

(* The initializer makes three linked Clight stores and checks their
   resulting counts using the same read-only path as put and get. *)
Theorem linked_buffer_initializer_returns_with_stores program b m cap k view a c after :
  ProgramLink.linked = Some program -> is_call_cont k -> 2 <= cap <= 32 ->
  ProcessCore.shared_block view = b -> 12 <= Z.of_nat (length (ProcessCore.shared_bytes view)) ->
  ProcessCore.import_shared (Some view) m = Some m ->
  Mem.store Mint32 m b 0 (Vint (Int.repr cap)) = Some a ->
  Mem.store Mint32 a b 4 (Vint Int.zero) = Some c ->
  Mem.store Mint32 c b 8 (Vint Int.zero) = Some after ->
  exists next,
    Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
      (initializer_body k b cap m, Some view) E0 (Returnstate Vundef k after, Some next) /\
    buffer_words after b cap 0 0 /\
    ProcessCore.shared_block next = b /\
    length (ProcessCore.shared_bytes next) = length (ProcessCore.shared_bytes view) /\
    ProcessCore.import_shared (Some next) after = Some after.
Proof.
  intros Linked Kcall Bounds Block Length Sync StoreCap StoreA StoreB.
  pose proof linked_buffer_check_symbols as Sites. rewrite Linked in Sites.
  destruct Sites as (Layout & _ & CheckDef).
  unfold resolves in CheckDef.
  destruct (Genv.find_symbol (globalenv program) (rename_buffer _check)) as [g |] eqn:Symbol; [|contradiction].
  destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ Sync StoreCap)
    as (cap_view & ExportCap & SyncCap & BlockCap & LenCap).
  destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ SyncCap StoreA)
    as (a_view & ExportA & SyncA & BlockA & LenA).
  destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ SyncA StoreB)
    as (final & ExportB & SyncB & BlockB & LenB).
  pose proof (init_buffer_words _ _ _ _ _ _ StoreCap StoreA StoreB) as Initialized.
  exists final. split; [|split; [exact Initialized | split; [congruence | split; [congruence | exact SyncB]]]].
  unfold initializer_body.
  assert (PTree.get _buffer (MainBufferEntry.buffer_entry_temps b cap) = Some (Vptr b Ptrofs.zero)) as Buf.
  { unfold MainBufferEntry.buffer_entry_temps. rewrite PTree.gso by discriminate. apply PTree.gss. }
  view_control Sync ltac:(apply ClightLocal.step_seq).
  next_view ltac:(eapply synchronized_view_step;
    [exact Sync
    | eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.zero) (bf := Full)
       (v2 := Vint (Int.repr cap)) (v := Vint (Int.repr cap));
       [unfold buffer_layout in Layout;
        destruct (PTree.get _Buffer (globalenv program).(genv_cenv)) as [co|] eqn:Env; [|contradiction];
        exact (field_lvalue _ _ _ _ _ _ _ _ _ Buf Env (proj1 Layout))
       | constructor; apply PTree.gss | reflexivity
       | eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact StoreCap]]
    | exact ExportCap]).
  view_control SyncCap ltac:(apply ClightLocal.step_skip_seq).
  view_control SyncCap ltac:(apply ClightLocal.step_seq).
  next_view ltac:(eapply synchronized_view_step;
    [exact SyncCap
    | eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr 4) (bf := Full)
        (v2 := Vint Int.zero) (v := Vint Int.zero);
        [exact (eval_lane_address _ _ _ _ _ 0 Layout Buf (or_introl eq_refl))
        | constructor | reflexivity
        | eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact StoreA]]
    | exact ExportA]).
  view_control SyncA ltac:(apply ClightLocal.step_skip_seq).
  view_control SyncA ltac:(apply ClightLocal.step_seq).
  next_view ltac:(eapply synchronized_view_step;
    [exact SyncA
    | eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr 8) (bf := Full)
        (v2 := Vint Int.zero) (v := Vint Int.zero);
        [exact (eval_lane_address _ _ _ _ _ 1 Layout Buf (or_intror eq_refl))
        | constructor | reflexivity
        | eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact StoreB]]
    | exact ExportB]).
  view_control SyncB ltac:(apply ClightLocal.step_skip_seq).
  view_control SyncB ltac:(eapply ClightLocal.step_call with (vf := Vptr g Ptrofs.zero)
    (tyargs := [buffer_pointer]) (tyres := tvoid) (cconv := cc_default)
    (fd := Internal linked_check) (vargs := [Vptr b Ptrofs.zero]);
    [reflexivity |
     eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
       [apply eval_Evar_global; [reflexivity | exact Symbol] | apply deref_loc_reference; reflexivity] |
     eapply eval_Econs with (v1 := Vptr b Ptrofs.zero); [constructor; exact Buf | reflexivity | constructor] |
     exact CheckDef | reflexivity]).
  assert (Buffer.legal_counts cap 0 0) as Safe by (repeat split; lia).
  lazymatch goal with
  | |- Smallstep.star _ _ (Callstate _ _ ?check_cont _, _) E0 _ =>
    pose proof (linked_buffer_check_executes program b after cap 0 0 check_cont Linked Safe Initialized I) as Check
  end.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Check SyncB) as CheckView.
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact CheckView | | reflexivity].
  view_control SyncB ltac:(apply ClightLocal.step_returnstate).
  view_control SyncB ltac:(eapply ClightLocal.step_skip_call; [exact Kcall | reflexivity]).
  apply Smallstep.star_refl.
Qed.

Theorem linked_buffer_initializer_returns program b m cap k view :
  ProgramLink.linked = Some program -> is_call_cont k -> 2 <= cap <= 32 ->
  ProcessCore.shared_block view = b -> 12 <= Z.of_nat (length (ProcessCore.shared_bytes view)) ->
  ProcessCore.import_shared (Some view) m = Some m ->
  exists after next,
    Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
      (initializer_body k b cap m, Some view) E0 (Returnstate Vundef k after, Some next) /\
    buffer_words after b cap 0 0 /\
    ProcessCore.shared_block next = b /\
    length (ProcessCore.shared_bytes next) = length (ProcessCore.shared_bytes view) /\
    ProcessCore.import_shared (Some next) after = Some after.
Proof.
  intros Linked Kcall Bounds Block Length Sync.
  assert (forall ofs, ofs = 0 \/ ofs = 4 \/ ofs = 8 -> Mem.valid_access m Mint32 b ofs Writable) as Words.
  { intros ofs [-> | [-> | ->]]; eapply writable_word; try eassumption; try lia;
      [exists 0 | exists 1 | exists 2]; reflexivity. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr cap)) (Words 0 ltac:(auto))) as (a & StoreCap).
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ StoreCap _ _ _ _ (Words 4 ltac:(auto))) as AccessA.
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) AccessA) as (c & StoreA).
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ StoreCap _ _ _ _ (Words 8 ltac:(auto))) as BeforeB.
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ StoreA _ _ _ _ BeforeB) as AccessB.
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) AccessB) as (d & StoreB).
  exists d. eapply linked_buffer_initializer_returns_with_stores; eassumption.
Qed.

(* The same check and its private size helper run at the projected address
   in the common memory, with no second proof of the guard sequence. *)
Theorem linked_buffer_check_projects program b m cap na nb k image j :
  ProgramLink.linked = Some program -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  is_call_cont k -> ClightProjection.globals_fixed (globalenv program) j -> ClightProjection.blockwise j ->
  ClightProjection.state_projects j (Callstate (Internal linked_check) [Vptr b Ptrofs.zero] k m) image ->
  exists j' image', inject_incr j j' /\ ClightProjection.globals_fixed (globalenv program) j' /\
    ClightProjection.blockwise j' /\
    clos_refl_trans_1n state (ClightLocal.ordinary_step (globalenv program)) image image' /\
    ClightProjection.state_projects j' (Returnstate Vundef k m) image'.
Proof.
  intros Linked Counts Words Kcall Globals Blocks Project.
  assert (forall s t, ProcessLinuxFile.unchanged_c_steps (globalenv program) s t ->
    clos_refl_trans_1n state (ClightLocal.ordinary_step (globalenv program)) s t) as Ordinary.
  { intros s t Path. induction Path as [s |s mid last [Step _] Tail IH].
    - apply rt1n_refl.
    - eapply rt1n_trans; eassumption. }
  eapply ClightProjection.ordinary_path_projects; [|exact Globals | exact Blocks | exact Project].
  apply Ordinary. exact (linked_buffer_check_executes program b m cap na nb k Linked Counts Words Kcall).
Qed.
