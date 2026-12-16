From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessReadOnly ProcessSleep ProcessWritev TraceClight TraceWriteAll WriteAllEntry WriteAllAdvance WriteAllIO WritevMemory.
From SemFlow Require ClightLocal ConfigNumberEntry IpcMutexComposition MainReapReturn ProcessLinuxFile ProcessPrivateStore ProcessSequential ProgramLink ScalarStore TraceRecordWrite WaitOracle.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition write_all_errno_regs regs cell err :=
  PTree.set _t'9 (Vint err) (PTree.set _t'2 cell (PTree.set _n (word64 (-1)) (PTree.set _t'1 (word64 (-1)) regs))).
Definition write_all_negative_target caller regs cell err m :=
  if Int.eq err (Int.repr 4) then at_write_all_test caller (write_all_errno_regs regs cell err) m
  else Returnstate (Vint Int.mone) caller m.

Local Ltac readonly rule := eapply Relation_Operators.rt1n_trans; [split; [|rule]; reflexivity |].
Local Ltac ordinary rule := readonly ltac:(apply ReduceC; [exact I | rule]).
Local Ltac seq := ordinary ltac:(apply ClightLocal.step_seq).
Local Ltac skip := ordinary ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_write_all_negative_checks_errno program w pid p caller regs m err :
  ProgramLink.linked = Some program -> is_call_cont caller ->
  Mem.loadv Mint32 m (errno_cell p) = Some (Vint err) ->
  readonly_c_steps (globalenv program) pid p w
    (Returnstate (word64 (-1)) (writev_cont caller regs) m)
    (write_all_negative_target caller regs (errno_cell p) err m).
Proof.
  intros Linked Caller Loaded.
  assert (Call : call_cont caller = caller) by (destruct caller; try contradiction; reflexivity).
  pose proof MainReapReturn.linked_errno_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  unfold writev_cont.
  ordinary ltac:(apply ClightLocal.step_returnstate). skip.
  ordinary ltac:(eapply ClightLocal.step_set with (v := word64 (-1)); apply eval_Etempvar, PTree.gss). skip.
  seq.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := word64 (-1)) (v2 := Vint Int.zero);
     [apply eval_Etempvar, PTree.gss | constructor | reflexivity] | reflexivity]).
  do 2 seq.
  ordinary ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference] | apply eval_Enil | exact Function | reflexivity]).
  readonly ltac:(apply ReduceErrno).
  ordinary ltac:(apply ClightLocal.step_returnstate). skip. seq.
  ordinary ltac:(eapply ClightLocal.step_set with (v := Vint err);
    eapply MainReapReturn.evaluate_wait_errno with (ep := errno_cell p); [apply PTree.gss | exact Loaded]). skip.
  assert (Test : forall ve,
    @Clight.eval_expr (globalenv program) ve (write_all_errno_regs regs (errno_cell p) err) m
      (Ebinop Oeq (Etempvar _t'9 tint) (Econst_int (Int.repr 4) tint) tint) (Val.of_bool (Int.eq err (Int.repr 4)))).
  { intro ve. eapply eval_Ebinop with (v1 := Vint err) (v2 := Vint (Int.repr 4));
      [apply eval_Etempvar, PTree.gss | constructor | reflexivity]. }
  unfold write_all_negative_target. destruct (Int.eq err (Int.repr 4)) eqn:Retry.
  - ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue); [apply Test | reflexivity]).
    do 2 ordinary ltac:(apply ClightLocal.step_continue_seq).
    ordinary ltac:(apply ClightLocal.step_skip_or_continue_loop1; now right).
    ordinary ltac:(apply ClightLocal.step_skip_loop2).
    apply Relation_Operators.rt1n_refl.
  - ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [apply Test | reflexivity]).
    skip.
    replace (Returnstate (Vint Int.mone) caller m) with (Returnstate (Vint Int.mone) (call_cont caller) m) by now rewrite Call.
    ordinary ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.mone); [eapply eval_Eunop; [constructor | reflexivity] | reflexivity | reflexivity]).
    apply Relation_Operators.rt1n_refl.
Qed.

Theorem scheduled_write_all_negative_checks_errno program w now sleeps out p caller regs jm err F :
  let pid := file_owner out in
  let next := write_all_negative_target caller regs (errno_cell p) err (m_dry jm) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (Returnstate (word64 (-1)) (writev_cont caller regs) (m_dry jm)) ->
  import_shared (mapping w) (m_dry jm) = Some (m_dry jm) ->
  app_pred (errno_word (errno_cell p) err * F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running next)) now sleeps) out).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Synced Owned.
  pose proof (ScalarStore.load_owned_scalar jm tint Mint32 (errno_cell p) (Vint err) F (Vint err)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned) as Load.
  pose proof (linked_write_all_negative_checks_errno program w (file_owner out) p caller regs (m_dry jm) err Linked Caller Load) as Path.
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path w p (mapping w) eq_refl Found At eq_refl Synced) as Scheduled.
  eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; [exact Linked | exact Idle |].
  unfold ProcessSequential.install_view in Scheduled. destruct w. exact Scheduled.
Qed.

Definition writev_errno (result : writev_outcome) : option Z :=
  match result with
  | Transferred _ => None
  | WritevInterrupted => Some 4
  | WritevFailed error => Some error
  end.

Theorem scheduled_write_all_negative_transfer_routes program w now sleeps out p caller regs jm view table pre rem original e F result error reply :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let request := at_write_all_writev caller regs fd (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p -> life p = Running request ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  writev_errno result = Some error ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev result) reply ->
  exists final,
    let next := write_all_negative_target caller regs (errno_cell p) (Int.repr error) (m_dry final) in
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running next)) now sleeps) out) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    vectors_frame table pre rem original (errno_cell p) (Int.repr error) F (m_phi final) /\
    (Int.eq (Int.repr error) (Int.repr 4) = true <-> result = WritevInterrupted).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Mapped Current Private Owned Error Step.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (request := at_write_all_writev caller regs fd (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm)) in *.
  assert (Sync : import_shared (mapping w) (state_mem request) = Some (m_dry jm)) by (rewrite Mapped; exact Current).
  destruct (WriteAllIO.scheduled_writev_inv w now sleeps out p request (m_dry jm) result reply Found At Sync Step)
    as (ret & bytes & region & Transfer & Export & Reply).
  pose proof (WriteAllIO.writev_reply_preserves_import p fd (file_contents out) request result ret bytes view
    Private Current Transfer) as RetSync.
  assert (Effect : exists dry,
      set_errno p (m_dry jm) error = Some dry /\ ret = Returnstate (word64 (-1)) (writev_cont caller regs) dry /\
      bytes = file_contents out /\ (Int.eq (Int.repr error) (Int.repr 4) = true <-> result = WritevInterrupted)).
  { unfold request, at_write_all_writev in Transfer. inversion Transfer; subst.
    match goal with T : transfer _ _ _ _ _ _ _ _ |- _ => destruct T as [n Len Bound | dry Stored | err dry Range Other Stored] end.
    - discriminate Error.
    - cbn [writev_errno] in Error. injection Error as <-. exists dry.
      split; [exact Stored |]. split; [reflexivity |]. split; [reflexivity |]. split; reflexivity.
    - cbn [writev_errno] in Error. injection Error as <-. exists dry. split; [exact Stored |]. split; [reflexivity |]. split; [reflexivity |].
      split; [|discriminate]. intro Same. apply Int.same_if_eq in Same. apply (f_equal Int.signed) in Same.
      rewrite !Int.signed_repr in Same by rep_lia. contradiction. }
  destruct Effect as (dry & Stored & -> & -> & Route).
  cbn [state_mem] in RetSync, Export.
  rewrite Mapped, (shared_snapshot_round_trip _ _ _ RetSync) in Export. injection Export as <-.
  destruct (vectors_errno_store_and_ghost _ _ _ _ _ _ _ _ _ _ Owned Stored) as (final & Dry & Ghost & FinalOwned).
  assert (SameHost : host (processes w) (Some view) (semaphore_set w) (adjustments w) = w).
  { destruct w; cbn in Mapped. now subst. }
  rewrite SameHost, <- Dry in Reply. destruct out as [owner descriptor contents]; cbn [file_owner file_descriptor file_contents] in *. subst reply.
  set (returned := Returnstate (word64 (-1)) (writev_cont caller regs) (m_dry final)) in *.
  set (w_ret := update_life w pid p (Running returned)).
  set (p_ret := process (parent_pid p) (errno_cell p) (Running returned)).
  assert (Errno : app_pred (errno_word (errno_cell p_ret) (Int.repr error) * VST.msl.seplog.TT)%logic (m_phi final)).
  { eapply use_derives; [|exact FinalOwned]. unfold vectors_frame, p_ret. cbn [errno_cell]. cancel. }
  assert (Ready : import_shared (mapping w_ret) (m_dry final) = Some (m_dry final)).
  { change (import_shared (mapping w) (m_dry final) = Some (m_dry final)). now rewrite Mapped, Dry. }
  pose proof (scheduled_write_all_negative_checks_errno program w_ret now sleeps
    (output_file pid fd contents) p_ret caller regs final (Int.repr error) _ Linked Caller Idle
    (PTree.gss _ _ _) eq_refl Ready Errno) as Resume.
  unfold w_ret, p_ret, update_life, replace_processes in Resume. cbn in Resume. rewrite PTree.set2 in Resume.
  exists final. cbn zeta. split; [exact Resume |].
  split; [now rewrite Dry |]. exact (conj Ghost (conj FinalOwned Route)).
Qed.

Local Definition set_eio := Sassign (Ederef (Etempvar _t'3 (tptr tint)) tint) (Econst_int (Int.repr 5) tint).
Local Definition fail_return := Sreturn (Some (Eunop Oneg (Econst_int Int.one tint) tint)).
Local Definition zero_tail := match WriteAllEntry.after_write_pair with
  | Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Local Definition zero_cont caller := Kseq fail_return (Kseq zero_tail (WriteAllAdvance.outer_cont caller)).
Local Definition zero_regs regs cell :=
  PTree.set _t'3 cell (PTree.set _n (word64 0) (PTree.set _t'1 (word64 0) regs)).
Definition at_write_all_zero_store caller regs cell m := State TraceWriteHeaderCall.write_all_func
  set_eio (zero_cont caller) empty_env (zero_regs regs cell) m.

Theorem linked_write_all_zero_reaches_errno_store program w pid p caller regs m :
  ProgramLink.linked = Some program ->
  readonly_c_steps (globalenv program) pid p w
    (Returnstate (word64 0) (writev_cont caller regs) m)
    (at_write_all_zero_store caller regs (errno_cell p) m).
Proof.
  intro Linked.
  pose proof MainReapReturn.linked_errno_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  unfold writev_cont, at_write_all_zero_store.
  ordinary ltac:(apply ClightLocal.step_returnstate). skip.
  ordinary ltac:(eapply ClightLocal.step_set with (v := word64 0); apply eval_Etempvar, PTree.gss). skip.
  seq.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := word64 0) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss | constructor | reflexivity] | reflexivity]). skip.
  seq.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := word64 0) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss | constructor | reflexivity] | reflexivity]).
  do 2 seq.
  ordinary ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference] | apply eval_Enil | exact Function | reflexivity]).
  readonly ltac:(apply ReduceErrno).
  ordinary ltac:(apply ClightLocal.step_returnstate). skip.
  apply Relation_Operators.rt1n_refl.
Qed.

Lemma zero_store_path ge caller regs m final view b ofs :
  is_call_cont caller -> import_shared (Some view) m = Some m -> import_shared (Some view) final = Some final ->
  Mem.store Mint32 m b (Ptrofs.unsigned ofs) (Vint (Int.repr 5)) = Some final ->
  Smallstep.star ProcessSequential.ordinary_view_step ge
    (at_write_all_zero_store caller regs (Vptr b ofs) m, Some view) E0
    (Returnstate (Vint Int.mone) caller final, Some view).
Proof.
  intros Caller Current Synced Store.
  assert (Call : call_cont caller = caller) by (destruct caller; try contradiction; reflexivity).
  set (value := Vint (Int.repr 5)).
  unfold at_write_all_zero_store.
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - apply ProcessSequential.OrdinaryViewStep with (synchronized := m);
      [exact Current | |].
    + eapply ClightLocal.step_assign with (loc := b) (ofs := ofs) (bf := Full) (v2 := value) (v := value).
      * apply eval_Ederef, eval_Etempvar, PTree.gss.
      * constructor.
      * reflexivity.
      * eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
    + exact (shared_snapshot_round_trip _ _ _ Synced).
  - apply ProcessLinuxFile.unchanged_c_steps_view; [|exact Synced].
    eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
    eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
    + replace (Returnstate (Vint Int.mone) caller final) with
        (Returnstate (Vint Int.mone) (call_cont (Kseq zero_tail (WriteAllAdvance.outer_cont caller))) final).
      2: { change (Returnstate (Vint Int.mone) (call_cont caller) final =
             Returnstate (Vint Int.mone) caller final). now rewrite Call. }
      eapply ClightLocal.step_return_1 with (v := Vint Int.mone);
        [eapply eval_Eunop; [constructor | reflexivity] | reflexivity | reflexivity].
    + reflexivity.
Qed.

Theorem linked_write_all_zero_stores_eio_and_fails ge caller regs jm view cell old F :
  is_call_cont caller -> WaitOracle.private_wait_cell (Some view) cell ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (errno_word cell old * F)%logic (m_phi jm) ->
  exists final,
    Smallstep.star ProcessSequential.ordinary_view_step ge
      (at_write_all_zero_store caller regs cell (m_dry jm), Some view) E0
      (Returnstate (Vint Int.mone) caller (m_dry final), Some view) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (errno_word cell (Int.repr 5) * F)%logic (m_phi final).
Proof.
  intros Caller Private Current Owned.
  destruct (Private view eq_refl) as (b & ofs & -> & Apart).
  set (value := Vint (Int.repr 5)).
  destruct (ScalarStore.scalar_store jm tint Mint32 (Vint old) value (Vptr b ofs) F (Vint old) value
    eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I (TraceRecordWrite.scalar_round_trip _ _ eq_refl) Owned)
    as (final & Store & Ghost & Updated).
  cbn [Mem.storev] in Store.
  assert (Synced : import_shared (Some view) (m_dry final) = Some (m_dry final))
    by (eapply ProcessPrivateStore.private_store_keeps_import; eassumption).
  exists final. split; [|exact (conj Synced (conj Ghost Updated))].
  exact (zero_store_path _ _ _ _ _ _ _ _ Caller Current Synced Store).
Qed.

Theorem scheduled_write_all_zero_transfer_fails program w now sleeps out p caller regs jm view table pre rem original e F reply :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let request := at_write_all_writev caller regs fd (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p -> life p = Running request ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev (Transferred O)) reply ->
  exists final,
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running (Returnstate (Vint Int.mone) caller (m_dry final)))) now sleeps) out) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    vectors_frame table pre rem original (errno_cell p) (Int.repr 5) F (m_phi final).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Mapped Current Private Table Bounds Cursor Owned Step.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  destruct (scheduled_write_all_transferred_reply w now sleeps out p caller regs jm view table pre rem original e F O reply
    Found At Mapped Current Table Bounds Cursor Owned Step) as (Reply & _ & _).
  cbn [firstn] in Reply. rewrite app_nil_r in Reply.
  assert (SameFile : output_file pid fd (file_contents out) = out) by (destruct out; reflexivity).
  fold pid fd in Reply. rewrite SameFile in Reply. subst reply.
  set (returned := Returnstate (word64 0) (writev_cont caller regs) (m_dry jm)) in *.
  set (w_ret := update_life w pid p (Running returned)).
  set (p_ret := process (parent_pid p) (errno_cell p) (Running returned)).
  set (middle := at_write_all_zero_store caller regs (errno_cell p) (m_dry jm)).
  pose proof (linked_write_all_zero_reaches_errno_store program w_ret pid p_ret caller regs (m_dry jm) Linked) as Path.
  assert (Ready : import_shared (mapping w_ret) (m_dry jm) = Some (m_dry jm)).
  { change (import_shared (mapping w) (m_dry jm) = Some (m_dry jm)). now rewrite Mapped. }
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path w_ret p_ret (mapping w_ret) eq_refl (PTree.gss _ _ _)
    eq_refl eq_refl Ready) as Prepare.
  assert (Install : ProcessSequential.install_view w_ret pid p_ret (middle, mapping w_ret) = update_life w pid p (Running middle)).
  { unfold ProcessSequential.install_view, w_ret, p_ret, update_life, replace_processes. destruct w. cbn. now rewrite PTree.set2. }
  change (ProcessSequential.scheduled_c_steps (globalenv program) pid w_ret
    (ProcessSequential.install_view w_ret pid p_ret (middle, mapping w_ret))) in Prepare.
  rewrite Install in Prepare.
  pose proof (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid _ _ now sleeps out Linked Idle Prepare) as Start.
  set (keep := (descriptors table pre * (descriptors (cursor table pre) rem * (payloads original * F)))%logic).
  assert (Cell : app_pred (errno_word (errno_cell p) e * keep)%logic (m_phi jm)).
  { eapply use_derives; [|exact Owned]. unfold vectors_frame, keep. cancel. }
  destruct (linked_write_all_zero_stores_eio_and_fails (globalenv program) caller regs jm view (errno_cell p) e keep
    Caller Private Current Cell) as (final & Store & Synced & Ghost & Updated).
  fold middle in Store.
  set (w_middle := update_life w pid p (Running middle)).
  set (p_middle := process (parent_pid p) (errno_cell p) (Running middle)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w_middle p_middle _ _ view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped Store) as Finish.
  unfold w_middle, p_middle, update_life, replace_processes in Finish. cbn in Finish. rewrite PTree.set2 in Finish.
  exists final. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Start | exact Finish].
  - split; [exact Synced |]. split; [exact Ghost |].
    eapply use_derives; [|exact Updated]. unfold vectors_frame, keep. cancel.
Qed.

Theorem scheduled_write_all_interrupted_retries program w now sleeps out p caller regs jm view table pre rem original e F reply :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let pos := cursor table pre in
  let count := Int.repr (Zlength rem) in
  ProgramLink.linked = Some program -> is_call_cont caller ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_write_all_writev caller regs fd pos count (m_dry jm)) ->
  regs ! _fd = Some (Vint fd) -> regs ! _parts = Some pos -> regs ! _count = Some (Vint count) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out) (FileWritev WritevInterrupted) reply ->
  exists final,
    let next_regs := write_all_errno_regs regs (errno_cell p) (Int.repr 4) in
    let next := at_write_all_writev caller next_regs fd pos count (m_dry final) in
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running next)) now sleeps) out) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    vectors_frame table pre rem original (errno_cell p) (Int.repr 4) F (m_phi final).
Proof.
  cbn zeta. intros Linked Caller Idle Found At Fd Parts Count Mapped Current Private Table Bounds Cursor Owned Step.
  set (pid := file_owner out) in *.
  set (next_regs := write_all_errno_regs regs (errno_cell p) (Int.repr 4)) in *.
  destruct (scheduled_write_all_negative_transfer_routes program w now sleeps out p caller regs jm view table pre rem
    original e F WritevInterrupted 4 reply Linked Caller Idle Found At Mapped Current Private Owned eq_refl Step)
    as (final & Route & Synced & Ghost & FinalOwned & _).
  set (test := at_write_all_test caller next_regs (m_dry final)).
  change (ProcessLinuxFile.linux_file_c_steps pid reply
    (file_host (timed_host (update_life w pid p (Running test)) now sleeps) out)) in Route.
  set (w_test := update_life w pid p (Running test)).
  set (p_test := process (parent_pid p) (errno_cell p) (Running test)).
  assert (FdNext : next_regs ! _fd = Some (Vint (file_descriptor out))).
  { unfold next_regs, write_all_errno_regs. do 4 (rewrite PTree.gso by discriminate). exact Fd. }
  assert (PartsNext : next_regs ! _parts = Some (cursor table pre)).
  { unfold next_regs, write_all_errno_regs. do 4 (rewrite PTree.gso by discriminate). exact Parts. }
  assert (CountNext : next_regs ! _count = Some (Vint (Int.repr (Zlength rem)))).
  { unfold next_regs, write_all_errno_regs. do 4 (rewrite PTree.gso by discriminate). exact Count. }
  destruct (scheduled_write_all_loop_requests_writev program w_test now sleeps out p_test caller next_regs final view table pre rem
    original (Int.repr 4) F Linked Idle (PTree.gss _ _ _) eq_refl FdNext PartsNext CountNext Mapped Synced Table Bounds Cursor FinalOwned)
    as (Request & _).
  unfold w_test, p_test, update_life, replace_processes in Request. cbn in Request. rewrite PTree.set2 in Request.
  exists final. cbn zeta. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Route | exact Request].
  - exact (conj Synced (conj Ghost FinalOwned)).
Qed.
