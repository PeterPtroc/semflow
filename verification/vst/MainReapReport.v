From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps.
From SemFlow Require Import MainClight MainWait MainReapSearch MainReapTable MainReapIteration
  MainReapStart MainChildLedger ProcessCore ProcessSequential ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ClightControl ClightLocal ConfigActors MainChildEntry MainForkEntry MainIpcReturn MainMmap
  ProcessLinuxFile ProgramLink ScalarStore TraceClight WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Definition code := MainIpcReturn.linked_run_children.
Local Definition t_actor := Tstruct _Actor noattr.
Local Definition t_config := Tstruct _Config noattr.
Local Definition t_run := Tstruct _Run noattr.
Local Definition t_task := Tstruct _Task noattr.
Local Definition status_sym := MainMmap.main_rename _exit_status.
Local Definition status_fn := ProgramLink.rename_func MainMmap.main_rename f_exit_status.
Local Definition log_fn := ProgramLink.rename_func
  (ProgramLink.renamed_global TraceClight.prog (ProgramLink.ceiling ProgramLink.units) 5) TraceClight.f_trace_event.
Local Definition set_actor := Sset _actor (Ebinop Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _actors (tarray t_actor 32))
  (Etempvar _index tulong) (tptr t_actor)).
Local Definition status_load := Sset _t'20 (Evar _status tint).
Local Definition status_call := Scall (Some _t'7) (Evar status_sym (Tfunction [tint] tint cc_default)) [Etempvar _t'20 tint].
Local Definition save_code := Sset _code (Etempvar _t'7 tint).
Local Definition call_types := [tptr t_run; tint; tptr t_actor; tint; tptr t_task; tint].
Local Definition log_call := Scall (Some _t'8) (Evar _trace_event (Tfunction call_types tint cc_default))
  [Etempvar _run (tptr t_run); Econst_int (Int.repr 5) tint; Etempvar _actor (tptr t_actor);
   Etempvar _pid__1 tint; Ecast (Econst_int Int.zero tint) (tptr tvoid); Etempvar _code tint].
Local Definition log_failed := match after_pid_clear with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ check) _)) => check | _ => Sskip end.
Local Definition after_reap_log := match after_pid_clear with
  | Ssequence _ (Ssequence _ (Ssequence _ tail)) => tail | _ => Sskip end.
Local Lemma clear_tail_code : after_pid_clear = Ssequence set_actor
  (Ssequence (Ssequence (Ssequence status_load status_call) save_code)
    (Ssequence (Ssequence log_call log_failed) after_reap_log)).
Proof. reflexivity. Qed.

Local Definition decoded_temps te cfg i raw why := PTree.set _code (Vint (report_code why))
  (PTree.set _t'7 (Vint (report_code why)) (PTree.set _t'20 (Vint raw)
    (PTree.set _actor (Vptr cfg (Ptrofs.repr (40 + 20 * i))) te))).
Definition at_reap_trace k ve te m run cfg i child raw why :=
  Callstate (Internal log_fn)
    [Vptr run Ptrofs.zero; Vint (Int.repr 5); Vptr cfg (Ptrofs.repr (40 + 20 * i));
     pid_result child; nullval; Vint (report_code why)]
    (Kcall (Some _t'8) code ve (decoded_temps te cfg i raw why)
      (Kseq log_failed (Kseq after_reap_log k))) m.

Local Lemma linked_reap_symbols :
  match ProgramLink.linked with Some program => exists status_block log_block,
    Genv.find_symbol (globalenv program) status_sym = Some status_block /\
    Genv.find_funct_ptr (globalenv program) status_block = Some (Internal status_fn) /\
    Genv.find_symbol (globalenv program) _trace_event = Some log_block /\
    Genv.find_funct_ptr (globalenv program) log_block = Some (Internal log_fn)
  | None => False end.
Proof. vm_compute. do 2 eexists. repeat split; reflexivity. Qed.

Local Definition actor_layout ge :=
  match PTree.get _Config (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _actors (co_members co) = OK (40, Full) /\ @Ctypes.sizeof ge t_actor = 20
  | None => False end.
Local Lemma linked_actor_layout :
  match ProgramLink.linked with Some program => actor_layout (globalenv program) | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Ltac control next := ClightControl.next_guarded next.
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip_seq := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac temp_lookup := apply eval_Etempvar; cbn [set_opttemp];
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); try assumption; try reflexivity.
Local Ltac int_expr := first [temp_lookup | apply eval_Econst_int |
  eapply eval_Ebinop; [int_expr | int_expr | reflexivity] |
  eapply eval_Eunop; [int_expr | reflexivity] |
  eapply eval_Ecast; [int_expr | reflexivity]].

Local Lemma eval_actor_pointer ge ve te m cfg i :
  actor_layout ge -> 0 <= i < 32 -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _index = Some (MainForkEntry.counter i) ->
  @Clight.eval_expr ge ve te m (match set_actor with Sset _ ptr => ptr | _ => Econst_int Int.zero tint end)
    (Vptr cfg (Ptrofs.repr (40 + 20 * i))).
Proof.
  intros Layout Range Config Index. unfold actor_layout in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Found; [|contradiction].
  destruct Layout as (Member & Size).
  cbn [set_actor]. eapply eval_Ebinop with (v1 := Vptr cfg (Ptrofs.repr 40)) (v2 := MainForkEntry.counter i).
  - eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr 40) (bf := Full).
    + change (Ptrofs.repr 40) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 40)).
      eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 40) (co := co);
        [|reflexivity | exact Found | exact Member].
      eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Ederef. temp_lookup.
      * apply deref_loc_copy. reflexivity.
    + apply deref_loc_reference. reflexivity.
  - temp_lookup.
  - change (Some (Vptr cfg (Ptrofs.add (Ptrofs.repr 40)
       (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge t_actor)) (Ptrofs.of_int64 (Int64.repr i))))) =
       Some (Vptr cfg (Ptrofs.repr (40 + 20 * i)))).
    unfold Ptrofs.of_int64. rewrite Size, Int64.unsigned_repr by rep_lia.
    now rewrite ptrofs_mul_repr, ptrofs_add_repr.
Qed.

(* The Clight bridge uses the same bit-level decoding lemma as body_exit_status. *)
Local Lemma linked_exit_status_returns ge k P why : valid_termination why -> is_call_cont k ->
  ClightControl.guarded_path ge P (Callstate (Internal status_fn) [Vint (wait_word why)] k)
    (Returnstate (Vint (report_code why)) k).
Proof.
  intros Valid Caller.
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  rewrite <- (linux_status_decodes why Valid).
  set (raw := wait_word why).
  set (te := PTree.set _status (Vint raw) (create_undef_temps (fn_temps status_fn))).
  control ltac:(match goal with m : mem |- _ => apply ClightLocal.step_internal_function with (le := te) (e := empty_env) (m1 := m) end;
    apply function_entry2_intro;
      [apply list_norepet_nil
      | apply list_norepet_cons; [exact (fun F => F) | apply list_norepet_nil]
      | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
      | apply alloc_variables_nil | reflexivity]).
  seq. unfold linux_status_code.
  set (sig := Int.and raw (Int.repr 127)).
  control ltac:(apply ClightLocal.step_ifthenelse with (b := Int.eq sig Int.zero) (v1 := Val.of_bool (Int.eq sig Int.zero));
    [eapply eval_Ebinop with (v1 := Vint sig) (v2 := Vint Int.zero); [unfold sig, te; int_expr | int_expr | reflexivity]
    | destruct (Int.eq sig Int.zero); reflexivity]).
  destruct (Int.eq sig Int.zero).
  - control ltac:(apply ClightLocal.step_set with (v := Vint (Int.shr (Int.and raw (Int.repr 65280)) (Int.repr 8)));
      unfold te; int_expr).
    skip_seq. control ltac:(match goal with m : mem |- _ => apply ClightLocal.step_return_1 with
      (v := Vint (Int.shr (Int.and raw (Int.repr 65280)) (Int.repr 8))) (m' := m) end;
      [temp_lookup | reflexivity | reflexivity]).
    rewrite Call. apply Relation_Operators.rt1n_refl.
  - control ltac:(apply ClightLocal.step_set with (v := Vint (Int.neg sig)); unfold sig, te; int_expr).
    skip_seq. control ltac:(match goal with m : mem |- _ => apply ClightLocal.step_return_1 with (v := Vint (Int.neg sig)) (m' := m) end;
      [temp_lookup | reflexivity | reflexivity]).
    rewrite Call. apply Relation_Operators.rt1n_refl.
Qed.

Local Definition actor_temps te cfg i := PTree.set _actor (Vptr cfg (Ptrofs.repr (40 + 20 * i))) te.
Local Definition before_decode te cfg i raw := PTree.set _t'20 (Vint raw) (actor_temps te cfg i).
Local Definition report_cont k := Kseq (Ssequence (Ssequence log_call log_failed) after_reap_log) k.
Local Definition decoder_cont k ve te := Kcall (Some _t'7) code ve te (Kseq save_code (report_cont k)).

Definition status_loaded status raw m := Mem.load Mint32 m status 0 = Some (Vint raw).

Local Lemma cleared_pid_calls_decoder program k children producers status te cfg i why :
  let ve := MainChildEntry.child_env children producers status in
  let raw := wait_word why in
  ProgramLink.linked = Some program -> 0 <= i < 32 -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _index = Some (MainForkEntry.counter i) ->
  ClightControl.guarded_path (globalenv program) (status_loaded status raw)
    (cleared_entry k ve te)
    (Callstate (Internal status_fn) [Vint raw] (decoder_cont k ve (before_decode te cfg i raw))).
Proof.
  cbn zeta. intros Linked Range Config Index.
  pose proof linked_reap_symbols as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & log & Address & Function & _).
  pose proof linked_actor_layout as Layout. rewrite Linked in Layout.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (raw := wait_word why) in *.
  pose proof (fun m => eval_actor_pointer _ ve te m cfg i Layout Range Config Index) as Actor.
  assert (LocalStatus : ve ! _status = Some (status, tint)) by apply PTree.gss.
  assert (NoShadow : ve ! status_sym = None) by (unfold ve, MainChildEntry.child_env; vm_compute; reflexivity).
  unfold cleared_entry. skip_seq. rewrite clear_tail_code. seq.
  unfold set_actor. control ltac:(eapply ClightLocal.step_set; apply Actor). skip_seq.
  do 3 seq. unfold status_load. control ltac:(eapply ClightLocal.step_set with (v := Vint raw);
    eapply eval_Elvalue with (loc := status) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_local | apply deref_loc_value with (chunk := Mint32); [reflexivity | match goal with H : status_loaded _ _ _ |- _ => exact H end]]).
  skip_seq. unfold status_call.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | econstructor; [temp_lookup | reflexivity | constructor] | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition reap_trace_control k ve te run cfg i child raw why :=
  fun m => at_reap_trace k ve te m run cfg i child raw why.

Local Lemma report_decoded_pid program k children producers status te P run cfg i child raw why :
  let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  te ! _pid__1 = Some (pid_result child) ->
  ClightControl.guarded_path (globalenv program) P
    (Returnstate (Vint (report_code why)) (decoder_cont k ve (before_decode te cfg i raw)))
    (reap_trace_control k ve te run cfg i child raw why).
Proof.
  cbn zeta. intros Linked Run Pid.
  pose proof linked_reap_symbols as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (status_block & fn & _ & _ & Address & Function).
  set (ve := MainChildEntry.child_env children producers status) in *.
  assert (NoShadow : ve ! _trace_event = None) by (unfold ve, MainChildEntry.child_env; vm_compute; reflexivity).
  unfold decoder_cont. control ltac:(apply ClightLocal.step_returnstate). skip_seq.
  unfold save_code. control ltac:(eapply ClightLocal.step_set; temp_lookup).
  unfold report_cont. skip_seq. do 2 seq. unfold log_call.
  fold (decoded_temps te cfg i raw why). unfold before_decode, actor_temps.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := call_types) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | | exact Function | reflexivity]).
  - unfold call_types.
    eapply eval_Econs with (v1 := Vptr run Ptrofs.zero); [temp_lookup | reflexivity |].
    eapply eval_Econs with (v1 := Vint (Int.repr 5)); [apply eval_Econst_int | reflexivity |].
    eapply eval_Econs with (v1 := Vptr cfg (Ptrofs.repr (40 + 20 * i))); [temp_lookup | reflexivity |].
    eapply eval_Econs with (v1 := pid_result child); [temp_lookup | reflexivity |].
    eapply eval_Econs with (v1 := nullval).
    + eapply eval_Ecast; [apply eval_Econst_int | reflexivity].
    + reflexivity.
    + eapply eval_Econs with (v1 := Vint (report_code why)); [temp_lookup | reflexivity | constructor].
  - apply Relation_Operators.rt1n_refl.
Qed.

Theorem reap_trace_path program k children producers status te run cfg i child why :
  let ve := MainChildEntry.child_env children producers status in
  let raw := wait_word why in
  ProgramLink.linked = Some program -> 0 <= i < 32 -> valid_termination why ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _index = Some (MainForkEntry.counter i) -> te ! _pid__1 = Some (pid_result child) ->
  ClightControl.guarded_path (globalenv program) (status_loaded status raw) (cleared_entry k ve te)
    (reap_trace_control k ve te run cfg i child raw why).
Proof.
  intros ve raw Linked Range Valid Run Config Index Pid.
  pose proof (cleared_pid_calls_decoder program k children producers status te cfg i why Linked Range Config Index) as Read.
  pose proof (linked_exit_status_returns (globalenv program) (decoder_cont k ve (before_decode te cfg i raw))
    (status_loaded status raw) why Valid I) as Decode.
  pose proof (report_decoded_pid program k children producers status te (status_loaded status raw) run cfg i child raw why
    Linked Run Pid) as Report.
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; [exact (clos_rt1n_rt _ _ _ _ Read) |].
  eapply Relation_Operators.rt_trans; [exact (clos_rt1n_rt _ _ _ _ Decode) | exact (clos_rt1n_rt _ _ _ _ Report)].
Qed.

(* The real trace_event call receives the selected actor, PID and decoded exit
   status. No user-visible bytes have been emitted at this call boundary. *)
Theorem run_children_reaches_reap_trace program w pid p k children producers status te jm run cfg i child why
    now sleeps out F :
  let ve := MainChildEntry.child_env children producers status in
  let raw := wait_word why in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p -> life p = Running (cleared_entry k ve te (m_dry jm)) ->
  import_shared (mapping w) (m_dry jm) = Some (m_dry jm) -> 0 <= i < 32 -> valid_termination why ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _index = Some (MainForkEntry.counter i) -> te ! _pid__1 = Some (pid_result child) ->
  app_pred (data_at Tsh tint (Vint raw) (Vptr status Ptrofs.zero) * F) (m_phi jm) ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running (at_reap_trace k ve te (m_dry jm) run cfg i child raw why))) now sleeps) out).
Proof.
  cbn zeta. intros Linked Idle Present At Synced Range Valid Run Config Index Pid Owned.
  set (ve := MainChildEntry.child_env children producers status) in *.
  pose proof (reap_trace_path program k children producers status te run cfg i child why Linked Range Valid Run Config Index Pid) as Guarded.
  pose proof (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr status Ptrofs.zero)
    (Vint (wait_word why)) F (Vint (wait_word why)) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned) as Word.
  pose proof (ClightControl.guarded_path_at _ _ _ _ (m_dry jm) Guarded Word) as Path.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Path Synced) as ViewPath.
  pose proof (ordinary_view_path_schedules _ pid _ _ ViewPath w p Present At eq_refl) as Scheduled.
  apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
  destruct w. exact Scheduled.
Qed.

(* The same successful wait reply determines both the cleared slot and the
   PID and status operands of the linked REAP call. *)
Theorem parent_reaps_and_calls_trace program w pid p k children producers status cfg run te remaining slots
    archived jm view now sleeps out old err h F child raw after :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  let dst := Vptr status Ptrofs.zero in
  let table := MainChildEntry.pid_table children (pid_cells slots) in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_first_waitpid k ve te remaining status archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  normal_zombies w -> registered_children w pid (outstanding slots) ->
  count <= 32 -> NoDup (outstanding slots) ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  children <> shared_block view ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> app_pred (wait_resources dst old (errno_cell p) err h (table * (actors * F))) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid (Reaped child raw))) after ->
  exists code i final temps,
    let next := at_reap_trace (MainReapSearch.after_wait_cont k) ve temps (m_dry final) run cfg i child raw (ExitedWith code) in
    let latest := update_life (after_reap w child) pid p (Running next) in
    let pending := upd_Znth i slots None in
    let hist := wait_attempt Int.mone (Some (child, ExitedWith code)) err :: h in
    raw = wait_word (ExitedWith code) /\ 0 <= i < count /\ Znth i slots = Some child /\
    ProcessLinuxFile.linux_file_c_steps pid after (file_host (timed_host latest now sleeps) out) /\
    registered_children latest pid (outstanding pending) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    wait_oracle_at final hist /\
    app_pred (MainChildEntry.pid_table children (pid_cells pending) *
      (actors * wait_resources dst (Vint raw) (errno_cell p) err hist F)) (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Present At Map Import Normal Registry Count Unique Bounds Config Run Private
    StatusPrivate ErrnoPrivate Oracle Own Step.
  destruct (parent_reaps_and_clears_pid program w pid p k children producers status cfg te remaining slots
    archived jm view now sleeps out old err h F child raw after Linked Idle Present At Map Import Normal Registry
    Count Unique Bounds Config Private StatusPrivate ErrnoPrivate Oracle Own Step)
    as (code & i & final & temps & Raw & Range & Entry & Cleared & Pending & Index & Pid & _ & Kept & Synced & History & Resource).
  subst raw. set (raw := wait_word (ExitedWith code)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (cont := MainReapSearch.after_wait_cont k) in *.
  set (cleared := cleared_entry cont ve temps (m_dry final)) in *.
  set (base := after_reap w child) in *.
  set (parent := process (parent_pid p) (errno_cell p) (Running cleared)).
  set (middle := update_life base pid p (Running cleared)) in *.
  assert (Loaded : app_pred (data_at Tsh tint (Vint raw) (Vptr status Ptrofs.zero) * VST.msl.seplog.TT) (m_phi final)).
  { eapply WritevMemory.use_derives; [|exact Resource]. unfold wait_resources, wait_cells. cancel. }
  assert (Config' : temps ! _config = Some (Vptr cfg Ptrofs.zero)).
  { rewrite Kept by (unfold reap_lookup_changes; cbn; intuition discriminate). exact Config. }
  assert (Run' : temps ! _run = Some (Vptr run Ptrofs.zero)).
  { rewrite Kept by (unfold reap_lookup_changes; cbn; intuition discriminate). exact Run. }
  assert (Imported : import_shared (mapping middle) (m_dry final) = Some (m_dry final)).
  { change (import_shared (mapping w) (m_dry final) = Some (m_dry final)). now rewrite Map. }
  assert (IndexRange : 0 <= i < 32) by lia.
  pose proof (run_children_reaches_reap_trace program middle pid parent cont children producers status temps final
    run cfg i child (ExitedWith code) now sleeps out VST.msl.seplog.TT Linked Idle (PTree.gss _ _ _) eq_refl Imported IndexRange
    I Run' Config' Index Pid Loaded) as Report.
  set (next := at_reap_trace cont ve temps (m_dry final) run cfg i child raw (ExitedWith code)) in *.
  assert (Latest : update_life middle pid parent (Running next) = update_life base pid p (Running next)).
  { unfold middle, parent, update_life, replace_processes. cbn. now rewrite PTree.set2. }
  change (ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host middle now sleeps) out)
    (file_host (timed_host (update_life middle pid parent (Running next)) now sleeps) out)) in Report.
  rewrite Latest in Report.
  exists code, i, final, temps. cbn zeta. split; [reflexivity |]. split; [exact Range |]. split; [exact Entry |].
  split.
  - apply clos_rt_rt1n. eapply Relation_Operators.rt_trans;
      [exact (clos_rt1n_rt _ _ _ _ Cleared) | exact (clos_rt1n_rt _ _ _ _ Report)].
  - split; [|exact (conj Synced (conj History Resource))].
    intro query. rewrite <- (Pending query). unfold owned_child, middle, update_life, replace_processes.
    cbn [processes]. destruct (Pos.eq_dec query pid) as [-> | Other].
    + rewrite !PTree.gss. split; intros (q & [= <-] & Parent); eexists; now split.
    + now rewrite !PTree.gso.
Qed.
