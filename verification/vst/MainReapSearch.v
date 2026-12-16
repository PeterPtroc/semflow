From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait MainReapStart MainReapTable ProcessCore ProcessSequential
  ProcessSleep ProcessWritev.
From SemFlow Require ClightControl ClightLocal ClightPrivateArray ConfigActors MainChildEntry MainForkEntry MainIpcReturn
  ProcessLinuxFile ProgramLink ScalarArray WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Definition code := MainIpcReturn.linked_run_children.
Local Definition counter := MainForkEntry.counter.
Local Definition count_expr := MainForkEntry.actor_count_expr.
Local Definition index_expr := Etempvar _index tulong.
Local Definition pid_expr := Etempvar _pid__1 tint.
Local Definition entry_expr := ClightPrivateArray.indexed_element tint 32 _children index_expr.
Local Definition pid_zero := Econst_int Int.zero tint.
Local Definition clear_entry := Sassign entry_expr pid_zero.
Local Definition checked_id := Etempvar _t'6 tint.
Local Definition scan_match := Sset _t'6 (Ecast (Ebinop Cop.One (Etempvar _t'24 tint) pid_expr tint) tbool).
Local Definition scan_read := Sset _t'24 entry_expr.
Local Definition scan_compare := Sifthenelse (Ebinop Olt index_expr (Etempvar _t'23 tulong) tint)
    (Ssequence scan_read scan_match) (Sset _t'6 pid_zero).
Local Definition scan_test := Sifthenelse checked_id Sskip Sbreak.
Local Definition scan_body := Ssequence (Ssequence (Sset _t'23 count_expr) scan_compare) scan_test.
Local Definition scan_bump := Sset _index (Ebinop Oadd index_expr (Econst_int Int.one tint) tulong).
Local Definition scan := Sloop (Ssequence scan_body scan_bump) Sskip.
Local Definition scan_init := Sset _index (Ecast pid_zero tulong).
Local Definition missing_test := Ebinop Oeq index_expr (Etempvar _t'21 tulong) tint.
Local Definition wait_failed := Ebinop Oeq pid_expr (Eunop Oneg (Econst_int Int.one tint) tint) tint.

(* Extract the three unrelated branches/continuations from the linked body.
   The equation checks the surrounding lookup and assignment against Clight. *)
Local Definition reply_parts :=
  match MainReapStart.handle_reply with
  | Ssequence (Sifthenelse _ wait_error _) (Ssequence _ (Ssequence _
      (Ssequence (Ssequence _ (Sifthenelse _ not_found _)) (Ssequence _ tail)))) =>
    (wait_error, not_found, tail)
  | _ => (Sskip, Sskip, Sskip)
  end.
Local Definition wait_error := fst (fst reply_parts).
Local Definition missing_error := snd (fst reply_parts).
Definition after_pid_clear := snd reply_parts.
Local Definition check_found := Ssequence (Sset _t'21 count_expr) (Sifthenelse missing_test missing_error Sskip).
Local Definition check_then_clear := Ssequence check_found (Ssequence clear_entry after_pid_clear).
Local Lemma reply_code : MainReapStart.handle_reply = Ssequence (Sifthenelse wait_failed wait_error Sskip)
  (Ssequence scan_init (Ssequence scan check_then_clear)).
Proof. reflexivity. Qed.

Local Definition at_clear k ve te m := State code clear_entry (Kseq after_pid_clear k) ve te m.
Definition cleared_entry k ve te m := State code Sskip (Kseq after_pid_clear k) ve te m.
Local Definition scan_temps te count v continue := PTree.set _t'6 (Val.of_bool continue)
  (PTree.set _t'24 (Vint v) (PTree.set _t'23 (counter count) te)).
Local Definition bump_temps te i := PTree.set _index (counter (i + 1)) te.

Local Ltac control next := ClightControl.next_guarded next.
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip_seq := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac temp_lookup := apply eval_Etempvar; cbn [set_opttemp];
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); try assumption; try reflexivity.
Local Ltac cmp_if x y vx vy :=
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool x) (b := x);
    [eapply eval_Ebinop with (v1 := vx) (v2 := vy); [temp_lookup | temp_lookup |]
    | y].

Local Lemma index_lt ge m i count : 0 <= i < count -> count <= 32 ->
  Cop.sem_binary_operation ge Olt (counter i) tulong (counter count) tulong m = Some Vtrue.
Proof.
  intros Range Bound.
  change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr count))) = Some Vtrue).
  unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zlt i count); [reflexivity | lia].
Qed.

Local Lemma eval_pid_entry program jm ve te children view count i slots v F :
  0 <= i < count -> count <= 32 -> Zlength slots = count ->
  ve ! _children = Some (children, MainChildEntry.children_type) -> children <> shared_block view ->
  te ! _index = Some (counter i) ->
  Znth i (pid_cells slots) = Vint v ->
  app_pred (MainChildEntry.pid_table children (pid_cells slots) * F) (m_phi jm) ->
  @Clight.eval_expr (globalenv program) ve te (m_dry jm) entry_expr (Vint v).
Proof.
  intros Range Bound Count Binding Private Index Entry Own.
  eapply eval_Elvalue with (loc := children) (ofs := Ptrofs.repr (4 * i)) (bf := Full).
  - exact (@ClightPrivateArray.eval_long_index MainWait.CompSpecs I32 Signed 32 _children children view
      (globalenv program) ve te ltac:(vm_compute; congruence) Binding Private (m_dry jm) i _index ltac:(lia) Index).
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
    change (Mem.load Mint32 (m_dry jm) children (Ptrofs.unsigned (Ptrofs.repr (4 * i))) = Some (Vint v)).
    rewrite Ptrofs.unsigned_repr by rep_lia.
    eapply (ScalarArray.load_owned_array_cell jm tint Mint32 32 (pid_cells slots) children Ptrofs.zero i (Vint v) F);
      try reflexivity; try discriminate; try eassumption; try lia.
    + split; [reflexivity | exact I].
    + apply pid_cells_extent. lia.
    + change (JMeq (Vint v) (Znth i (pid_cells slots))). rewrite Entry. apply JMeq_refl.
Qed.

Local Lemma scan_once program k ve te (P : mem -> Prop) cfg count i v wanted :
  ProgramLink.linked = Some program -> 0 <= i < count -> count <= 32 ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _index = Some (counter i) ->
  te ! _pid__1 = Some (Vint wanted) ->
  (forall m, P m -> Mem.load Mint64 m cfg 24 = Some (counter count)) ->
  (forall m, P m -> @Clight.eval_expr (globalenv program) ve (PTree.set _t'23 (counter count) te) m entry_expr (Vint v)) ->
  let done := Int.eq v wanted in
  let now := scan_temps te count v (negb done) in
  ClightControl.guarded_path (globalenv program) P
    (State code scan k ve te)
    (if done then State code Sskip k ve now else State code scan k ve (bump_temps now i)).
Proof.
  intros Linked Range Bound Config Index Pid Owned Entry. cbn zeta.
  pose proof MainForkEntry.linked_actor_count_layout as Layout. rewrite Linked in Layout.
  pose proof (fun m (H : P m) => MainForkEntry.eval_actor_count _ ve te _ cfg count Layout Config (Owned m H)) as Loaded.
  unfold scan at 1, scan_body at 1. control ltac:(apply ClightLocal.step_loop).
  do 3 seq. control ltac:(eapply ClightLocal.step_set; apply Loaded; assumption). skip_seq.
  unfold scan_compare. control ltac:(cmp_if true ltac:(reflexivity) (counter i) (counter count);
    now apply index_lt).
  seq. unfold scan_read. control ltac:(eapply ClightLocal.step_set; apply Entry; assumption). skip_seq.
  unfold scan_match. control ltac:(eapply ClightLocal.step_set with (v := Val.of_bool (negb (Int.eq v wanted)));
    eapply eval_Ecast with (v1 := Val.of_bool (negb (Int.eq v wanted)));
    [eapply eval_Ebinop with (v1 := Vint v) (v2 := Vint wanted);
      [temp_lookup | temp_lookup | reflexivity] | destruct (Int.eq v wanted); reflexivity]).
  skip_seq. unfold scan_test. control ltac:(eapply ClightLocal.step_ifthenelse with
    (b := negb (Int.eq v wanted)) (v1 := Val.of_bool (negb (Int.eq v wanted)));
    [temp_lookup | destruct (Int.eq v wanted); reflexivity]).
  destruct (Int.eq v wanted).
  - control ltac:(apply ClightLocal.step_break_seq).
    control ltac:(apply ClightLocal.step_break_loop1). apply Relation_Operators.rt1n_refl.
  - skip_seq.
    unfold scan_bump at 1. control ltac:(eapply ClightLocal.step_set with (v := counter (i + 1));
      eapply eval_Ebinop with (v1 := counter i) (v2 := Vint Int.one);
      [temp_lookup | constructor |]).
    + change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (counter (i + 1))).
      unfold counter, MainForkEntry.counter, Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity.
    + control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
      control ltac:(apply ClightLocal.step_skip_loop2). apply Relation_Operators.rt1n_refl.
Qed.

Local Definition search_changes := [_index; _t'6; _t'23; _t'24].
Definition preserved_temps changed (from to : temp_env) :=
  forall id, ~ In id changed -> to ! id = from ! id.

Local Ltac untouched Away :=
  repeat (rewrite PTree.gso by (intro Same; subst; apply Away; cbn; intuition)); reflexivity.

Definition lookup_memory children cfg count slots F m := exists jm, m = m_dry jm /\
  app_pred (MainChildEntry.pid_table children (pid_cells slots) *
    (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)) (m_phi jm).

Local Lemma lookup_count children cfg count slots F m : lookup_memory children cfg count slots F m ->
  Mem.load Mint64 m cfg 24 = Some (counter count).
Proof.
  intros (jm & -> & Own). apply (MainForkEntry.load_actor_count jm cfg count
    (MainChildEntry.pid_table children (pid_cells slots) * F)).
  eapply WritevMemory.use_derives; [|exact Own]. cancel.
Qed.

Local Lemma scan_until program k ve cfg children view count slots found wanted F :
  ProgramLink.linked = Some program -> count <= 32 -> Zlength slots = count ->
  0 <= found < count -> Znth found (pid_cells slots) = Vint wanted ->
  (forall j, 0 <= j < found -> Znth j (pid_cells slots) <> Vint wanted) ->
  ve ! _children = Some (children, MainChildEntry.children_type) -> children <> shared_block view ->
  forall (distance : nat) i te, 0 <= i -> found = i + Z.of_nat distance ->
    te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _index = Some (counter i) ->
    te ! _pid__1 = Some (Vint wanted) ->
    exists final,
      ClightControl.guarded_path (globalenv program) (lookup_memory children cfg count slots F)
        (State code scan k ve te) (State code Sskip k ve final) /\
      final ! _index = Some (counter found) /\ preserved_temps search_changes te final.
Proof.
  intros Linked Bound Count Found Match Earlier Binding Private.
  set (P := lookup_memory children cfg count slots F).
  assert (Read : forall te i v, 0 <= i < count -> te ! _index = Some (counter i) ->
    Znth i (pid_cells slots) = Vint v -> forall m, P m ->
    @Clight.eval_expr (globalenv program) ve (PTree.set _t'23 (counter count) te) m entry_expr (Vint v)).
  { intros te i v Range Index Value m (jm & -> & Own).
    exact (eval_pid_entry program jm ve (PTree.set _t'23 (counter count) te) children view count i slots v _
      Range Bound Count Binding Private ltac:(now rewrite PTree.gso by discriminate) Value Own). }
  induction distance as [|distance IH]; intros i te Lower Left Config Index Pid;
    assert (Range : 0 <= i < count) by lia.
  - replace i with found in * by lia.
    pose proof (scan_once program k ve te P cfg count found wanted wanted
      Linked Range Bound Config Index Pid (lookup_count children cfg count slots F) (Read _ _ _ Range Index Match)) as Path.
    cbn zeta in Path. rewrite Int.eq_true in Path. eexists. split; [exact Path |]. split.
    + unfold scan_temps. now rewrite !PTree.gso by discriminate.
    + intros id Away. unfold scan_temps. untouched Away.
  - assert (Scalar : exists v, Znth i (pid_cells slots) = Vint v).
    { rewrite pid_cell_at by lia. destruct (Znth i slots); eexists; reflexivity. }
    destruct Scalar as (v & Value).
    pose proof (Earlier i ltac:(lia)) as Different. rewrite Value in Different.
    assert (Miss : Int.eq v wanted = false) by (apply Int.eq_false; congruence).
    pose proof (scan_once program k ve te P cfg count i v wanted
      Linked Range Bound Config Index Pid (lookup_count children cfg count slots F) (Read _ _ _ Range Index Value)) as Path.
    cbn zeta in Path. rewrite Miss in Path.
    set (next := bump_temps (scan_temps te count v true) i) in *.
    assert (Other : preserved_temps search_changes te next).
    { intros id Away. unfold next, bump_temps, scan_temps. untouched Away. }
    destruct (IH (i + 1) next ltac:(lia) ltac:(lia) ltac:(rewrite Other; [exact Config | cbn; intuition discriminate])
      (PTree.gss _ _ _) ltac:(rewrite Other; [exact Pid | cbn; intuition discriminate])) as (final & Rest & At & Kept).
    exists final. split; [|split; [exact At | intros id Away; now rewrite Kept, Other by exact Away]].
    apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Local Definition save_waited te count wanted := PTree.set _pid__1 (Vint wanted)
  (PTree.set _t'5 (Vint wanted) (MainReapStart.collect_temps te count)).
Local Definition start_scan te count wanted := PTree.set _index (counter 0) (save_waited te count wanted).
Local Definition after_wait_cont k :=
  Kloop1 MainReapStart.collect_body MainReapStart.collect_next (Kseq MainReapStart.collect_finish k).
Local Definition scan_cont k := Kseq check_then_clear (after_wait_cont k).

Local Lemma enter_search ge k ve te count wanted P : wanted <> Int.mone ->
  ClightControl.guarded_path ge P
    (Returnstate (Vint wanted) (MainReapStart.reap_caller_cont k ve te count))
    (State code scan (scan_cont k) ve (start_scan te count wanted)).
Proof.
  intro Success. unfold MainReapStart.reap_caller_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip_seq.
  unfold MainReapStart.save_pid. control ltac:(eapply ClightLocal.step_set; temp_lookup).
  skip_seq. rewrite reply_code. seq. unfold wait_failed.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := Vint wanted) (v2 := Vint Int.mone);
       [temp_lookup | eapply eval_Eunop; [constructor | reflexivity] |]
    | reflexivity]).
  - change (Some (Val.of_bool (Int.eq wanted Int.mone)) = Some Vfalse). now rewrite Int.eq_false.
  - skip_seq. seq. unfold scan_init.
    control ltac:(eapply ClightLocal.step_set with (v := counter 0);
      eapply eval_Ecast; [constructor | reflexivity]).
    skip_seq. seq. unfold scan_cont, start_scan, save_waited, after_wait_cont. apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma leave_search program k ve te (P : mem -> Prop) cfg count i :
  ProgramLink.linked = Some program -> 0 <= i < count -> count <= 32 ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _index = Some (counter i) ->
  (forall m, P m -> Mem.load Mint64 m cfg 24 = Some (counter count)) ->
  ClightControl.guarded_path (globalenv program) P
    (State code Sskip (scan_cont k) ve te)
    (at_clear (after_wait_cont k) ve (PTree.set _t'21 (counter count) te)).
Proof.
  intros Linked Range Bound Config Index Own.
  pose proof MainForkEntry.linked_actor_count_layout as Layout. rewrite Linked in Layout.
  pose proof (fun m (H : P m) => MainForkEntry.eval_actor_count _ ve te _ cfg count Layout Config (Own m H)) as Loaded.
  assert (Different : Int64.repr i <> Int64.repr count).
  { intro Equal. apply (f_equal Int64.unsigned) in Equal.
    rewrite !Int64.unsigned_repr in Equal by rep_lia. lia. }
  unfold scan_cont. skip_seq. unfold check_then_clear, check_found. do 2 seq.
  control ltac:(eapply ClightLocal.step_set; apply Loaded; assumption). skip_seq.
  unfold missing_test. control ltac:(cmp_if false ltac:(reflexivity) (counter i) (counter count)).
  - change (Some (Val.of_bool (Int64.eq (Int64.repr i) (Int64.repr count))) = Some Vfalse).
    now rewrite Int64.eq_false.
  - skip_seq. seq. apply Relation_Operators.rt1n_refl.
Qed.

Definition reap_lookup_changes := [_t'5; _pid__1; _remaining; _t'21] ++ search_changes.

(* Each test can read a different synchronized memory. Only the private
   table and actor count are needed across scheduling gaps. *)
Theorem reaped_pid_search program k children producers status cfg te remaining slots view child F :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> Int.repr (Z.pos child) <> Int.mone ->
  count <= 32 -> NoDup (outstanding slots) ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  In child (outstanding slots) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  children <> shared_block view ->
  exists i temps, 0 <= i < count /\ Znth i slots = Some child /\
    ClightControl.guarded_path (globalenv program) (lookup_memory children cfg count slots F)
      (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining))
      (at_clear (after_wait_cont k) ve temps) /\
    temps ! _index = Some (counter i) /\ temps ! _pid__1 = Some (pid_result child) /\
    temps ! _remaining = Some (counter remaining) /\ preserved_temps reap_lookup_changes te temps /\
    outstanding (upd_Znth i slots None) = remove Pos.eq_dec child (outstanding slots).
Proof.
  intros count ve Linked NoErr Count Unique Bounds Member Cfg Private.
  set (wanted := Int.repr (Z.pos child)) in *.
  destruct (outstanding_pid_lookup slots child Unique Bounds Member) as (i & Range & Entry & Encoded & UniqueIndex).
  assert (Binding : ve ! _children = Some (children, MainChildEntry.children_type)).
  { unfold ve, MainChildEntry.child_env. vm_compute. reflexivity. }
  set (start := start_scan te remaining wanted).
  assert (Config : start ! _config = Some (Vptr cfg Ptrofs.zero)) by
    (unfold start, start_scan, save_waited, MainReapStart.collect_temps; now rewrite !PTree.gso by discriminate).
  assert (Pid : start ! _pid__1 = Some (Vint wanted)) by (unfold start, start_scan, save_waited; now rewrite PTree.gso, PTree.gss by discriminate).
  destruct (scan_until program (scan_cont k) ve cfg children view count slots i wanted F
    Linked Count eq_refl Range Encoded (fun j J => UniqueIndex j ltac:(lia) ltac:(lia)) Binding Private
    (Z.to_nat i) 0 start ltac:(lia) ltac:(lia) Config (PTree.gss _ _ _) Pid) as (found & Scan & Index & Kept).
  pose proof (enter_search (globalenv program) k ve te remaining wanted (lookup_memory children cfg count slots F) NoErr) as Enter.
  pose proof (leave_search program k ve found (lookup_memory children cfg count slots F) cfg count i Linked Range Count
    ltac:(rewrite Kept; [exact Config | cbn; intuition discriminate]) Index (lookup_count children cfg count slots F)) as Leave.
  set (temps := PTree.set _t'21 (counter count) found) in *.
  assert (Index' : temps ! _index = Some (counter i)) by (unfold temps; now rewrite PTree.gso by discriminate).
  destruct (clear_pid_cell slots i child Range Entry Unique) as (_ & Outstanding).
  exists i, temps. split; [exact Range|]. split; [exact Entry|]. split.
  { apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; [exact (clos_rt1n_rt _ _ _ _ Enter) |].
    eapply Relation_Operators.rt_trans; [exact (clos_rt1n_rt _ _ _ _ Scan) | exact (clos_rt1n_rt _ _ _ _ Leave)]. }
  - split; [exact Index' |]. split.
    + unfold temps. rewrite PTree.gso by discriminate. rewrite Kept; [exact Pid | cbn; intuition discriminate].
    + split.
      * unfold temps. rewrite PTree.gso by discriminate. rewrite Kept by (cbn; intuition discriminate).
        unfold start, start_scan, save_waited, MainReapStart.collect_temps.
        do 3 (rewrite PTree.gso by discriminate). apply PTree.gss.
      * split; [|exact Outstanding].
        intros id Away. unfold temps. rewrite PTree.gso by (intro Same; subst; apply Away; cbn; intuition).
        rewrite Kept by (intro Changed; apply Away, in_or_app; now right).
        unfold start, start_scan, save_waited, MainReapStart.collect_temps. untouched Away.
Qed.

Theorem clear_reaped_entry program k children producers status cfg temps slots view child i jm F :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  0 <= i < count -> count <= 32 -> Znth i slots = Some child -> NoDup (outstanding slots) ->
  temps ! _index = Some (counter i) -> children <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainChildEntry.pid_table children (pid_cells slots) *
    (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)) (m_phi jm) ->
  exists final,
    ordinary_view_step (globalenv program) (at_clear (after_wait_cont k) ve temps (m_dry jm), Some view) E0
      (cleared_entry (after_wait_cont k) ve temps (m_dry final), Some view) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (MainChildEntry.pid_table children (pid_cells (upd_Znth i slots None)) *
      (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)) (m_phi final).
Proof.
  intros count ve Range Count Entry Unique Index' Private Imported Owned.
  set (actor_count := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)) in *.
  assert (Binding : ve ! _children = Some (children, MainChildEntry.children_type)).
  { unfold ve, MainChildEntry.child_env. vm_compute. reflexivity. }
  assert (Value : ClightPrivateArray.assignment_value I32 Signed Mint32 (globalenv program) ve temps pid_zero empty_pid).
  { split; [exact I | split; [exact (decode_encode_val_general empty_pid Mint32 Mint32) |]].
    intro m. exists empty_pid. split; [constructor | reflexivity]. }
  destruct (@ClightPrivateArray.private_store_indexed_long MainWait.CompSpecs I32 Signed 32 _children children view Mint32
    (globalenv program) code ve temps ltac:(vm_compute; congruence) Binding Private eq_refl
    i _index jm (pid_cells slots) _ _ (Kseq after_pid_clear (after_wait_cont k)) (actor_count * F)
    ltac:(lia) Index' Value Imported Owned) as (final & Store & Sync & Ghost & Current).
  destruct (clear_pid_cell slots i child Range Entry Unique) as (Table & _).
  change (app_pred (MainChildEntry.pid_table children (upd_Znth i (pid_cells slots) empty_pid) *
    (actor_count * F)) (m_phi final)) in Current.
  rewrite Table in Current.
  exists final. exact (conj Store (conj Sync (conj Ghost Current))).
Qed.

(* A successful reply for a registered PID selects one actor and clears its
   private table entry. The shared mapping and the caller's frame persist. *)
Theorem run_children_clears_reaped_pid program w pid p k children producers status cfg te remaining slots
    jm view now sleeps out child why err F :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  let caller := MainReapStart.reap_caller_cont k ve te remaining in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p -> life p = Running (Returnstate (pid_result child) caller (m_dry jm)) ->
  wait_reply Int.mone (Some (child, why)) err ->
  count <= 32 -> NoDup (outstanding slots) ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  In child (outstanding slots) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  mapping w = Some view -> children <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainChildEntry.pid_table children (pid_cells slots) *
    (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)) (m_phi jm) ->
  exists i final temps,
    0 <= i < count /\ Znth i slots = Some child /\
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running (cleared_entry (after_wait_cont k) ve temps (m_dry final)))) now sleeps) out) /\
    temps ! _index = Some (counter i) /\ temps ! _pid__1 = Some (pid_result child) /\
    temps ! _remaining = Some (counter remaining) /\
    preserved_temps reap_lookup_changes te temps /\
    outstanding (upd_Znth i slots None) = remove Pos.eq_dec child (outstanding slots) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (MainChildEntry.pid_table children (pid_cells (upd_Znth i slots None)) *
      (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)) (m_phi final).
Proof.
  intros count ve caller Linked Idle Present At Good Count Unique Bounds Member Cfg Mapping Private Imported Owned.
  assert (NoErr : Int.repr (Z.pos child) <> Int.mone).
  { intro Equal. apply (proj1 (pids_distinguish_error _ _ _ Good)) in Equal. discriminate Equal. }
  destruct (reaped_pid_search program k children producers status cfg te remaining slots view child F
    Linked NoErr Count Unique Bounds Member Cfg Private) as
    (i & temps & Range & Entry & Guarded & Index & Pid & Remaining & Kept & Outstanding).
  destruct (clear_reaped_entry program k children producers status cfg temps slots view child i jm F
    Range Count Entry Unique Index Private Imported Owned) as (final & Store & Sync & Ghost & Current).
  pose proof (ClightControl.guarded_path_at _ _ _ _ (m_dry jm) Guarded (ex_intro _ jm (conj eq_refl Owned))) as Path.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Path Imported) as Before.
  assert (Steps : Smallstep.star ordinary_view_step (globalenv program)
    (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining) (m_dry jm), Some view) E0
    (cleared_entry (after_wait_cont k) ve temps (m_dry final), Some view)).
  { eapply Smallstep.star_right with (t1 := E0) (t2 := E0); eassumption || reflexivity. }
  exists i, final, temps. split; [exact Range |]. split; [exact Entry |]. split.
  - apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
    pose proof (ordinary_view_path_schedules _ pid _ _ Steps w p Present At Mapping) as Scheduled.
    unfold install_view in Scheduled. destruct w. cbn in Mapping. now subst.
  - exact (conj Index (conj Pid (conj Remaining (conj Kept (conj Outstanding (conj Sync (conj Ghost Current))))))).
Qed.
