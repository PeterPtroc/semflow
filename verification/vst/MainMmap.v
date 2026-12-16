From Coq Require Import Bool List PArith Relation_Operators.
From compcert Require Import AST Ctypes Clight Clightdefs Cop Coqlib Errors Events Globalenvs Integers Maps Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import MainClight ProcessCore MmapGuard.
From SemFlow Require ClightLocal MainClose MainSharedInit ProcessPrivateStore ProcessSequential ProgramLink.

Import ListNotations.
Local Open Scope Z_scope.

Definition main_rename := ProgramLink.renamed_global MainClight.prog
  (ProgramLink.ceiling ProgramLink.units) 4.
Definition linked_main := ProgramLink.rename_func main_rename f_main.

Definition run_shared := Efield (Evar _run MainClose.t_run) _shared (tptr MainClose.t_shared).
Definition save_reply := Sassign run_shared (Etempvar _t'6 (tptr tvoid)).
Definition map_error := Ssequence
  (Scall None (Evar _perror (Tfunction [tptr tuchar] tvoid cc_default))
    [Evar (main_rename ___stringlit_21) (tarray tuchar 5)])
  (Sgoto _cleanup).
Definition guard_mapping := guard_stmt true _t'28 MainClose.t_shared map_error Sskip.
Definition check_mapping := Ssequence (Sset _t'28 run_shared) guard_mapping.

(* Extract the continuation of the actual mmap call, including the path
   through the result check. Keep the rest of main as generated. *)
Fixpoint after_mmap s : option (statement * statement * statement * statement) :=
  match s with
  | Ssequence (Ssequence ((Scall _ (Evar id _) _) as call) save) (Ssequence check tail) =>
      if Pos.eqb id _mmap then Some (call, save, check, tail) else after_mmap tail
  | Ssequence a b => match after_mmap a with Some parts => Some parts | None => after_mmap b end
  | _ => None
  end.
Definition after_check :=
  match after_mmap (fn_body linked_main) with Some (_, _, _, tail) => tail | None => Sskip end.

(* Recognize the if guarding munmap, including the call it protects. *)
Fixpoint munmap_guard s : option expr :=
  match s with
  | Sifthenelse cond (Ssequence (Ssequence (Sset _ _) (Scall _ (Evar id _) _)) _) _ =>
      if Pos.eqb id _munmap then Some cond else None
  | Ssequence a b => match munmap_guard a with Some found => Some found | None => munmap_guard b end
  | Slabel _ body => munmap_guard body
  | _ => None
  end.

Theorem linked_main_mmap_sites :
  match ProgramLink.linked with
  | Some program => PTree.get _main (prog_defmap program) = Some (Gfun (Internal linked_main)) /\
      (exists call, after_mmap (fn_body linked_main) = Some (call, save_reply, check_mapping, after_check)) /\
      (exists tail, after_check = Ssequence MainSharedInit.init_buffer
                                   (Ssequence MainSharedInit.init_trace_count tail)) /\
      munmap_guard (fn_body linked_main) = Some (guard_expr false _t'17 MainClose.t_shared)
  | None => False
  end.
Proof. vm_compute. split; [reflexivity |]. split; [eexists; reflexivity |]. split; [eexists; reflexivity | reflexivity]. Qed.

Local Definition reply_k le te k :=
  Kcall (Some _t'6) linked_main le te (Kseq save_reply (Kseq (Ssequence check_mapping after_check) k)).
Definition mmap_replied k le te m v := Returnstate v (reply_k le te k) m.
Local Definition saved_temp (te : temp_env) (v : val) := PTree.set _t'6 v te.
Local Definition tested_temp (te : temp_env) (v : val) := PTree.set _t'28 v (saved_temp te v).
Definition at_map_guard k le te m v := State linked_main guard_mapping (Kseq after_check k) le (tested_temp te v) m.

Local Definition run_shared_at_zero (program : Clight.program) :=
  match PTree.get _Run (prog_comp_env program) with
  | Some co => field_offset (prog_comp_env program) _shared (co_members co) = OK (0, Full)
  | None => False
  end.

Local Lemma linked_shared_offset :
  match ProgramLink.linked with Some program => run_shared_at_zero program | None => False end.
Proof. vm_compute. reflexivity. Qed.

Lemma eval_run_shared program le te m run :
  ProgramLink.linked = Some program -> PTree.get _run le = Some (run, MainClose.t_run) ->
  eval_lvalue (globalenv program) le te m run_shared run Ptrofs.zero Full.
Proof.
  intros Linked InEnv.
  pose proof linked_shared_offset as AtZero. rewrite Linked in AtZero.
  unfold run_shared_at_zero in AtZero.
  destruct (PTree.get _Run (prog_comp_env program)) as [co |] eqn:Composite; [|contradiction].
  change Ptrofs.zero with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)).
  eapply eval_Efield_struct with (id := _Run) (ofs := Ptrofs.zero) (co := co) (delta := 0);
    [|reflexivity | exact Composite | exact AtZero].
  eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local. exact InEnv.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma same_snapshot_step ge s t region :
  import_shared region (state_mem s) = Some (state_mem s) ->
  import_shared region (state_mem t) = Some (state_mem t) ->
  ClightLocal.ordinary_step ge s t ->
  ProcessSequential.ordinary_view_step ge (s, region) E0 (t, region).
Proof.
  intros Before After Step.
  apply ProcessSequential.OrdinaryViewStep with (synchronized := state_mem s).
  - exact Before.
  - replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
  - exact (shared_snapshot_round_trip _ _ _ After).
Qed.

(* The returned address is saved in the private Run, then loaded back
   into the exact temporary used by the generated test. *)
Theorem main_mmap_reply_reaches_guard program k le te m updated run v region :
  ProgramLink.linked = Some program -> PTree.get _run le = Some (run, MainClose.t_run) ->
  (v = map_failed_value \/ exists b, v = Vptr b Ptrofs.zero) ->
  Mem.store Mptr m run 0 v = Some updated ->
  import_shared region m = Some m -> import_shared region updated = Some updated ->
  Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
    (mmap_replied k le te m v, region) E0 (at_map_guard k le te updated v, region).
Proof.
  intros Linked Run Reply Store Before After.
  unfold mmap_replied, reply_k, at_map_guard, check_mapping, tested_temp.
  Ltac step rule := eapply Smallstep.star_left with (t1 := E0);
    [eapply same_snapshot_step; [| | rule]; assumption | | reflexivity].
  step ltac:(apply ClightLocal.step_returnstate).
  step ltac:(apply ClightLocal.step_skip_seq).
  step ltac:(eapply ClightLocal.step_assign with
        (loc := run) (ofs := Ptrofs.zero) (bf := Full) (v2 := v) (v := v) (m' := updated);
    [exact (eval_run_shared _ _ _ _ _ Linked Run)
    | constructor; apply PTree.gss
    | destruct Reply as [-> | [? ->]]; reflexivity
    | eapply assign_loc_value with (chunk := Mptr); [reflexivity | exact Store]]).
  step ltac:(apply ClightLocal.step_skip_seq).
  step ltac:(apply ClightLocal.step_seq).
  step ltac:(apply ClightLocal.step_seq).
  step ltac:(eapply ClightLocal.step_set with (v := v);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full); [now apply eval_run_shared |];
    eapply deref_loc_value with (chunk := Mptr); [reflexivity |];
    change (Mem.load Mptr updated run 0 = Some v); rewrite (Mem.load_store_same _ _ _ _ _ _ Store);
    destruct Reply as [-> | [? ->]]; reflexivity).
  step ltac:(apply ClightLocal.step_skip_seq).
  apply Smallstep.star_refl.
Qed.

Definition linux_c_steps ge pid :=
  clos_refl_trans_1n Host (fun w w' => schedule linux_step ge w pid CStep w').

Local Lemma prepend_stock_steps ge pid w mid :
  ProcessSequential.scheduled_c_steps ge pid w mid ->
  forall last, linux_c_steps ge pid mid last -> linux_c_steps ge pid w last.
Proof.
  induction 1 as [w | w next mid Step Tail IH]; intros last Rest; [exact Rest |].
  eapply rt1n_trans with (y := next).
  - exact (stock_schedule_is_linux_schedule _ _ _ _ _ Step).
  - exact (IH _ Rest).
Qed.

Local Lemma install_same_mapping w pid p s region :
  mapping w = region ->
  ProcessSequential.install_view w pid p (s, region) = update_life w pid p (Running s).
Proof. intros <-. now destruct w. Qed.

Local Lemma update_same_process w pid p first then_next :
  update_life (update_life w pid p first) pid (process (parent_pid p) (errno_cell p) first) then_next =
  update_life w pid p then_next.
Proof. unfold update_life, replace_processes. cbn. now rewrite PTree.set2. Qed.

Definition at_shared_initializer k le te m v :=
  State linked_main after_check k le (tested_temp te v) m.
Definition at_mmap_error k le te m :=
  State linked_main map_error (Kseq after_check k) le (tested_temp te map_failed_value) m.

(* Run is private, so assigning the mmap reply does not change the shared
   snapshot across the stock steps or the ABI-specific branch. *)
Theorem main_mmap_success_reaches_initializer program w pid p k le te m updated run b bytes :
  ProgramLink.linked = Some program -> PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (mmap_replied k le te m (Vptr b Ptrofs.zero)) ->
  mapping w = Some (shared_view b bytes) -> bytes <> [] -> run <> b ->
  Mem.store Mptr m run 0 (Vptr b Ptrofs.zero) = Some updated ->
  import_shared (mapping w) m = Some m ->
  linux_c_steps (globalenv program) pid w
    (update_life w pid p (Running (at_shared_initializer k le te updated (Vptr b Ptrofs.zero)))).
Proof.
  intros Linked Run Present Live Map Nonempty Separate Store Import.
  rewrite Map in Import.
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Separate Store) as After.
  set (v := Vptr b Ptrofs.zero) in *.
  pose proof (main_mmap_reply_reaches_guard _ k le te m updated run v _ Linked Run
    (or_intror (ex_intro _ b eq_refl)) Store Import After) as ToGuard.
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ ToGuard w p Present Live Map) as GuardPath.
  rewrite install_same_mapping in GuardPath by exact Map.
  eapply prepend_stock_steps; [exact GuardPath |].
  set (guarded := update_life w pid p (Running (at_map_guard k le te updated v))).
  set (ready := State linked_main Sskip (Kseq after_check k) le (tested_temp te v) updated).
  assert (AtGuard : PTree.get pid (processes guarded) =
    Some (process (parent_pid p) (errno_cell p) (Running (at_map_guard k le te updated v)))) by apply PTree.gss.
  pose proof (mapped_guard_schedules (globalenv program) guarded pid _ linked_main (Kseq after_check k)
    le (tested_temp te v) updated updated (shared_view b bytes) true _t'28 MainClose.t_shared map_error Sskip
    AtGuard eq_refl Map Nonempty (PTree.gss _ _ _)
    ltac:(change (import_shared (mapping w) updated = Some updated); now rewrite Map)) as GuardStep.
  unfold guarded in GuardStep. rewrite update_same_process in GuardStep.
  change (schedule linux_step (globalenv program) guarded pid CStep
    (update_life w pid p (Running ready))) in GuardStep.
  eapply rt1n_trans; [exact GuardStep |].
  eapply rt1n_trans; [apply stock_schedule_is_linux_schedule | apply rt1n_refl].
  let after := constr:(at_shared_initializer k le te updated v) in
  assert (ViewStep : ProcessSequential.ordinary_view_step (globalenv program)
      (ready, Some (shared_view b bytes)) E0 (after, Some (shared_view b bytes))).
  { apply same_snapshot_step; [exact After | exact After | apply ClightLocal.step_skip_seq]. }
  pose proof (ProcessSequential.ordinary_view_step_schedules _ pid (update_life w pid p (Running ready))
    _ ready _ _ (PTree.gss _ _ _) eq_refl Map ViewStep) as Next.
  rewrite install_same_mapping in Next by exact Map. rewrite update_same_process in Next. exact Next.
Qed.

Theorem main_mmap_failure_reaches_error program w pid p k le te m updated run :
  ProgramLink.linked = Some program -> PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (mmap_replied k le te m map_failed_value) -> mapping w = None ->
  Mem.store Mptr m run 0 map_failed_value = Some updated ->
  ProcessSequential.scheduled_c_steps (globalenv program) pid w
    (update_life w pid p (Running (at_mmap_error k le te updated))).
Proof.
  intros Linked Run Present Live Map Store.
  pose proof (main_mmap_reply_reaches_guard _ k le te m updated run map_failed_value None
    Linked Run (or_introl eq_refl) Store eq_refl eq_refl) as ToGuard.
  assert (Failure : ProcessSequential.ordinary_view_step (globalenv program)
      (at_map_guard k le te updated map_failed_value, None) E0 (at_mmap_error k le te updated, None)).
  { apply same_snapshot_step; try reflexivity.
    apply failed_guard_uses_stock_step. apply PTree.gss. }
  assert (Path : Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
      (mmap_replied k le te m map_failed_value, None) E0 (at_mmap_error k le te updated, None)).
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0);
      [exact ToGuard | apply Smallstep.star_one; exact Failure | reflexivity]. }
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ Path w p Present Live Map) as Steps.
  now rewrite install_same_mapping in Steps by exact Map.
Qed.
