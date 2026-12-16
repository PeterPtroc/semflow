From Coq Require Import List PArith.
From compcert Require Import AST Ctypes Clight Maps.
From SemFlow Require Import ClightCallRegion ProductionWorkerRegion.
From SemFlow Require MainClight MainChildEntry MainForkReturn MainIpcReturn MainMmap MainReapEntry
  MainReapStart ProductionMainChildren ProductionMainRead ProgramLink.

Local Lemma outside_layout (vs : list (ident * type)) id types :
  ~ In id (var_names vs) ->
  PTree.get id (fold_left (fun ts '(name, ty) => PTree.set name ty ts) vs types) = PTree.get id types.
Proof.
  revert types. induction vs as [|[name ty] vs IH]; intros types Free; [reflexivity|].
  cbn in Free |- *. rewrite IH by tauto. apply PTree.gso. intuition congruence.
Qed.

Local Lemma main_locals le : ProductionMainChildren.main_layout le -> unshadowed MainMmap.linked_main le.
Proof.
  intros Layout id Free. specialize (Layout id). unfold ProductionMainRead.main_types, ClightStackInit.stack_layout in Layout.
  rewrite outside_layout, PTree.gempty in Layout by exact Free. destruct (PTree.get id le); [discriminate Layout|reflexivity].
Qed.

(* The only nonlocal edge out of the wait loop leads to the abort path.
   Check its continuation independently of the earlier creation loop. *)
Local Definition failed := Pos.eqb MainClight._failed.
Local Definition failure := match find_label MainClight._failed (fn_body MainForkReturn.code) Kstop with
  | Some (s,Kseq tail _) => (s,tail) | _ => (Sskip,Sskip) end.
Local Lemma parent_calls : match ProgramLink.linked with Some program =>
  let ge := globalenv program in
  let check f labels := check_statement (direct ge (check_function ge 12) f) labels false false in
  let reap := check MainReapEntry.linked_reap no_labels in
  let collect := check MainForkReturn.code failed in
  let main := check MainMmap.linked_main no_labels in
  reap MainReapEntry.save_wait_pid = true /\
  reap (Sloop MainReapEntry.wait_loop_body MainReapEntry.wait_loop_test) = true /\
  reap MainReapEntry.reap_return = true /\
  collect MainReapStart.save_pid = true /\ collect MainReapStart.handle_reply = true /\
  collect MainReapStart.collect_loop = true /\ collect MainReapStart.collect_finish = true /\
  collect (fst failure) = true /\ collect (snd failure) = true /\
  main MainIpcReturn.children_result = true /\ main MainIpcReturn.after_children = true /\
  main ProductionMainRead.main_tail = true
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Theorem parent_region program le regs b cap sid children producers status te count m :
  ProgramLink.linked = Some program -> ProductionMainChildren.main_layout le ->
  in_region (globalenv program) (MainReapStart.at_first_waitpid
    (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b cap sid)
    (MainChildEntry.child_env children producers status) te count status m).
Proof.
  intros Linked Layout. pose proof parent_calls as Checks. rewrite Linked in Checks.
  destruct Checks as (Save & Wait & Ret & Pid & Reply & Loop & Done & Abort & Fail & Result & After & Tail).
  exists O,false. split; [reflexivity|intros _]. split; [intros id _; apply PTree.gempty|].
  exists no_labels,false. apply Pending with (last:=false); [now exists 12|].
  apply First; [now exists 12|]. apply Pending with (last:=false); [now exists 12|].
  eapply Caller with (jumps:=failed) (mode:=false); [intros id Bad; discriminate Bad|apply child_locals|].
  apply Pending with (last:=false); [now exists 12|]. apply Pending with (last:=false); [now exists 12|].
  apply First; [now exists 12|]. apply Pending with (last:=false); [now exists 12|].
  eapply Caller with (jumps:=no_labels) (mode:=false).
  - intros id Jump. apply Pos.eqb_eq in Jump. subst id. exists (fst failure),(snd failure).
    split; [reflexivity|]. split; now exists 12.
  - now apply main_locals.
  - apply Pending with (last:=false); [now exists 12|]. apply Pending with (last:=false); [now exists 12|].
    apply Pending with (last:=false); [now exists 12|]. apply Top. intros id Bad. discriminate Bad.
Qed.
