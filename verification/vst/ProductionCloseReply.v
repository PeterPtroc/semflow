From Coq Require Import Lia List Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionOutputFile ProductionSingleRoot.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionFileOpen ProductionMainOutput ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition final_root := single_root_at true (fun _ => True).

Theorem fair_close_reply points program call run ep writer fd k m n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  final_root writer call ep (close_request fd k m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  exists j err memory,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    ProductionFileOpen.errno_reply (process None ep (Running (close_request fd k m))) m err memory /\
    final_root None call ep (Returnstate (int_arg 0) k memory) (at_state run (S j)) /\
    output_handle (at_state run (S j)) = None /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\
    libc (at_state run (S j)) = libc (at_state run n) /\
    acquired_resources (at_state run (S j)) = acquired_resources (at_state run n) /\
    semaphore_set (host_of (at_state run (S j))) = semaphore_set (host_of (at_state run n)).
Proof.
  intros Link Exec Fair Healthy Root Closed Handle.
  set (P := fun s => output_handle s = Some (output_descriptor (root_pid call) fd)).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' Open (_ & _ & _ & _ & Same & _). unfold P. now rewrite Same. }
  assert (Possible : forall s, final_root writer call ep (close_request fd k m) s -> P s ->
    exists reply next effects, output_reply program s (root_pid call)
      (process None ep (Running (close_request fd k m))) (close_request fd k m) reply next effects).
  { intros s Here Open. exists ExternalOK, (Returnstate (int_arg 0) k m), (close_effects s).
    apply OutputCloseSuccess with (err := None); [exact Open|now split]. }
  destruct (ProductionMainOutput.fair_output_management_reply (fun _ => True) points program call run ep "close"%string
    (mksignature [AST.Xint] AST.Xint cc_default) [tint] tint cc_default [Vint fd] k m n P Link Exec Fair
    (or_intror (or_intror (or_intror (or_introl eq_refl)))) Preserve Possible Root Closed Handle)
    as (j & reply & next & effects & Later & Event & Here & _ & (In & Out & Lib & Acq & _ & _ & Sem & _) & Reply & Returned).
  inversion Reply; subst.
  2: { exfalso. apply Healthy. exists j, (ExternalEvent (root_pid call) CleanupFailed). exact (conj Event I). }
  match goal with H : ProductionFileOpen.errno_reply _ _ ?e ?new |- _ => exists j,e,new; refine (conj Later (conj Event (conj H _))) end.
  rewrite Returned. unfold publish_output. rewrite merge_without_mapping by (exact (root_no_mapping _ _ _ _ Here) || reflexivity).
  split.
  - constructor; cbn [host_of runtime ProcessSleep.timed_process_host update_life replace_processes processes parent_pid errno_cell].
    + exact (root_invocation _ _ _ _ Here).
    + change (PTree.set (root_pid call) (process None ep (Running (Returnstate (int_arg 0) k m')))
        (processes (host_of (at_state run j))) = PTree.set (root_pid call)
        (process None ep (Running (Returnstate (int_arg 0) k m'))) (PTree.empty _)).
      now rewrite (root_processes _ _ _ _ Here), PTree.set2.
    + reflexivity.
    + exact (root_no_timer _ _ _ _ Here).
    + reflexivity.
    + exact (root_not_detached _ _ _ _ Here).
    + exact I.
  - refine (conj eq_refl (conj In (conj Out (conj Lib (conj _ Sem))))).
    cbn [close_effects acquired_resources output_acquisitions]. now rewrite app_nil_r.
Qed.
