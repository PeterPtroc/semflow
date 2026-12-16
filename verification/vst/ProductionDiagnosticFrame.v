From Coq Require Import List.
From compcert Require Import Integers Values.
From SemFlow Require Import ProcessDiagnostics ProcessInput ProcessInputClose ProductionExecution ProductionInput
  ProductionDiagnostics ProductionReadStat.
From SemFlow Require ProductionLibc.

(* Diagnostics may append arbitrary output, including partial reports.
   Their owner and handle remain the ones installed by the loader. *)
Definition channel log := (stderr_owner log, stderr_pointer log).
Definition current_channel s := option_map channel (diagnostics (libc s)).
Local Definition reader_channel session := match session with
 | ReadingInput h => channel (diagnostic_stderr (input_diagnostics h))
 | ClosedInput dh _ => channel (diagnostic_stderr dh)
 end.
Local Lemma reader_keeps_channel ge before event after :
  reader_session_step ge before event after -> reader_channel after = reader_channel before.
Proof.
  destruct 1; try reflexivity.
  - destruct H; try reflexivity. destruct H; reflexivity.
  - destruct H; reflexivity.
Qed.

Lemma step_channel points program s event after :
  production_step program (linux_integration points) s event after -> current_channel after = current_channel s.
Proof.
  destruct 1 as [|before output local output' result Open Step|
    before after pid reply p ef args ret cc operands k m Found Life Idle Clock External|]; try reflexivity.
  - destruct External as [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
    + destruct Print. match goal with D : diagnostic_reply _ _ _ _ _ _ _ |- _ => destruct D end; try reflexivity.
      unfold current_channel. match goal with D : diagnostics _ = Some _ |- _ => rewrite D end. reflexivity.
    + destruct Unmap; reflexivity.
    + destruct Kill; reflexivity.
    + destruct Signal; reflexivity.
    + destruct Libc. match goal with D : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ => destruct D end; try reflexivity.
      unfold current_channel. match goal with D : diagnostics _ = Some _ |- _ => rewrite D end. reflexivity.
    + destruct Output; reflexivity.
    + destruct Input; reflexivity.
    + destruct Reader as [s session event next who code Active Step Class Visible].
      transitivity (Some (reader_channel next)); [destruct next; reflexivity|].
      rewrite (reader_keeps_channel _ _ _ _ Step).
      unfold current_channel, reader_of, input_host_of in *.
      destruct (input_stream (libc s)), (diagnostics (libc s)); inversion Active; reflexivity.
    + contradiction.
Qed.

Theorem reachable_report_ready points program call s :
  reachable program (linux_integration points) call s -> report_ready call s.
Proof.
  assert (Ready : forall t, report_ready call t <-> exists b ofs,
    current_channel t = Some (root_pid call,Vptr b ofs)).
  { intro t. unfold current_channel, report_ready. split.
    - intros (log & D & Owner & b & ofs & Addr). exists b,ofs. rewrite D. unfold channel. cbn. now rewrite Owner,Addr.
    - intros (b & ofs & At). destruct (diagnostics (libc t)) as [log|]; [|discriminate At].
      injection At as Owner Addr. exists log. split; [reflexivity|]. split; [exact Owner|now exists b,ofs]. }
  rewrite Ready. induction 1 as [t Init|t event u Reach IH Active Step].
  - destruct Init as [_ (globals & m & main & fn & argv & ep & cell & H)].
    repeat match type of H with _ /\ _ => destruct H as [_ H] end.
    destruct H as (stream & text & _ & _ & Libc & _). exists stream,Ptrofs.zero. unfold current_channel. now rewrite Libc.
  - rewrite (step_channel _ _ _ _ _ Step). exact IH.
Qed.
