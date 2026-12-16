From Coq Require Import Lia Strings.String Numbers.DecimalString Relations.Relation_Operators.
From VST.msl Require Import predicates_hered.

From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From SemFlow Require Import ConfigClight ConfigReadReport ConfigReadCleanup ProcessCore.
From compcert Require Import Globalenvs Maps.
From SemFlow Require ClightLocal.
From SemFlow Require ConfigLibc ConfigNumber ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Close Scope string_scope.

Definition report_bytes (number : int64) (message : list byte) :=
  ConfigWords.bytes ("input line " ++ NilZero.string_of_int (Z.to_int (Int64.unsigned number)) ++ ": ")%string
  ++ message ++ [Byte.repr 10].

(* The byte sequence is the logical output of the stderr stream. Bytes
   accepted by stdio need not have reached an underlying descriptor yet. *)
Inductive report_effect (bytes : list byte) : int -> option Z -> list byte -> Prop :=
| ReportWritten errno_write : Zlength bytes <= Int.max_signed ->
    report_effect bytes (Int.repr (Zlength bytes)) errno_write bytes
| ReportWriteFailed count ret err : (count <= List.length bytes)%nat -> Int.signed ret < 0 ->
    0 < err <= Int.max_signed ->
    report_effect bytes ret (Some err) (firstn count bytes).

Definition report_errno pr m error m' := match error with
  | None => m' = m
  | Some err => set_errno pr m err = Some m'
  end.

(* This interface implements the fixed format of the parser's call.
   The ambient process semantics must supply the live stderr stream. *)
Inductive libc_line_report pr stderr (old : list byte) : Clight.state -> Clight.state -> list byte -> Prop :=
| RunLineReport m m' fmt number pointer message k ret error emitted :
    isptr stderr ->
    ConfigLibc.dry_cstring m fmt (ConfigWords.bytes report_format) ->
    ConfigLibc.dry_cstring m pointer message ->
    report_effect (report_bytes number message) ret error emitted ->
    report_errno pr m error m' ->
    libc_line_report pr stderr old
      (Clight.Callstate report_external [stderr; fmt; Vlong number; pointer] k m)
      (Clight.Returnstate (Vint ret) k m') (old ++ emitted).

Definition report_strings fmt sh pointer message :=
  (cstring Ers (ConfigWords.bytes report_format) fmt * cstring sh message pointer)%logic.

Theorem owned_line_report_arguments jm fmt sh pointer message R :
  readable_share sh -> (report_strings fmt sh pointer message * R)%logic (m_phi jm) ->
  ConfigLibc.dry_cstring (m_dry jm) fmt (ConfigWords.bytes report_format) /\
  ConfigLibc.dry_cstring (m_dry jm) pointer message.
Proof.
  intros Readable Owned. unfold report_strings in Owned. split.
  - eapply ConfigLibc.owned_cstring_load with (R := (cstring sh message pointer * R)%logic).
    + apply readable_Ers.
    + now rewrite <- sepcon_assoc.
  - eapply ConfigLibc.owned_cstring_load with (R := (cstring Ers (ConfigWords.bytes report_format) fmt * R)%logic).
    + exact Readable.
    + rewrite <- sepcon_assoc, (sepcon_comm (cstring sh message pointer) (cstring Ers (ConfigWords.bytes report_format) fmt)). exact Owned.
Qed.

Theorem line_report_realizes_call_with_ghost jm pr stderr fmt sh pointer number message old errno R k returned new :
  readable_share sh ->
  (report_strings fmt sh pointer message * (ConfigNumber.errno_at (errno_cell pr) errno * R))%logic (m_phi jm) ->
  libc_line_report pr stderr old
    (Clight.Callstate report_external [stderr; fmt; Vlong number; pointer] k (m_dry jm)) returned new ->
  exists ret error emitted jm',
    returned = Clight.Returnstate (Vint ret) k (m_dry jm') /\
    new = old ++ emitted /\ report_effect (report_bytes number message) ret error emitted /\
    compcert_rmaps.RML.R.ghost_of (m_phi jm') = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    (report_strings fmt sh pointer message *
     (ConfigNumber.errno_at (errno_cell pr) (match error with None => errno | Some e => Int.repr e end) * R))%logic
      (m_phi jm').
Proof.
  intros Readable Owned Call.
  destruct (owned_line_report_arguments _ _ _ _ _ _ Readable Owned) as [_ Message].
  inversion Call as [m m' f' n' p' msg k' ret error emitted Stream Format Read Effect Errno]; subst.
  assert (msg = message) as -> by (eapply ConfigLibc.dry_cstring_unique; eassumption).
  destruct error as [err |]; cbn [report_errno] in Errno.
  - assert (Frame : (ConfigNumber.errno_at (errno_cell pr) errno * (report_strings fmt sh pointer message * R))%logic
      (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
    destruct (WritevMemory.errno_mapsto_store_frame_and_ghost _ _ _ _ _ _ Frame Errno) as (jm' & Dry & Ghost & After).
    exists ret, (Some err), emitted, jm'. rewrite Dry. repeat split; try reflexivity; try assumption.
    eapply WritevMemory.use_derives; [|exact After]. unfold int_arg. cancel.
  - subst m'. exists ret, None, emitted, jm. repeat split; try reflexivity; assumption.
Qed.

Theorem line_report_realizes_call jm pr stderr fmt sh pointer number message old errno R k returned new :
  readable_share sh ->
  (report_strings fmt sh pointer message * (ConfigNumber.errno_at (errno_cell pr) errno * R))%logic (m_phi jm) ->
  libc_line_report pr stderr old
    (Clight.Callstate report_external [stderr; fmt; Vlong number; pointer] k (m_dry jm)) returned new ->
  exists ret error emitted jm',
    returned = Clight.Returnstate (Vint ret) k (m_dry jm') /\
    new = old ++ emitted /\ report_effect (report_bytes number message) ret error emitted /\
    (report_strings fmt sh pointer message *
     (ConfigNumber.errno_at (errno_cell pr) (match error with None => errno | Some e => Int.repr e end) * R))%logic
      (m_phi jm').
Proof.
  intros Readable Owned Call.
  destruct (line_report_realizes_call_with_ghost jm pr stderr fmt sh pointer number message old errno R k returned new
    Readable Owned Call) as (ret & error & emitted & jm' & Returned & Bytes & Effect & _ & Resources).
  exists ret, error, emitted, jm'. tauto.
Qed.

Definition report_c_steps ge pid pr w :=
  clos_refl_trans_1n Clight.state
    (fun s t => reduce clight_internal_step ge pid pr w s CStep (Running t) w).

Local Lemma ordinary_report_step ge pid pr w s t :
  clight_internal_step ge s t -> reduce clight_internal_step ge pid pr w s CStep (Running t) w.
Proof. intro Step. apply ReduceC; [eapply ClightLocal.ordinary_step_has_local_source |]; exact Step. Qed.

Theorem report_skip_reaches_cleanup ge pid pr w k ve te m :
  PTree.get _error te = Some nullval ->
  report_c_steps ge pid pr w (Clight.State f_config_read report_statement (Clight.Kseq reader_cleanup k) ve te m)
    (Clight.State f_config_read reader_cleanup k ve te m).
Proof.
  intro Empty. eapply Relation_Operators.rt1n_trans.
  - apply ordinary_report_step, line_report_skips_empty_error. exact Empty.
  - eapply Relation_Operators.rt1n_trans; [apply ordinary_report_step, ClightLocal.step_skip_seq | constructor].
Qed.

Definition pending_line_report_at code k ve te m stderr fmt number pointer :=
  Clight.Callstate report_external [stderr; fmt; Vlong number; pointer]
    (Clight.Kcall None code ve (PTree.set _t'17 stderr te) (Clight.Kseq reader_cleanup k)) m.

(* The control prefix uses only local statements. Its final step selects
   the generated variadic call without changing the enclosing host. *)
Definition report_control_step ge s t :=
  local_c_state s /\ forall pid p w, reduce clight_internal_step ge pid p w s CStep (Running t) w.
Definition report_control_steps ge := clos_refl_trans_1n _ (report_control_step ge).

Local Lemma ordinary_report_control_step ge s t :
  clight_internal_step ge s t -> report_control_step ge s t.
Proof.
  intro Step. split.
  - eapply ClightLocal.ordinary_step_has_local_source; exact Step.
  - intros. now apply ordinary_report_step.
Qed.

Theorem report_control_reaches_call_at (ge : Clight.genv) code fmt k ve te m stream_cell sb so fb fn number eb eo :
  PTree.get _error te = Some (Vptr eb eo) ->
  Mem.weak_valid_pointer m eb (Ptrofs.unsigned eo) = true ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  Mem.loadv Mptr m (Vptr stream_cell Ptrofs.zero) = Some (Vptr sb so) ->
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get fmt ve = None -> Genv.find_symbol ge fmt = Some fb ->
  PTree.get _start_line te = Some (Vlong number) ->
  report_control_steps ge
    (Clight.State code (report_statement_at fmt) (Clight.Kseq reader_cleanup k) ve te m)
    (pending_line_report_at code k ve te m (Vptr sb so) (Vptr fb Ptrofs.zero) number (Vptr eb eo)).
Proof.
  intros Err Valid Unshadowed Stream Load Function Symbol External Format FormatSymbol Number.
  eapply Relation_Operators.rt1n_trans; [now apply ordinary_report_control_step, (line_report_selects_diagnostic_at _ _ _ _ _ _ eb eo fmt) |].
  eapply Relation_Operators.rt1n_trans; [apply ordinary_report_control_step, ClightLocal.step_seq |].
  eapply Relation_Operators.rt1n_trans.
  { apply ordinary_report_control_step. exact (line_report_loads_stderr ge code
      (Clight.Kseq (report_call fmt) (Clight.Kseq reader_cleanup k)) ve te m stream_cell
      (Vptr sb so) Unshadowed Stream Load). }
  eapply Relation_Operators.rt1n_trans; [apply ordinary_report_control_step, ClightLocal.step_skip_seq |].
  unfold pending_line_report_at. eapply Relation_Operators.rt1n_trans; [|constructor].
  split; [exact I |]. intros pid pr w.
  eapply line_report_enters_external; try eassumption.
  - apply PTree.gss.
  - now rewrite PTree.gso by discriminate.
  - now rewrite PTree.gso by discriminate.
Qed.

Theorem report_reaches_call_at (ge : Clight.genv) pid pr w code fmt k ve te m stream_cell sb so fb fn number eb eo :
  PTree.get _error te = Some (Vptr eb eo) ->
  Mem.weak_valid_pointer m eb (Ptrofs.unsigned eo) = true ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  Mem.loadv Mptr m (Vptr stream_cell Ptrofs.zero) = Some (Vptr sb so) ->
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get fmt ve = None -> Genv.find_symbol ge fmt = Some fb ->
  PTree.get _start_line te = Some (Vlong number) ->
  report_c_steps ge pid pr w
    (Clight.State code (report_statement_at fmt) (Clight.Kseq reader_cleanup k) ve te m)
    (pending_line_report_at code k ve te m (Vptr sb so) (Vptr fb Ptrofs.zero) number (Vptr eb eo)).
Proof.
  intros Err Valid Unshadowed Stream Load Function Symbol External Format FormatSymbol Number.
  pose proof (report_control_reaches_call_at ge code fmt k ve te m stream_cell sb so fb fn number eb eo
    Err Valid Unshadowed Stream Load Function Symbol External Format FormatSymbol Number) as Path.
  induction Path as [s |s mid t (_ & Step) Rest IH]; [constructor |].
  eapply Relation_Operators.rt1n_trans with (y := mid); [exact (Step pid pr w) | exact IH].
Qed.

Definition pending_line_report := pending_line_report_at f_config_read.

Theorem report_reaches_call (ge : Clight.genv) pid pr w k ve te m stream_cell sb so fb fn number eb eo :
  PTree.get _error te = Some (Vptr eb eo) ->
  Mem.weak_valid_pointer m eb (Ptrofs.unsigned eo) = true ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  Mem.loadv Mptr m (Vptr stream_cell Ptrofs.zero) = Some (Vptr sb so) ->
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get ___stringlit_23 ve = None -> Genv.find_symbol ge ___stringlit_23 = Some fb ->
  PTree.get _start_line te = Some (Vlong number) ->
  report_c_steps ge pid pr w
    (Clight.State f_config_read report_statement (Clight.Kseq reader_cleanup k) ve te m)
    (pending_line_report k ve te m (Vptr sb so) (Vptr fb Ptrofs.zero) number (Vptr eb eo)).
Proof.
  exact (report_reaches_call_at ge pid pr w f_config_read ___stringlit_23 k ve te m stream_cell sb so fb fn number eb eo).
Qed.

Theorem report_call_resumes_cleanup ge pid pr w k ve te jm stderr fmt sh pointer number message old errno R returned new :
  readable_share sh ->
  (report_strings fmt sh pointer message * (ConfigNumber.errno_at (errno_cell pr) errno * R))%logic (m_phi jm) ->
  libc_line_report pr stderr old (pending_line_report k ve te (m_dry jm) stderr fmt number pointer) returned new ->
  exists ret error emitted jm',
    report_c_steps ge pid pr w returned
      (Clight.State f_config_read reader_cleanup k ve (PTree.set _t'17 stderr te) (m_dry jm')) /\
    new = old ++ emitted /\ report_effect (report_bytes number message) ret error emitted /\
    (report_strings fmt sh pointer message *
     (ConfigNumber.errno_at (errno_cell pr) (match error with None => errno | Some e => Int.repr e end) * R))%logic
      (m_phi jm').
Proof.
  intros Readable Owned Call. unfold pending_line_report in Call.
  destruct (line_report_realizes_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Readable Owned Call)
    as (ret & error & emitted & jm' & -> & Bytes & Effect & Own).
  exists ret, error, emitted, jm'. split; [|tauto].
  eapply Relation_Operators.rt1n_trans; [apply ordinary_report_step, ClightLocal.step_returnstate |].
  eapply Relation_Operators.rt1n_trans; [apply ordinary_report_step, ClightLocal.step_skip_seq | constructor].
Qed.
