From Coq Require Import Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_base.
From SemFlow Require Import ConfigClight ConfigReadEOF ConfigReadReport ConfigReadReportIO ProcessCore ScalarStore.
From SemFlow Require ConfigLibc ConfigNumber ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Close Scope string_scope.

Inductive EndReport := ReadErrorReport | MissingConfigReport | FileErrorReport (label : string).

Definition end_report_external kind : Clight.fundef := match kind with
  | ReadErrorReport | FileErrorReport _ => Ctypes.External (EF_external "perror"%string
      (mksignature [AST.Xptr] AST.Xvoid cc_default)) [tptr tuchar] tvoid cc_default
  | MissingConfigReport => report_external
  end.

Definition end_report_args kind (stderr msg : val) : list val := match kind with
  | ReadErrorReport | FileErrorReport _ => [msg] | MissingConfigReport => [stderr; msg]
  end.
Definition end_report_request kind stderr msg k m :=
  Clight.Callstate (end_report_external kind) (end_report_args kind stderr msg) k m.
Definition end_report_result kind ret := match kind with
  | ReadErrorReport | FileErrorReport _ => Vundef | MissingConfigReport => Vint ret
  end.
Definition end_report_text kind := match kind with
  | ReadErrorReport => read_label | MissingConfigReport => missing_text | FileErrorReport label => label
  end.
Definition end_report_attempt kind old := match kind with
  | ReadErrorReport => ReadDiagnostic old
  | MissingConfigReport => MissingConfigDiagnostic
  | FileErrorReport label => FileDiagnostic label old
  end.
Definition end_report_bytes (error_text : int -> list byte) kind old := match kind with
  | ReadErrorReport => ConfigWords.bytes "read input: "%string ++ error_text old ++ [Byte.repr 10]
  | MissingConfigReport => ConfigWords.bytes missing_text
  | FileErrorReport label => ConfigWords.bytes (label ++ ": ")%string ++ error_text old ++ [Byte.repr 10]
  end.

(* The locale supplies the error text. This is the stderr destination's
   logical output. The reply retains a written prefix on a stream error. *)
Inductive libc_end_report pr stderr error_text :
  EndReport -> Clight.state -> DiagnosticAttempt -> list byte -> Clight.state -> Prop :=
| RunEndReport kind msg k m m' old ret error emitted :
    isptr stderr ->
    ConfigLibc.dry_cstring m msg (ConfigWords.bytes (end_report_text kind)) ->
    Mem.loadv Mint32 m (errno_cell pr) = Some (Vint old) ->
    report_effect (end_report_bytes error_text kind old) ret error emitted ->
    report_errno pr m error m' ->
    libc_end_report pr stderr error_text kind (end_report_request kind stderr msg k m)
      (end_report_attempt kind old) emitted (Clight.Returnstate (end_report_result kind ret) k m').

Definition end_report_frame_at sh pr kind msg old R :=
  (ConfigNumber.errno_at (errno_cell pr) old * (cstring sh (ConfigWords.bytes (end_report_text kind)) msg * R))%logic.

Definition end_report_frame := end_report_frame_at Ers.

Theorem end_report_realizes_call_at sh jm pr kind stderr error_text msg old R k attempt emitted returned :
  end_report_frame_at sh pr kind msg old R (m_phi jm) ->
  libc_end_report pr stderr error_text kind
    (end_report_request kind stderr msg k (m_dry jm)) attempt emitted returned ->
  exists ret error jm',
    attempt = end_report_attempt kind old /\
    returned = Clight.Returnstate (end_report_result kind ret) k (m_dry jm') /\
    report_effect (end_report_bytes error_text kind old) ret error emitted /\
    ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    end_report_frame_at sh pr kind msg (match error with None => old | Some e => Int.repr e end) R (m_phi jm').
Proof.
  intros Owned Called.
  assert (ReadOld : Mem.loadv Mint32 (m_dry jm) (errno_cell pr) = Some (Vint old)).
  { unfold end_report_frame_at, ConfigNumber.errno_at in Owned.
    eapply WritevMemory.errno_mapsto_load; exact Owned. }
  destruct kind; inversion Called; subst;
    match goal with
    | Read : Mem.loadv Mint32 (m_dry jm) (errno_cell pr) = Some (Vint ?observed) |- _ =>
        try (rewrite ReadOld in Read; injection Read as <-)
    end;
    match goal with
    | Errno : report_errno _ _ ?error _ |- _ =>
        destruct error as [err |]; cbn [report_errno] in Errno;
        [destruct (WritevMemory.errno_mapsto_store_frame_and_ghost _ _ _ _ _ _ Owned Errno)
          as (jm' & Dry & Ghost & Post);
         eexists _, (Some err), jm'; rewrite Dry; repeat split; try reflexivity; eassumption
        |subst; eexists _, None, jm; repeat split; try reflexivity; eassumption]
    end.
Qed.

Theorem end_report_realizes_call jm pr kind stderr error_text msg old R k attempt emitted returned :
  end_report_frame pr kind msg old R (m_phi jm) ->
  libc_end_report pr stderr error_text kind
    (end_report_request kind stderr msg k (m_dry jm)) attempt emitted returned ->
  exists ret error jm',
    attempt = end_report_attempt kind old /\
    returned = Clight.Returnstate (end_report_result kind ret) k (m_dry jm') /\
    report_effect (end_report_bytes error_text kind old) ret error emitted /\
    ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    end_report_frame pr kind msg (match error with None => old | Some e => Int.repr e end) R (m_phi jm').
Proof. exact (end_report_realizes_call_at Ers jm pr kind stderr error_text msg old R k attempt emitted returned). Qed.
