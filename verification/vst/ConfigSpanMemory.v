From Coq Require Import Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigCompareMemory ConfigOwned ConfigReadStart.
From SemFlow Require ConfigId ConfigLibc ConfigNumber ConfigTaskRefinement ProgramLink.

Local Transparent mpred Nveric Sveric.

Definition strspn_external : Clight.fundef := Ctypes.External (EF_external "strspn"%string
  (mksignature [AST.Xptr; AST.Xptr] AST.Xlong cc_default)) [uchar_ptr; uchar_ptr] tulong cc_default.
Definition strspn_request p q k memory := Clight.Callstate strspn_external [p; q] k memory.
Definition span_word accept xs := size_word (Z.of_nat (ConfigId.span accept xs)).

Theorem strspn_external_generated : PTree.get _strspn (prog_defmap ConfigClight.prog) = Some (Gfun strspn_external).
Proof. reflexivity. Qed.

Theorem linked_strspn_external : match ProgramLink.linked with
  | Some program => PTree.get _strspn (prog_defmap program) = Some (Gfun strspn_external)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* The C library computes the length of an initial accepted segment and
   has no writes. The dry strings determine the result on every reply. *)
Inductive strspn_call : Clight.state -> Clight.state -> Prop :=
| SpanString m p q k (xs accept : list ascii) :
    ConfigLibc.dry_cstring m p (ConfigNumber.token_bytes xs) ->
    ConfigLibc.dry_cstring m q (ConfigNumber.token_bytes accept) ->
    strspn_call (strspn_request p q k m) (Clight.Returnstate (span_word accept xs) k m).

Theorem strspn_enabled jm sh1 sh2 p q xs accept R k :
  readable_share sh1 -> readable_share sh2 ->
  compare_resources sh1 sh2 p q (ConfigNumber.token_bytes xs) (ConfigNumber.token_bytes accept) R (m_phi jm) ->
  exists dst, strspn_call (strspn_request p q k (m_dry jm)) dst.
Proof.
  intros Read1 Read2 Owned.
  destruct (ConfigCompareMemory.compare_owned_strings _ _ _ _ _ _ _ _ Read1 Read2 Owned) as (First & Second).
  eexists. exact (SpanString _ _ _ _ xs accept First Second).
Qed.

Theorem strspn_realizes_contract jm sh1 sh2 p q xs accept R k dst :
  readable_share sh1 -> readable_share sh2 ->
  compare_resources sh1 sh2 p q (ConfigNumber.token_bytes xs) (ConfigNumber.token_bytes accept) R (m_phi jm) ->
  strspn_call (strspn_request p q k (m_dry jm)) dst ->
  dst = Clight.Returnstate (span_word accept xs) k (m_dry jm).
Proof.
  intros Read1 Read2 Owned Called.
  destruct (ConfigCompareMemory.compare_owned_strings _ _ _ _ _ _ _ _ Read1 Read2 Owned) as (First & Second).
  inversion Called as [m pb qb kont ys charset P Q]; subst.
  assert (ys = xs) by (apply ConfigTaskRefinement.token_bytes_injective; eapply ConfigLibc.dry_cstring_unique; eassumption).
  assert (charset = accept) by (apply ConfigTaskRefinement.token_bytes_injective; eapply ConfigLibc.dry_cstring_unique; eassumption).
  now subst.
Qed.
