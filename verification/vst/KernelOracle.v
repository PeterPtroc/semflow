From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From SemFlow Require Import KernelCalls.
From SemFlow Require HeapOracle.

Local Open Scope logic.

Definition oracle_at jm (history : KernelHistory) :=
  hd_error (ghost_of (m_phi jm)) = Some (HeapOracle.oracle_entry history).

(* The modes have the same carrier. HeapOracle changes only the head
   value of the external-state resource. No memory or caller frame is
   changed while a contract sees its own part of the history. *)
Lemma switch_history jm before after (F : mpred) :
  oracle_at jm before -> app_pred (has_ext before * F)%logic (m_phi jm) ->
  exists next, m_dry next = m_dry jm /\ oracle_at next after /\
    app_pred (has_ext after * F)%logic (m_phi next).
Proof.
  intros At Own.
  destruct (HeapOracle.replace_oracle_preserves_frame before after jm F At Own)
    as (next & Memory & _ & _ & Head & Frame).
  exists next. split; [exact Memory |]. split; [unfold oracle_at; now rewrite Head | exact Frame].
Qed.
