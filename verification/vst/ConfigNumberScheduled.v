From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigHeapCalls ConfigNumber ConfigNumberMemory ProcessInput.
From SemFlow Require ConfigLibc DecimalPrefix ProcessCore.

Local Transparent mpred.

Theorem input_strtol_enabled ge w log pid p f state ids src endp k jm sh token R :
  ProcessCore.mapping w = None -> readable_share sh -> DecimalPrefix.token_has_no_space token ->
  strtol_before sh src endp (ProcessCore.errno_cell p) token R (m_phi jm) ->
  exists dst, input_step ge
    (replace_input_life w log pid p f state ids (strtol_request src endp k (m_dry jm)))
    (InputMemory pid ParseDecimal) dst.
Proof.
  intros Unmapped Read Spacing Owned.
  destruct (strtol_enabled _ _ _ _ _ _ _ k Read Spacing Owned) as (returned & Call).
  exists (replace_input_life w log pid p f state ids returned).
  apply input_memory_call_schedule; [exact Unmapped | exact Call | reflexivity].
Qed.

Theorem input_strtol_reply_realizes_contract ge w log pid p f state ids src endp k jm sh token R dst :
  readable_share sh -> heap_matches ids jm ->
  strtol_before sh src endp (ProcessCore.errno_cell p) token R (m_phi jm) ->
  input_step ge (replace_input_life w log pid p f state ids (strtol_request src endp k (m_dry jm)))
    (InputMemory pid ParseDecimal) dst ->
  exists cut value err after, strtol_result token cut value err /\
    dst = replace_input_life w log pid p f state ids (Clight.Returnstate (Vlong (Int64.repr value)) k (m_dry after)) /\
    heap_matches ids after /\ strtol_after sh src endp (ProcessCore.errno_cell p) token cut err R (m_phi after).
Proof.
  intros Read Heap Owned Step.
  destruct (input_memory_reply_at _ _ _ _ _ _ _ _ _ _ _ Step) as (ids' & returned & -> & Same & Call).
  cbn [input_memory_heaps] in Same. subst ids'.
  cbn [input_memory_call] in Call.
  pose proof (strtol_preserves_nextblock _ _ _ _ _ _ Call) as Blocks.
  destruct (strtol_call_realizes_contract _ _ _ _ _ _ _ _ _ Read Owned Call)
    as (cut & value & err & after & Result & -> & Ghost & Post).
  exists cut, value, err, after. refine (conj Result (conj eq_refl (conj _ Post))).
  cbn [ProcessCore.state_mem] in Blocks. unfold heap_matches, ConfigLibc.live_id_blocks, Mem.valid_block in *.
  now rewrite Ghost, Blocks.
Qed.
