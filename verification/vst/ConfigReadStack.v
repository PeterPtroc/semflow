From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_lemmas.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigHeap ConfigHeapCalls ConfigGetline ConfigReadStart ConfigReadFields ConfigReadCleanup
  ConfigReadReleaseStep ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ClightLocal ConfigLibc ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition stack_range a := (id_block a, 0, id_size a).

(* The Clight stack uses the same CompCert permissions as heap blocks.
   Freeing stack ranges consumes their memory shares without updating the
   libc allocation oracle. *)
Lemma free_owned_stack stack jm R :
  Forall (fun a => 0 < id_size a) stack ->
  (owned stack * R)%logic (m_phi jm) ->
  exists after,
    Mem.free_list (m_dry jm) (List.map stack_range stack) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry after) = Mem.nextblock (m_dry jm) /\ R (m_phi after).
Proof.
  intro Positive. revert jm. induction Positive as [|a rest Size Sizes IH]; intros jm Own.
  - exists jm. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    change ((emp * R)%logic (m_phi jm)) in Own.
    eapply WritevMemory.use_derives; [|exact Own]. cancel.
  - change (((allocation_at a * owned rest) * R)%logic (m_phi jm)) in Own.
    assert (Framed : (allocation_at a * (owned rest * R))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
    destruct (free_call_preserves_frame jm a [] (owned rest * R)%logic Clight.Kstop Size Framed)
      as (m' & Released & _ & Frame).
    set (jm1 := free_juicy_mem jm m' (id_block a) 0 (id_size a) Released) in *.
    destruct (IH jm1 Frame) as (after & Free & Ghost & Block & Post).
    exists after. split.
    + cbn [List.map stack_range Mem.free_list]. rewrite Released. exact Free.
    + split.
      * rewrite Ghost. apply free_preserves_ghost.
      * split; [|exact Post]. rewrite Block. eapply Mem.nextblock_free; exact Released.
Qed.

Definition reader_stack_env line fields capacity context : Clight.env :=
  PTree.set _context (context, uchar_ptr)
    (PTree.set _capacity (capacity, tulong)
      (PTree.set _fields (fields, field_array)
        (PTree.set _line (line, uchar_ptr) (PTree.empty _)))).

Definition reader_stack_slots line fields capacity context :=
  [id_allocation context 8; id_allocation capacity 8; id_allocation line 8; id_allocation fields 48].

Theorem reader_stack_layout ge line fields capacity context :
  Clight.blocks_of_env ge (reader_stack_env line fields capacity context) =
  List.map stack_range (reader_stack_slots line fields capacity context).
Proof. reflexivity. Qed.

Theorem reader_return_releases_stack (ge : Clight.genv) code ve te k w log pid p f state ids jm stack R result :
  mapping w = None -> fn_return code = tint -> PTree.get _result te = Some (Vint result) ->
  Clight.blocks_of_env ge ve = List.map stack_range stack ->
  Forall (fun a => 0 < id_size a) stack -> (owned stack * R)%logic (m_phi jm) ->
  exists after,
    input_path ge pid
      (replace_input_life w log pid p f state ids (Clight.State code reader_return k ve te (m_dry jm))) []
      (replace_input_life w log pid p f state ids (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after))) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry after) = Mem.nextblock (m_dry jm) /\ R (m_phi after).
Proof.
  intros Map ResultType Result Stack Positive Own.
  destruct (free_owned_stack stack jm R Positive Own) as (after & Free & Ghost & Block & Frame).
  exists after. split; [|auto]. apply InputSilent. apply input_c_steps_replace; [exact Map |].
  unfold reader_return. eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
  eapply ClightLocal.step_return_1 with (v := Vint result).
  - now apply eval_Etempvar.
  - rewrite ResultType. reflexivity.
  - now rewrite Stack.
Qed.

Local Lemma heap_matches_after_stack_free before after ids :
  heap_matches ids before -> ghost_of (m_phi after) = ghost_of (m_phi before) ->
  Mem.nextblock (m_dry after) = Mem.nextblock (m_dry before) -> heap_matches ids after.
Proof.
  intros (Oracle & Live & Distinct) Ghost Blocks. unfold heap_matches. rewrite Ghost.
  split; [exact Oracle |]. split; [|exact Distinct].
  unfold ConfigLibc.live_id_blocks in *. eapply Forall_impl; [|exact Live].
  intros a Good. unfold Mem.valid_block in *. now rewrite Blocks.
Qed.

(* The four local blocks belong to the parser. Once the field strings and
   line buffer have been freed, the actual Clight return drops only those
   blocks and carries the caller's heap token and frame to the continuation. *)
Theorem reader_cleanup_returns (ge : Clight.genv) code te k w log pid p f state jm fb lb cb xb fn
    all slots buffer base keep capv ctxv R result :
  let ve := reader_stack_env lb fb cb xb in
  let cell := fun t v b => data_at Tsh t v (Vptr b Ptrofs.zero) in
  let stack_tail := (cell tulong capv cb * cell uchar_ptr ctxv xb * R)%logic in
  mapping w = None -> fn_return code = tint ->
  Genv.find_symbol ge _free = Some fn -> Genv.find_funct_ptr ge fn = Some free_external ->
  PTree.get _count te = Some (size_word (Zlength all)) -> PTree.get _result te = Some (Vint result) ->
  Zlength (field_slots all slots) = 6 -> Forall (fun a => 0 < id_size a) all -> buffer_extent buffer ->
  heap_matches (((buffer_members buffer ++ base) ++ all) ++ keep) jm ->
  reader_cleanup_frame fb (Vptr lb Ptrofs.zero) all slots buffer base keep stack_tail (m_phi jm) ->
  exists events after,
    input_path ge pid
      (replace_input_life w log pid p f state (((buffer_members buffer ++ base) ++ all) ++ keep) (Clight.State code reader_cleanup k ve te (m_dry jm))) events
      (replace_input_life w log pid p f state (base ++ keep) (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after))) /\
    heap_matches (base ++ keep) after /\ (heap_ids (base ++ keep) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Map Returns Symbol Function Count Result Extent Positive Size Heap Owned.
  set (ve := reader_stack_env lb fb cb xb).
  assert (Fields : PTree.get _fields ve = Some (fb, field_array)) by reflexivity.
  assert (Line : PTree.get _line ve = Some (lb, uchar_ptr)) by reflexivity.
  assert (Shadow : PTree.get _free ve = None) by reflexivity.
  destruct (reader_cleanup_releases_owned ge code ve te k w log pid p f state jm fb lb fn
    all slots buffer base keep _ result Map Fields Line Shadow Symbol Function Count Result Extent Positive Size Heap Owned)
    as (events & cleaned & return_te & Clean & Preserved & CleanHeap & Frame).
  set (stack := reader_stack_slots lb fb cb xb).
  set (caller := (heap_ids (base ++ keep) * R)%logic).
  assert (Stack : (owned stack * caller)%logic (m_phi cleaned)).
  { eapply WritevMemory.use_derives; [|exact Frame].
    unfold stack, caller, reader_stack_slots, owned.
    cbn [List.map fold_right_sepcon allocation_at id_pointer id_size id_block].
    repeat progress (sep_apply data_at_memory_block). cancel.
    unfold allocation_at, id_pointer. cbn [id_size id_block]. apply VST.msl.seplog.derives_refl. }
  assert (StackSize : Forall (fun a => 0 < id_size a) stack).
  { unfold stack, reader_stack_slots. repeat constructor; cbn [id_size]; lia. }
  destruct (reader_return_releases_stack ge code ve return_te k w log pid p f state (base ++ keep) cleaned stack caller result
    Map Returns Preserved (reader_stack_layout ge lb fb cb xb) StackSize Stack)
    as (after & Return & Ghost & Blocks & Caller).
  exists events, after. split.
  - rewrite <- (app_nil_r events). eapply input_path_append; eassumption.
  - split; [eapply heap_matches_after_stack_free; eassumption | exact Caller].
Qed.
