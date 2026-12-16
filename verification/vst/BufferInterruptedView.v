From Coq Require Import List ZArith Lia.
From compcert Require Import AST Ctypes Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferCheckExecution BufferInterruptedGet ProcessCore.
From SemFlow Require MainMmap MmapGuard ProcessPublication ProgramLink.

Local Open Scope Z_scope.

Local Lemma imported_counter cut fresh b len bytes ofs value :
  Mem.loadbytes cut b 0 len = Some bytes -> Mem.loadbytes fresh b 0 len = Some bytes ->
  0 <= ofs -> ofs + 4 <= len ->
  Mem.load Mint32 cut b ofs = Some value -> Mem.load Mint32 fresh b ofs = Some value.
Proof.
  intros Read Current Start Bound Load.
  pose proof (ProcessPublication.same_mapped_subrange _ _ _ _ _ ofs 4 Read Current Start ltac:(lia) Bound) as Same.
  destruct (Mem.load_loadbytes _ _ _ _ _ Load) as (data & Word & Decode).
  change (size_chunk Mint32) with 4 in Word. rewrite Word in Same. rewrite Decode.
  apply Mem.loadbytes_load; [symmetry; exact Same|].
  exact (proj2 (Mem.load_valid_access _ _ _ _ _ Load)).
Qed.

(* The next process may have stale private bytes. Only the backing
   exported at the cut and a writable mapping of the same size are
   needed. No validity assumption is made on any copied slot. *)
Theorem imported_interrupted_shift_exits program w pid p b raw k f args
    m marked cut cap na nb (lane : bool) previous :
  ProgramLink.linked = Some program -> buffer_attempt b f args ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Internal f) args k raw) ->
  buffer_words m b cap na nb ->
  Mem.store Mint32 m b (if lane then 8 else 4) (Vint (Int.repr 32)) = Some marked ->
  slot_stores b marked cut ->
  12 <= Z.of_nat (length previous) ->
  export_shared (Some (shared_view b previous)) cut = Some (mapping w) ->
  Mem.range_perm raw b 0 (Z.of_nat (length previous)) Cur Writable ->
  exists before,
    MainMmap.linux_c_steps (globalenv program) pid w before /\
    schedule MmapGuard.linux_step (globalenv program) before pid (Exited Int.one)
      (update_life (exit_semantics w pid) pid p (Zombie (Int.repr 256))).
Proof.
  intros Link Attempt Found Live Words Store Prefix Size Export Perm.
  destruct (interrupted_shift_marker _ _ _ _ _ _ _ _ Words Store Prefix) as (A & B & Marker).
  cbn [export_shared shared_block shared_bytes] in Export.
  destruct (Mem.loadbytes cut b 0 (Z.of_nat (length previous))) as [bytes|] eqn:Read;
    [|discriminate Export].
  injection Export as Map.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Read) as Len. rewrite Nat2Z.id in Len.
  assert (W : Mem.range_perm raw b 0 (0 + Z.of_nat (length bytes)) Cur Writable)
    by (rewrite Len, Z.add_0_l; exact Perm).
  destruct (Mem.range_perm_storebytes _ _ _ bytes W) as (fresh & Import).
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Import) as Current. rewrite Len in Current.
  eapply marked_check_exits with (m := fresh) (na := if lane then na else 32) (nb := if lane then 32 else nb);
    [exact Link|exact Attempt|exact Found|exact Live|rewrite <- Map; exact Import|].
  split; [eapply imported_counter; [exact Read|exact Current|lia|lia|exact A]|].
  split; [eapply imported_counter; [exact Read|exact Current|lia|lia|exact B]|exact Marker].
Qed.
