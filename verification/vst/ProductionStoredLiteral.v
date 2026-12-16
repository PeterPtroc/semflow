From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Globalenvs Integers Memdata Memory Values.
From SemFlow Require Import ProductionExecution ProductionReaderLiterals ProductionTraceStorage.
From SemFlow Require ConfigLibc.
Local Open Scope Z_scope.

Theorem stored_literal p ep m id xs : trace_image p ep m -> In id trace_ids ->
  ProductionReaderLiterals.reader_literal_initialized p (id,xs) = true ->
  Genv.find_symbol (globalenv p) id = Some (reader_literal_block p id) /\
  ConfigLibc.dry_cstring m (Vptr (reader_literal_block p id) Ptrofs.zero) xs.
Proof.
  intros ([globals Loaded] & Image) Listed Check.
  destruct (Image _ Listed) as (Symbol & _ & _ & Keep).
  split; [exact Symbol|]. unfold ProductionReaderLiterals.reader_literal_initialized in Check. rewrite Symbol in Check.
  unfold trace_size,trace_info in Keep.
  destruct (Genv.find_var_info (Genv.globalenv (loader_program p)) (reader_literal_block p id))
    as [v|] eqn:Info; [|discriminate Check].
  repeat rewrite andb_true_iff in Check.
  destruct Check as (((((Plain & Size) & Content) & Bounds) & Nonzero) & _).
  apply negb_true_iff in Plain, Nonzero. apply Z.eqb_eq in Size. apply Z.ltb_lt in Bounds.
  unfold ProductionReaderLiterals.literal_bytes_match in Content. destruct list_eq_dec as [Eq|]; [|discriminate Content].
  pose proof (proj2 (proj2 (proj2 (Genv.init_mem_characterization _ _ Info Loaded))) Plain) as Init.
  specialize (Keep _ Loaded _ Init). rewrite Size,Eq in Keep.
  unfold ConfigLibc.dry_cstring. rewrite Ptrofs.unsigned_zero. split; [|exact (conj Bounds Keep)].
  intro Bad. pose proof (proj2 (existsb_exists _ _) ltac:(exists Byte.zero; split;
      [exact Bad|apply Byte.eq_true])) as Found. congruence.
Qed.

