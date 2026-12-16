From Coq Require Import Lia PArith.
From VST.floyd Require Import proofauto.
From SemFlow Require ProcessCore MainSpawnLoop.

Local Open Scope Z_scope.

Definition empty_pid : val := Vint Int.zero.
Definition pid_entry (pid : option positive) : val :=
  match pid with Some child => ProcessCore.pid_result child | None => empty_pid end.
Definition pid_cells slots := map pid_entry slots ++ repeat empty_pid (32 - length slots).

Fixpoint outstanding (slots : list (option positive)) : list positive :=
  match slots with
  | Some child :: tail => child :: outstanding tail
  | None :: tail => outstanding tail
  | [] => []
  end.

Lemma outstanding_iff slots child : In child (outstanding slots) <-> In (Some child) slots.
Proof.
  induction slots as [|[head|] tail IH]; cbn; rewrite ?IH; intuition congruence.
Qed.

Lemma spawn_fills_pid_table children :
  pid_cells (map Some children) = MainSpawnLoop.spawned_pid_table children /\
  outstanding (map Some children) = children.
Proof.
  split.
  - unfold pid_cells, MainSpawnLoop.spawned_pid_table. now rewrite length_map, map_map.
  - induction children; cbn; congruence.
Qed.

Lemma pid_cells_extent slots : Zlength slots <= 32 -> Zlength (pid_cells slots) = 32.
Proof.
  unfold pid_cells. rewrite !Zlength_correct, app_length, length_map, repeat_length. lia.
Qed.

Lemma pid_cell_at slots i : 0 <= i < Zlength slots ->
  Znth i (pid_cells slots) = pid_entry (Znth i slots).
Proof.
  intro Range. unfold pid_cells. rewrite app_Znth1, Znth_map; now rewrite ?Zlength_map.
Qed.

Local Definition pid_number (v : val) := match v with Vint word => Int.unsigned word | _ => 0 end.

Local Lemma pid_number_of child : Z.pos child <= Int.max_signed ->
  pid_number (ProcessCore.pid_result child) = Z.pos child.
Proof.
  intro Fit. change (Int.unsigned (Int.repr (Z.pos child)) = Z.pos child).
  apply Int.unsigned_repr. pose proof (Pos2Z.is_pos child). pose proof Int.max_signed_unsigned. lia.
Qed.

Local Lemma pid_entry_matches slots child entry :
  Z.pos child <= Int.max_signed ->
  Forall (fun pid => forall x, pid = Some x -> Z.pos x <= Int.max_signed) slots ->
  In entry slots ->
  pid_entry entry = ProcessCore.pid_result child -> entry = Some child.
Proof.
  intros Bound SlotBounds Member Equal.
  pose proof (f_equal pid_number Equal) as Number. rewrite pid_number_of in Number by exact Bound.
  destruct entry as [x |].
  - change (pid_number (ProcessCore.pid_result x) = Z.pos child) in Number.
    rewrite pid_number_of in Number.
    + exact (f_equal (@Some positive) (Pos2Z.inj _ _ Number)).
    + rewrite Forall_forall in SlotBounds. eapply SlotBounds; [exact Member | reflexivity].
  - change (0 = Z.pos child) in Number. discriminate.
Qed.

Local Lemma outstanding_unique slots child i j :
  NoDup (outstanding slots) ->
  0 <= i < Zlength slots -> 0 <= j < Zlength slots ->
  Znth i slots = Some child -> Znth j slots = Some child -> i = j.
Proof.
  revert i j. induction slots as [|entry tail IH]; intros i j Distinct I J AtI AtJ;
    [rewrite Zlength_nil in *; lia |].
  rewrite Zlength_cons in I, J.
  assert (TailDistinct : NoDup (outstanding tail)) by
    (destruct entry as [head |]; cbn in Distinct; [now inversion Distinct | exact Distinct]).
  destruct (Z.eq_dec i 0) as [-> | PosI], (Z.eq_dec j 0) as [-> | PosJ]; auto.
  - rewrite Znth_0_cons in AtI. subst entry. inversion Distinct as [|? ? NotIn _]; subst.
    exfalso. apply NotIn. apply outstanding_iff.
    rewrite Znth_pos_cons in AtJ by lia.
    rewrite <- AtJ. apply Znth_In. lia.
  - rewrite Znth_0_cons in AtJ. subst entry. inversion Distinct as [|? ? NotIn _]; subst.
    exfalso. apply NotIn. apply outstanding_iff. rewrite Znth_pos_cons in AtI by lia.
    rewrite <- AtI. apply Znth_In. lia.
  - rewrite Znth_pos_cons in AtI, AtJ by lia.
    assert (i - 1 = j - 1) by (eapply IH; try eassumption; lia). lia.
Qed.

(* The PID is inherited from the fork table and selects one stable actor index. *)
Theorem outstanding_pid_lookup slots child :
  NoDup (outstanding slots) ->
  Forall (fun pid => forall x, pid = Some x -> Z.pos x <= Int.max_signed) slots ->
  In child (outstanding slots) ->
  exists i, 0 <= i < Zlength slots /\ Znth i slots = Some child /\
    Znth i (pid_cells slots) = ProcessCore.pid_result child /\
    forall j, 0 <= j < Zlength slots -> j <> i ->
      Znth j (pid_cells slots) <> ProcessCore.pid_result child.
Proof.
  intros Unique Fits Member. apply outstanding_iff in Member.
  destruct (In_Znth _ _ Member) as (i & Range & Entry). exists i. split; [exact Range |]. split; [exact Entry |]. split.
  - rewrite pid_cell_at, Entry by exact Range. reflexivity.
  - intros j J Other. rewrite pid_cell_at by exact J. intro Match.
    apply Other. eapply outstanding_unique with (child := child); try eassumption.
    eapply pid_entry_matches; try eassumption.
    + rewrite Forall_forall in Fits. eapply Fits; [exact Member | reflexivity].
    + now apply Znth_In.
Qed.

Local Lemma clear_slot_removes_outstanding slots i child :
  0 <= i < Zlength slots -> Znth i slots = Some child -> NoDup (outstanding slots) ->
  outstanding (upd_Znth i slots None) = remove Pos.eq_dec child (outstanding slots).
Proof.
  revert i. induction slots as [|slot tail IH]; intros i Range Entry Unique;
    [rewrite Zlength_nil in Range; lia |].
  rewrite Zlength_cons in Range. destruct (Z.eq_dec i 0) as [-> | Positive].
  - rewrite Znth_0_cons in Entry. subst slot. rewrite upd_Znth0. cbn.
    destruct (Pos.eq_dec child child) as [_ | Impossible]; [|contradiction].
    symmetry. apply notin_remove. now inversion Unique.
  - rewrite Znth_pos_cons in Entry by lia. rewrite upd_Znth_cons by lia.
    destruct slot as [head |]; cbn in *.
    + inversion Unique as [|? ? Away Tail]; subst.
      destruct (Pos.eq_dec child head) as [-> | Other].
      * exfalso. apply Away, outstanding_iff. rewrite <- Entry. apply Znth_In. lia.
      * f_equal. eapply IH; [lia | exact Entry | exact Tail].
    + eapply IH; [lia | exact Entry | exact Unique].
Qed.

Theorem clear_pid_cell slots i child :
  0 <= i < Zlength slots -> Znth i slots = Some child -> NoDup (outstanding slots) ->
  upd_Znth i (pid_cells slots) empty_pid = pid_cells (upd_Znth i slots None) /\
  outstanding (upd_Znth i slots None) = remove Pos.eq_dec child (outstanding slots).
Proof.
  intros Range Entry Unique. split; [|now apply clear_slot_removes_outstanding].
  unfold pid_cells. rewrite upd_Znth_app1 by now rewrite Zlength_map.
  rewrite <- (upd_Znth_map pid_entry i slots None).
  assert (Len : length (upd_Znth i slots None) = length slots).
  { apply Nat2Z.inj. now rewrite <- !Zlength_correct, upd_Znth_Zlength. }
  now rewrite Len.
Qed.
