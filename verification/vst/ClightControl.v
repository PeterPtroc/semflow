From Coq Require Import Relation_Operators.
From compcert Require Import Clight Memory.
From SemFlow Require Import ProcessCore.
From SemFlow Require ClightLocal ProcessLinuxFile.

(* Pure control code can be resumed with a different shared image on
   every step. Its private environment and continuation are unchanged by
   changing the memory parameter. *)
Definition control := mem -> Clight.state.
Definition memory_parametric (c : control) := forall m,
  state_mem (c m) = m /\ forall m', with_mem (c m) m' = c m'.
Definition control_step ge (s t : control) :=
  (forall m, ClightLocal.ordinary_step ge (s m) (t m)) /\ memory_parametric s /\ memory_parametric t.
Definition control_path ge := clos_refl_trans_1n control (control_step ge).

Definition guarded_step ge (P : mem -> Prop) (s t : control) :=
  (forall m, P m -> ClightLocal.ordinary_step ge (s m) (t m)) /\ memory_parametric s /\ memory_parametric t.
Definition guarded_path ge P := clos_refl_trans_1n control (guarded_step ge P).

Lemma control_path_guard ge P s t : control_path ge s t -> guarded_path ge P s t.
Proof.
  induction 1 as [s|s mid t (Step & Source & Target) Tail IH]; [constructor|].
  eapply rt1n_trans; [|exact IH]. split; [intros; apply Step|now split].
Qed.

Lemma guarded_path_at ge P s t m :
  guarded_path ge P s t -> P m -> ProcessLinuxFile.unchanged_c_steps ge (s m) (t m).
Proof.
  intros Path Holds. induction Path as [s|s mid t (Step & Source & Target) Tail IH]; [constructor|].
  eapply rt1n_trans; [|exact IH]. split; [now apply Step|].
  now rewrite (proj1 (Source m)), (proj1 (Target m)).
Qed.

Theorem control_path_at ge s t m :
  control_path ge s t -> ProcessLinuxFile.unchanged_c_steps ge (s m) (t m).
Proof.
  intro Path. exact (guarded_path_at _ (fun _ => True) _ _ _ (control_path_guard _ _ _ _ Path) I).
Qed.

Ltac next_control transition :=
  eapply Relation_Operators.rt1n_trans;
    [split; [let m := fresh "memory" in intro m; transition | split; intro; split; reflexivity] |].

Ltac next_guarded transition :=
  eapply Relation_Operators.rt1n_trans;
    [split; [let m := fresh "memory" in let h := fresh "guard" in intros m h; transition
             | split; intro; split; reflexivity] |].
