From Coq Require Import Lia ZArith.
From SemFlow Require Import ProductionCritical ProductionExecution ProductionRound ProductionRowReceipt.
From SemFlow Require Observation.
Local Open Scope Z_scope.

Definition filing run owner b conf tasks first last event offset amount :=
  exists sid na nb live i xa xb out,
    free_pool conf tasks (at_state run first) b sid na nb live i /\
    section run owner b sid conf tasks first last na nb live i xa xb out (i+amount) /\
    free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+amount) /\
    receipt run b event (S last) (i+offset).

Lemma file_row run owner b conf tasks first last event offset amount sid na nb live i xa xb out :
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  section run owner b sid conf tasks first last na nb live i xa xb out (i+amount) ->
  free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+amount) ->
  receipt run b event (S last) (i+offset) -> filing run owner b conf tasks first last event offset amount.
Proof. intros. exists sid,na,nb,live,i,xa,xb,out. auto. Qed.

Lemma file_first run owner b conf tasks first last event amount sid na nb live i xa xb out :
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  section run owner b sid conf tasks first last na nb live i xa xb out (i+amount) ->
  free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+amount) ->
  receipt run b event (S last) i -> filing run owner b conf tasks first last event 0 amount.
Proof. intros. eapply file_row; [eassumption|eassumption|eassumption|now rewrite Z.add_0_r]. Qed.

Definition filed run owner b conf tasks born event op := exists first last offset amount,
  (born <= first < event /\ event < last)%nat /\ filing run owner b conf tasks first last event offset amount /\
  (offset = 0 /\ amount = 1 \/ amount = 2 /\ match op with
    | Observation.Result _ _ => offset = 0 | Observation.RequestGet => offset = 1 | _ => False end).

Lemma filed_earlier run owner b conf tasks born event op start : (start <= born)%nat ->
  filed run owner b conf tasks born event op -> filed run owner b conf tasks start event op.
Proof. intros Le (first & last & off & total & Time & Row). exists first,last,off,total. split; [lia|exact Row]. Qed.

Lemma filed_one run owner b conf tasks born event op first last :
  (born <= first < event)%nat -> (event < last)%nat -> filing run owner b conf tasks first last event 0 1 ->
  filed run owner b conf tasks born event op.
Proof. intros. exists first,last,0,1. auto. Qed.
