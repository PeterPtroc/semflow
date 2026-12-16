From Coq Require Import Lia List PArith.
From compcert Require Import Clight Maps Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionAfterChildren ProductionCFrame
  ProductionCollectLoop ProductionControl ProductionExecution ProductionFairCollection ProductionOrdinary.
From SemFlow Require ClightLocal ProductionCollectFinish.

(* Even if the root is not selected again before the final collection
   boundary, its next sequence step needs no particular shared bytes. *)
Lemma collection_replay program call run conf records c start finish n sid actors tasks ids order final last mark release :
  collected program call run conf records c start finish n sid actors tasks ids order final last mark release ->
  can_replay (at_state run last) (root_pid call).
Proof.
  intros [Path _ [_ Empty] _ _ _ _ _] prog ext before Link Context.
  pose proof (collection_final _ _ _ _ _ _ _ _ _ _ _ _ _ Path) as Boundary.
  unfold collect_boundary in Boundary. rewrite Empty in Boundary.
  destruct Boundary as (_ & te & jm & old & _ & _ & _ & At).
  unfold collector_at in At.
  pose proof (ProductionCFrame.replay_control _ _ _ _ _ _ _ _ At Context) as Ready.
  destruct (pure_step_contract prog ext _ _ _ _ _ _ (ProductionCollectFinish.mark_at c te)
    ltac:(split; [intro m; eapply ClightLocal.step_seq|split; intro; split; reflexivity]) before Ready)
    as (p & source & next & view & Found & Live & Idle & Move & _).
  eexists _,_. split; [|exact (ordinary_view_enables_production _ ext _ _ _ _ _ _ Link Found Live Idle Move)].
  reflexivity.
Qed.
