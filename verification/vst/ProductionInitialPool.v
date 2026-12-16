From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionExecution ProductionIntervalPool
  ProductionPoolInitial ProductionPoolPath ProductionQueuePool ProductionRootKernel ProductionSpawn
  ProductionTimedFrame ScalarImage.
From SemFlow Require Input ProductionComposition Protocol SharedInit.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition initial_pool conf records tasks s b sid :=
  attached_backing s b SharedInit.shared_size /\
  semaphore_set (host_of s) = Some (sid, Protocol.permits (Input.input_initial conf records)) /\
  mutex_refines (host_of s) sid None /\
  exists bytes m, mapping (host_of s) = backing b bytes /\
    Z.of_nat (length bytes) = SharedInit.shared_size /\
    import_shared (backing b bytes) m = Some m /\
    queue_view conf tasks b bytes (Input.capacity conf) 0 0 [] /\
    (forall raw synced, import_shared (backing b bytes) raw = Some synced ->
      Mem.load Mbool synced b 784 = Some (Vint Int.zero) /\
      Mem.load Mbool synced b 785 = Some (Vint Int.zero) /\
      Mem.load Mint32 synced b 788 = Some (Vint Int.zero)) /\
    projected_state (fun _ => image_injection (fun x => Pos.eqb x b)) b bytes b m s /\
    (forall f target common, f b = Some (target,0) -> Mem.inject f m common ->
      projected_state (fun _ => f) b bytes target common s).

(* Queue, permits, first trace index and every projection refer to the same
   instant and bytes, even if the child runs before the parent resumes. *)
Theorem origin_initial_pool call conf records tasks s b sid :
  ProductionComposition.valid_invocation call conf records -> pool_origin call conf records s b sid ->
  initial_pool conf records tasks s b sid.
Proof.
  intros Valid (Full & Sem & Lock & bytes & jm & ep & st & Only & Memory & Map & Import & Image & Owned).
  refine (conj Full (conj Sem (conj Lock _))). exists bytes, (m_dry jm).
  destruct Full as (Attached & (old & View & Size) & Rights). rewrite Map in View. injection View as <-.
  refine (conj Map (conj Size (conj Import _))). split.
  - exists (m_dry jm), (m_dry jm). split; [exact Import|].
    exact (initialized_queue _ _ _ _ _ (proj1 (Input.valid_input_bounds _ _ _ Valid)) Owned).
  - split.
    + intros raw synced Sync. destruct (initialized_flags _ _ _ _ Owned) as (A & B & Count).
      change (Z.of_nat (length bytes) = 18328) in Size.
      repeat split; (eapply peer_load; [exact Import|exact Sync|lia|cbn [size_chunk]; lia|eassumption]).
    + assert (Project : forall f target common, f b = Some (target,0) -> Mem.inject f (m_dry jm) common ->
        projected_state (fun _ => f) b bytes target common s).
      { intros f target common Base Inj. refine (conj Attached (conj Map (conj _ _))); [now rewrite Size|].
        intros who p src Found Run. destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found) as [_ ->].
        cbn [life] in Run. injection Run as <-. split; [exact Base|].
        exists (m_dry jm). rewrite Memory. now split. }
      split; [apply Project|exact Project].
      * unfold image_injection. now rewrite Pos.eqb_refl.
      * apply scalar_images_inject. intros a Eq. apply Pos.eqb_eq in Eq. now subst a.
Qed.
