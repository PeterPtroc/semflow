From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProductionClosedImages ProductionExecution
  ProductionMutexInterval ProductionPoolDomain ProductionPrivateSchedule ProductionPutSource ProductionRunningTrace
  ProductionTimedFrame ProductionWorkerDispatch ScalarImage.
From SemFlow Require Export ProductionPublicText.
From SemFlow Require ConfigOwned ConfigTask TraceCall TraceClight.

#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.

(* Only addresses which the worker can publish need common images. Stack
   temporaries and the loader's argv/errno blocks are not included. *)
Definition public_reads program cfg tasks := cfg ::
  (match dash_symbol program with Some d => [d] | None => [] end ++ map id_of tasks).
Definition public_domain program b cfg tasks (a : block) :=
  if in_dec Pos.eq_dec a (b :: public_reads program cfg tasks) then true else false.
Definition public_image program b cfg tasks := image_injection (public_domain program b cfg tasks).
Definition public_pool program b cfg tasks := fun _ : positive => public_image program b cfg tasks.

Lemma public_selected program b cfg tasks a :
  public_domain program b cfg tasks a = true <-> In a (b :: public_reads program cfg tasks).
Proof. unfold public_domain. destruct (in_dec _ _ _); intuition discriminate. Qed.

Lemma public_member program cfg tasks a : In a (public_reads program cfg tasks) <->
  a = cfg \/ dash_symbol program = Some a \/ exists e, In e tasks /\ a = id_of e.
Proof.
  unfold public_reads. cbn [In]. rewrite in_app_iff, in_map_iff.
  assert (Dash : In a (match dash_symbol program with Some d => [d] | None => [] end) <-> dash_symbol program = Some a).
  { destruct (dash_symbol program); cbn [In]; intuition congruence. }
  rewrite Dash. split; intros [E|[D|(e & H & K)]]; try solve [left; congruence | right; left; exact D];
    right; right; exists e; split; auto.
Qed.

Lemma public_backing program b cfg tasks : public_image program b cfg tasks b = Some (b,0).
Proof.
  unfold public_image, image_injection. rewrite (proj2 (public_selected _ _ _ _ _) (or_introl eq_refl)). reflexivity.
Qed.

Lemma public_task program b cfg tasks r : 0 <= r < Zlength tasks ->
  public_image program b cfg tasks (id_of (Znth r tasks)) = Some (id_of (Znth r tasks),0).
Proof.
  intro Index. unfold public_image, image_injection.
  assert (At : public_domain program b cfg tasks (id_of (Znth r tasks)) = true).
  { apply public_selected. right. apply public_member. right. right. exists (Znth r tasks). split; [now apply Znth_In|reflexivity]. }
  now rewrite At.
Qed.

Lemma public_private program b cfg tasks x : x <> b -> x <> cfg -> dash_symbol program <> Some x ->
  (forall e, In e tasks -> id_of e <> x) -> public_image program b cfg tasks x = None.
Proof.
  intros Back Cfg Dash Text. unfold public_image, image_injection. destruct (public_domain _ _ _ _ _) eqn:E; [|reflexivity].
  apply public_selected in E as [Same|Read]; [congruence|]. apply public_member in Read as [Same|[Same|(e & InTask & Same)]];
    try congruence. contradiction (Text _ InTask (eq_sym Same)).
Qed.

Lemma public_pointer program b cfg tasks w a ofs : In a (public_reads program cfg tasks) ->
  running_value (public_pool program b cfg tasks) w (Vptr a ofs) (Vptr a ofs).
Proof. intros Read pid p st At Live. apply image_pointer, public_selected. now right. Qed.

Lemma public_actor program b cfg tasks w i :
  running_value (public_pool program b cfg tasks) w (actor_at cfg i) (actor_at cfg i).
Proof. apply public_pointer. now left. Qed.

Lemma public_text program b cfg tasks w r : let p := ConfigOwned.id_pointer (ConfigTask.entry_location (Znth r tasks)) in
  0 <= r < Zlength tasks -> running_value (public_pool program b cfg tasks) w p p.
Proof.
  intros p Index. apply public_pointer, public_member. right. right. exists (Znth r tasks). split; [now apply Znth_In|reflexivity].
Qed.

Theorem public_initial_inject program b cfg tasks m :
  scalar_image m b -> closed_block (public_domain program b cfg tasks) m cfg ->
  (forall d, dash_symbol program = Some d -> scalar_image m d) ->
  (forall e, In e tasks -> scalar_image m (id_of e)) -> Mem.inject (public_image program b cfg tasks) m m.
Proof.
  intros Back Cfg Dash Text. apply closed_images_inject. intros a Selected.
  apply public_selected in Selected as [<-|Read]; [now apply scalar_closed_block|].
  apply public_member in Read as [->|[D|(e & Member & ->)]]; [exact Cfg| |]; apply scalar_closed_block; auto.
Qed.

Definition public_interval program b cfg tasks run start stop := client_interval program b run start stop /\
  forall t op, (start <= t < stop)%nat -> action_at run t = Some (KernelEvent op) ->
    forall a, In a (public_reads program cfg tasks) -> a <> b -> private_timer program a (runtime (at_state run t)) op.

Theorem public_projection program b cfg tasks run start stop :
  public_interval program b cfg tasks run start stop -> kernel_interval program (public_pool program b cfg tasks) b run start stop.
Proof.
  intros (Client & Read). apply client_projection; [exact Client|]. intros t op Range Event a Image Away.
  apply (Read t op Range Event a); [|exact Away]. unfold public_image, image_injection in Image.
  destruct (public_domain _ _ _ _ _) eqn:Selected; [|contradiction].
  apply public_selected in Selected as [Same|Member]; [congruence|exact Member].
Qed.
