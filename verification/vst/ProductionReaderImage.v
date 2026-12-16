From Coq Require Import Bool List PArith ZArith.
From compcert Require Import Coqlib Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionClosedImages ProductionConfigImage ScalarImage.
From SemFlow Require ConfigLibc ConfigOwned ConfigTask.
Import ListNotations.

Definition text_block e := ConfigOwned.id_block (ConfigTask.entry_location e).
Definition text_domain tasks (a : block) := if in_dec Pos.eq_dec a (map text_block tasks) then true else false.

(* Scratch slots may receive arbitrary pointer stores from getline, strtok_r
   and the reader. A newly copied task string is fresh for all these slots. *)
Record reader_domain := {
  static_text : block -> Prop;
  older : block -> Prop
}.

Definition reader_images (cfg : block) (scratch : list block) (extra : reader_domain) tasks m :=
  (forall x, In x scratch \/ older extra x -> Mem.valid_block m x) /\
  (~ In cfg scratch /\ forall e, In e tasks -> ~ older extra (text_block e)) /\ closed_block (text_domain tasks) m cfg /\
  forall x, static_text extra x \/ In x (map text_block tasks) ->
    x <> cfg /\ ~ In x scratch /\ forall d, closed_block d m x.

Definition reader_transfer cfg tasks next m after := forall scratch extra,
  reader_images cfg scratch extra tasks m -> reader_images cfg scratch extra next after.

Definition reader_effect cfg scratch tasks next m after := forall extra,
  reader_images cfg scratch extra tasks m -> reader_images cfg scratch extra next after.

Definition slot_image slot m after := forall cfg scratch tasks, In slot scratch ->
  reader_effect cfg scratch tasks tasks m after.

Lemma reader_effect_join cfg scratch tasks middle next m mid after :
  reader_effect cfg scratch tasks middle m mid -> reader_effect cfg scratch middle next mid after ->
  reader_effect cfg scratch tasks next m after.
Proof. intros Left Right extra Before. now apply Right, Left. Qed.

Lemma reader_slot_store ch m slot offset v after : Mem.store ch m slot offset v = Some after ->
  slot_image slot m after.
Proof.
  intros Store cfg scratch tasks At extra (Live & Apart & Cfg & Text). split.
  - intros x Member. unfold Mem.valid_block. rewrite (Mem.nextblock_store _ _ _ _ _ _ Store). now apply Live.
  - split; [exact Apart|]. split.
    + eapply image_store; [exact Store|intros ->; exfalso; exact (proj1 Apart At)|exact Cfg].
    + intros x Member. destruct (Text _ Member) as (Other & Away & Image).
      split; [exact Other|]. split; [exact Away|]. intro d.
      eapply image_store; [exact Store|intros ->; contradiction|apply Image].
Qed.

Lemma image_live m after : image_frame m after -> forall x, Mem.valid_block m x -> Mem.valid_block after x.
Proof.
  intros Frame x Live. assert (Closed : closed_block (fun _ => true) m x) by (split; [exact Live|now intros]).
  exact (proj1 (Frame _ _ Closed)).
Qed.

Lemma reader_image_frame cfg tasks m after : image_frame m after -> reader_transfer cfg tasks tasks m after.
Proof.
  intros Frame scratch extra (Live & Apart & Cfg & Text). split.
  - intros. eapply image_live; [exact Frame|now apply Live].
  - split; [exact Apart|]. split; [now apply Frame|]. intros x InText.
    destruct (Text _ InText) as (Other & Away & Image). split; [exact Other|]. split; [exact Away|].
    intro d. now apply Frame.
Qed.

Lemma reader_transfer_join cfg tasks middle next m mid after :
  reader_transfer cfg tasks middle m mid -> reader_transfer cfg middle next mid after ->
  reader_transfer cfg tasks next m after.
Proof. intros Left Right scratch extra Before. now apply Right, Left. Qed.

Definition copied_image m after id :=
  image_frame m after /\ ~ Mem.valid_block m id /\ forall d, closed_block d after id.

Theorem reader_duplicate_image pr src m a after : ConfigLibc.libc_strdup pr src m (Some a) after ->
  copied_image m after (ConfigOwned.id_block a).
Proof.
  intro Call. inversion Call as [before xs allocated fresh ready String Alloc Write|]; subst.
  assert (Frame : image_frame allocated after).
  { eapply image_storebytes; [exact Write|]. unfold ConfigLibc.terminated_bytes.
    induction (xs ++ [Byte.zero])%list; constructor; [constructor|assumption]. }
  split; [eapply image_join; [eapply image_allocate; exact Alloc|exact Frame]|].
  split; [exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc)|]. intro d. apply Frame, scalar_closed_block.
  exact (proj1 (fresh_scalar_image _ _ _ _ _ Alloc)).
Qed.

Theorem reader_image_append cfg tasks e m mid after :
  copied_image m mid (text_block e) -> image_publish cfg (text_block e) mid after ->
  reader_transfer cfg tasks (tasks ++ [e]) m after.
Proof.
  intros (Copy & Fresh & New) Publish scratch extra (Live & Apart & Cfg & Text).
  assert (Away : text_block e <> cfg) by (intro Eq; apply Fresh; rewrite Eq; exact (proj1 Cfg)).
  assert (Outside : ~ In (text_block e) scratch) by (intro At; apply Fresh, Live; now left).
  split.
  - intros x At. assert (Closed : closed_block (fun _ => true) m x) by (split; [now apply Live|now intros]).
    exact (proj1 (Publish (fun _ => true) x (fun _ => eq_refl) (Copy _ _ Closed))).
  - split.
    { split; [exact (proj1 Apart)|]. intros item Member Old.
      apply in_app_iff in Member as [Prior|[<-|[]]].
      - exact (proj2 Apart _ Prior Old).
      - apply Fresh, Live. now right. }
    split.
    + apply Publish.
      * intros _. unfold text_domain. rewrite map_app. destruct (in_dec _ _ _) as [|No]; [reflexivity|].
        exfalso. apply No, in_or_app. right. now left.
      * apply Copy. eapply image_enlarge; [|exact Cfg]. intros a Old. unfold text_domain in *.
        destruct (in_dec Pos.eq_dec a (map text_block tasks)) as [At|]; [|discriminate Old].
        rewrite map_app. destruct (in_dec Pos.eq_dec a (map text_block tasks ++ map text_block [e])) as [|No]; [reflexivity|].
        exfalso. apply No, in_or_app. now left.
    + intros x Member. rewrite map_app, in_app_iff in Member. cbn [map In] in Member.
      destruct (Pos.eq_dec (text_block e) x) as [<-|Other].
      * split; [exact Away|]. split; [exact Outside|]. intro d. apply Publish; [contradiction|apply New].
      * destruct (Text x ltac:(tauto)) as (Diff & NotIn & Image).
        split; [exact Diff|]. split; [exact NotIn|]. intro d. apply Publish; [contradiction|now apply Copy].
Qed.
