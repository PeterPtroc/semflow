From Coq Require Import Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigReadStart.
From SemFlow Require ConfigLibc ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition strcmp_external : Clight.fundef := Ctypes.External (EF_external "strcmp"%string
  (mksignature [AST.Xptr; AST.Xptr] AST.Xint cc_default)) [uchar_ptr; uchar_ptr] tint cc_default.
Definition strcmp_request p q k memory := Clight.Callstate strcmp_external [p; q] k memory.

Theorem strcmp_external_generated : PTree.get _strcmp (prog_defmap ConfigClight.prog) = Some (Gfun strcmp_external).
Proof. reflexivity. Qed.

(* The application only tests equality. The external relation retains the
   zero/nonzero observation of the VST strcmp_spec and frames all memory. *)
Inductive strcmp_call : Clight.state -> Clight.state -> Prop :=
| CompareStrings m p q k xs ys r :
    ConfigLibc.dry_cstring m p xs -> ConfigLibc.dry_cstring m q ys ->
    (r = Int.zero <-> xs = ys) ->
    strcmp_call (strcmp_request p q k m) (Clight.Returnstate (Vint r) k m).

Definition compare_resources sh1 sh2 p q x y R := (cstring sh1 x p * (cstring sh2 y q * R))%logic.

Local Lemma compare_owned_strings jm sh1 sh2 p q x y R :
  readable_share sh1 -> readable_share sh2 -> compare_resources sh1 sh2 p q x y R (m_phi jm) ->
  ConfigLibc.dry_cstring (m_dry jm) p x /\ ConfigLibc.dry_cstring (m_dry jm) q y.
Proof.
  intros Read1 Read2 Owned. unfold compare_resources in Owned.
  split.
  - eapply ConfigLibc.owned_cstring_load; [exact Read1 | exact Owned].
  - eapply (ConfigLibc.owned_cstring_load jm sh2 q y (cstring sh1 x p * R)%logic); [exact Read2 |].
    rewrite <- sepcon_assoc, (sepcon_comm (cstring sh2 y q)), sepcon_assoc. exact Owned.
Qed.

Theorem strcmp_enabled jm sh1 sh2 p q x y R k :
  readable_share sh1 -> readable_share sh2 -> compare_resources sh1 sh2 p q x y R (m_phi jm) ->
  exists dst, strcmp_call (strcmp_request p q k (m_dry jm)) dst.
Proof.
  intros Read1 Read2 Owned.
  destruct (compare_owned_strings _ _ _ _ _ _ _ _ Read1 Read2 Owned) as (First & Second).
  destruct (ConfigWords.word_eq_dec x y) as [-> | Different].
  - eexists. eapply CompareStrings with (r := Int.zero); [exact First | exact Second | tauto].
  - eexists. eapply CompareStrings with (r := Int.one); [exact First | exact Second |].
    split; [discriminate | contradiction].
Qed.

Theorem strcmp_realizes_contract jm sh1 sh2 p q x y R k dst :
  readable_share sh1 -> readable_share sh2 -> compare_resources sh1 sh2 p q x y R (m_phi jm) ->
  strcmp_call (strcmp_request p q k (m_dry jm)) dst ->
  exists r, (r = Int.zero <-> x = y) /\ dst = Clight.Returnstate (Vint r) k (m_dry jm).
Proof.
  intros Read1 Read2 Owned Compared.
  destruct (compare_owned_strings _ _ _ _ _ _ _ _ Read1 Read2 Owned) as (First & Second).
  inversion Compared as [m pb qb kont xs ys r P Q Reply]; subst.
  assert (xs = x) by (eapply ConfigLibc.dry_cstring_unique; eassumption).
  assert (ys = y) by (eapply ConfigLibc.dry_cstring_unique; eassumption).
  subst. now exists r.
Qed.
