From Coq Require Import List ZArith Strings.String.
From ITree Require Import ITree ITreeFacts.
From compcert Require Import Integers Values Clight Ctypes.
From SemFlow Require Import ProcessCore ProcessWritev.

Variant WritevEvent : Type -> Type :=
| RequestWritev : list (list byte) -> WritevEvent writev_outcome.

Definition output_after (vectors : list (list byte)) out result :=
  match result with
  | Transferred n => out ++ firstn n (List.concat vectors)
  | WritevInterrupted | WritevFailed _ => out
  end.

Definition writev_tree vectors out : itree WritevEvent (list byte) :=
  ITree.bind (ITree.trigger (RequestWritev vectors))
    (fun outcome => Ret (output_after vectors out outcome)).

Theorem writev_tree_request vectors out :
  eutt eq (writev_tree vectors out)
    (Vis (RequestWritev vectors) (fun outcome => Ret (output_after vectors out outcome))).
Proof. unfold writev_tree. rewrite bind_trigger. reflexivity. Qed.

(* The regular-file transition supplies the response and connects the tree
   to the bytes from CompCert memory. *)
Theorem writev_tree_continues pr fd out sg args ret cc b ofs count k m result returned out' :
  regular_file_writev pr fd out
    (syscall "writev"%string sg args ret cc (Vint fd :: Vptr b ofs :: Vint count :: nil) k m)
    result returned out' ->
  exists vectors,
    read_write_vectors m b (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some vectors /\
    eutt eq (Ret (output_after vectors out result) : itree WritevEvent (list byte)) (Ret out').
Proof.
  intro Call. inversion Call; subst.
  eexists; split; [eassumption |].
  match goal with H : transfer _ _ _ _ _ _ _ _ |- _ => destruct H end;
    apply eqit_Ret; reflexivity.
Qed.
