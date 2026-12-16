From Coq Require Import ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessSequential ProductionControl ProductionExecution
  ProductionOrdinary ProductionParent ProductionStartupFrame.
From SemFlow Require ClightLocal ProductionCreateReturn.

Local Transparent mpred Nveric Sveric.

(* Stack release may revoke access. A load still authorized by the caller's
   frame, however, must read the pre-return value in the private block. *)
Local Lemma return_load ge f e k ve te m b bytes result cont out eb pos v :
  eb <> b -> ordinary_view_step ge (State f (Sreturn (Some e)) k ve te m, Some (shared_view b bytes)) E0
    (Returnstate result cont out, Some (shared_view b bytes)) ->
  Mem.load Mint32 out eb pos = Some v -> Mem.load Mint32 m eb pos = Some v.
Proof.
  intros Private Move Load. inversion Move as [a z view view' sync Import Step Export]; subst.
  cbn [with_mem] in Step. cbn [state_mem] in Import. inversion Step; subst.
  match goal with Free : Mem.free_list _ _ = Some out |- _ =>
    pose proof (ProductionCreateReturn.stack_load_before_free _ _ _ _ _ _ _ Free Load) as Before end.
  rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Private)) in Before. exact Before.
Qed.

Lemma private_return_errno program ext pid parent eb eo b base f e k ve te result cont R err :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  let source := at_control pid parent ep b base (State f (Sreturn (Some e)) k ve te) in
  let target := Returnstate result cont in
  eb <> b -> Mem.load Mint32 base eb (Ptrofs.unsigned eo) = Some (Vint err) ->
  private_step program ext pid source (owned_control pid parent ep b base target P) ->
  private_step program ext pid source (fun s => exists jm,
    at_control pid parent ep b (m_dry jm) target s /\ (P * TT)%logic (m_phi jm) /\
    (Mem.valid_block base b -> Mem.valid_block (m_dry jm) b) /\ Mem.loadv Mint32 (m_dry jm) ep = Some (Vint err)).
Proof.
  intros ep P source target Private Load Step s Here.
  destruct (Step s Here) as (p & st & next & Found & Live & Idle & Move & jm & Post & Frame & Valid).
  exists p,st,next. refine (conj Found (conj Live (conj Idle (conj Move _)))).
  exists jm. refine (conj Post (conj Frame (conj Valid _))).
  pose proof (proj2 (Mem.load_valid_access _ _ _ _ _ Load)) as Align.
  unfold P in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
  destruct (Mem.valid_access_load _ _ _ _ (Mem.valid_access_implies _ _ _ _ Writable Readable
    (errno_bytes_access _ _ _ _ Align Frame) ltac:(constructor))) as (value & Read).
  destruct Here as (old & bytes & archived & At & _ & Map & _ & Import).
  destruct Post as (new & current & out & End & _ & _ & _ & After).
  rewrite At in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
  rewrite ordinary_resume_process in End. injection End as Eq. subst next. rewrite Map in Move.
  pose proof (return_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Private Move
    (eq_trans (Mem.load_storebytes_other _ _ _ _ _ After Mint32 eb _ (or_introl Private)) Read)) as Before.
  rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Private)), Load in Before.
  injection Before as <-. exact Read.
Qed.
