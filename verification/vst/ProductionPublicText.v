From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem juicy_mem_lemmas.
From compcert Require Import AST Clight Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionClosedImages ProductionExecution ProductionReaderImage ScalarImage.
From SemFlow Require ConfigLibc ConfigOwned MainClight ProgramLink TraceCall TraceClight.

Local Open Scope Z_scope.
Local Transparent Mem.loadbytes.

Definition dash_symbol program := Genv.find_symbol (globalenv program)
  (TraceCall.trace_rename TraceClight.___stringlit_1).
Definition input_separation program cfg tasks ep := forall eb eo, ep = Vptr eb eo ->
  cfg <> eb /\ dash_symbol program <> Some eb /\ forall e, In e tasks -> text_block e <> eb.
Definition public_inputs program cfg tasks ep m :=
  input_separation program cfg tasks ep /\
  closed_block (fun a => if in_dec Pos.eq_dec a (map text_block tasks) then true else false) m cfg /\
  (forall d, dash_symbol program = Some d -> forall domain, closed_block domain m d) /\
  (forall e, In e tasks -> forall domain, closed_block domain m (text_block e)).

Lemma closed_bytes d m b n xs : Mem.valid_block m b ->
  (forall z, Mem.perm m b z Cur Readable -> 0 <= z < n) ->
  Mem.loadbytes m b 0 n = Some (map Byte xs) -> closed_block d m b.
Proof.
  intros Valid Extent Load. split; [exact Valid|]. intros z a ofs q i Read Cell.
  pose proof (Extent _ Read) as Range. pose proof (Mem.loadbytes_length _ _ _ _ _ Load) as Length.
  assert (Member : In (Fragment (Vptr a ofs) q i) (map Byte xs)).
  { change (contents_at m (b,z) = Fragment (Vptr a ofs) q i) in Cell.
    rewrite <- Cell. unfold Mem.loadbytes in Load. destruct (Mem.range_perm_dec _ _ _ _ _ _); [|discriminate Load].
    injection Load as Eq. rewrite <- Eq in *. pose proof (nth_getN m b 0 z n ltac:(lia) ltac:(lia)) as Nth.
    rewrite Nth. apply nth_In. rewrite Length. apply Z2Nat.inj_lt; lia. }
  apply in_map_iff in Member as (byte & Eq & _). discriminate Eq.
Qed.

(* A successful duplicate allocates exactly the terminated payload. Even
   bytes outside that payload have the empty-injection property. *)
Theorem duplicate_scalar pr src m a after : ConfigLibc.libc_strdup pr src m (Some a) after ->
  scalar_image after (ConfigOwned.id_block a) /\ scalar_frame m after.
Proof.
  intro Call. inversion Call as [before xs allocated fresh ready String Alloc Write|]; subst.
  destruct (fresh_scalar_image _ _ _ _ _ Alloc) as (New & Preserve).
  assert (Frame : scalar_frame allocated after).
  { eapply bytes_scalar_frame; [exact Write|]. unfold ConfigLibc.terminated_bytes.
    induction (xs ++ [Byte.zero])%list; constructor; [constructor|assumption]. }
  split; [now apply Frame|intros x H; now apply Frame, Preserve].
Qed.

Local Lemma linked_dash : match ProgramLink.linked with
  | Some program => match dash_symbol program with
    | Some b => Genv.find_var_info (Genv.globalenv (loader_program program)) b = Some TraceClight.v___stringlit_1
    | None => False end
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Theorem loaded_dash program globals m cell b :
  ProgramLink.linked = Some program -> Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun a _ => a <> cell /\ Mem.valid_block globals a) globals m ->
  dash_symbol program = Some b ->
  (forall d, closed_block d m b) /\ (forall z, ~ Mem.perm m b z Max Writable) /\
  Mem.loadbytes m b 0 2 = Some [Byte (Byte.repr 45); Byte Byte.zero].
Proof.
  intros Link Loaded Stderr Kept Dash. pose proof linked_dash as Info. rewrite Link, Dash in Info.
  assert (Apart : b <> cell).
  { intro Eq. subst cell. unfold dash_symbol in Dash.
    pose proof (Genv.genv_vars_inj _ _ _ Dash Stderr) as Eq. vm_compute in Eq. discriminate Eq. }
  pose proof (Genv.find_var_info_not_fresh _ _ Loaded Info) as Live.
  destruct (Genv.init_mem_characterization _ _ Info Loaded) as (_ & Bounds & _ & Content).
  assert (Bytes : Mem.loadbytes globals b 0 2 = Some (map Byte [Byte.repr 45; Byte.zero])) by exact (Content eq_refl).
  split.
  - intro d. eapply closed_unchanged; [exact Kept|intro; now split|]. eapply closed_bytes; [exact Live| |exact Bytes].
    intros z Read. exact (proj1 (Bounds z _ _ Read)).
  - split.
    + intros z Write. apply (Mem.unchanged_on_perm _ _ _ Kept _ _ _ _ (conj Apart Live) Live) in Write.
      pose proof (proj2 (Bounds z _ _ Write)) as Order. change (perm_order Readable Writable) in Order. inversion Order.
    + eapply Mem.loadbytes_unchanged_on; [exact Kept|intros; now split|exact Bytes].
Qed.

(* The application only needs the configuration, the logging literal and
   the IDs returned by the parser, including bytes in structure padding. *)
Theorem public_inputs_frame program cfg tasks ep m after :
  public_inputs program cfg tasks ep m -> ProductionConfigImage.image_frame m after ->
  public_inputs program cfg tasks ep after.
Proof.
  intros (Apart & Cfg & Dash & Text) Frame. split; [exact Apart|]. split; [now apply Frame|]. split.
  - intros b Symbol d. apply Frame. exact (Dash b Symbol d).
  - intros e Member d. apply Frame. exact (Text e Member d).
Qed.

Theorem parsed_inputs program globals cell cfg tasks eb eo m after :
  ProgramLink.linked = Some program -> Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun a _ => a <> cell /\ Mem.valid_block globals a) globals m ->
  ~ Mem.valid_block globals cfg -> (forall d, closed_block d m cfg) ->
  cfg <> eb -> ~ Mem.valid_block globals eb -> Mem.valid_block m eb ->
  reader_effect cfg [] [] tasks m after -> public_inputs program cfg tasks (Vptr eb eo) after.
Proof.
  intros Link Loaded Stderr Kept Fresh Cfg Apart Old Live Effect.
  set (extra := {| static_text := fun a => dash_symbol program = Some a; older := fun a => a = eb |}).
  assert (Initial : reader_images cfg [] extra [] m).
  { split; [intros x [[]| ->]; exact Live|]. split; [split; [intro H; inversion H|intros e H; inversion H]|]. split; [exact (Cfg _)|].
    intros x [Dash|Empty]; [|inversion Empty].
    pose proof (proj1 (loaded_dash _ _ _ _ _ Link Loaded Stderr Kept Dash)) as Text.
    split.
    - intro Eq. subst cfg. apply Fresh. pose proof linked_dash as Info. change (dash_symbol program = Some x) in Dash.
      rewrite Link, Dash in Info. eapply Genv.find_var_info_not_fresh; eassumption.
    - split; [intro H; inversion H|exact Text]. }
  destruct (Effect extra Initial) as (_ & [_ Other] & Image & Text). split.
  { intros a ofs Eq. injection Eq as <- _. split; [exact Apart|]. split; [|exact Other].
    intro Dash. apply Old. pose proof linked_dash as Info. rewrite Link, Dash in Info.
    eapply Genv.find_var_info_not_fresh; eassumption. }
  split; [exact Image|]. split.
  - intros b Dash. exact (proj2 (proj2 (Text b (or_introl Dash)))).
  - intros e Member. exact (proj2 (proj2 (Text _ (or_intror (in_map text_block _ e Member))))).
Qed.
