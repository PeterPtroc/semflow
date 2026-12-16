From Coq Require Import Lia List Strings.String ZArith.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessDiagnostics ProductionExecution ProductionDiagnostics MainClight
  ProductionSingleRoot ProductionMainOutput ProductionMainLiterals ProductionLiteralSchedule ProductionReportSites
  ProductionOutputMemory ProductionStatChoice.
From SemFlow Require ProgramLink ConfigWords MainMmap ProductionOutputGuard ProductionOutputFile.
Local Notation linux := linux_integration.
Local Notation code := ProductionOutputGuard.output_code.

Lemma reported_prefix {writer} program call run ep n j k m : (n <= j)%nat ->
  single_root_resources (at_state run n) (at_state run j) -> reported_with writer program call run ep j k m ->
  reported_with writer program call run ep n k m.
Proof.
  intros Before Frame (q & ret & after & Later & Root & F & Rest). exists q,ret,after.
  split; [lia|]. exact (conj Root (conj (join_report_frame _ _ _ (ordinary_report_frame _ _ Frame) F) Rest)).
Qed.

Theorem fair_error_site {writer} points program call run ep f le te k m n id len label :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  single_root_with_writer output_phase_ledger writer call ep (State f (error_site id len) k le te m) (at_state run n) -> output_diagnostics program run ep m ->
  PTree.get _perror le = None -> PTree.get (MainMmap.main_rename id) le = None -> In (id, ConfigWords.bytes label) main_texts ->
  reported_with writer program call run ep n (Kcall None f le te k) m.
Proof.
  intros Link Exec Fair At Diag Local Var Listed.
  destruct (main_literal _ _ _ _ _ Link (proj1 Diag) Listed) as (Symbol & Text & _).
  pose proof (perror_site_steps program f le te k m id len Link Local Var Symbol) as Steps.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps n At) as (j & Later & Root & Frame).
  exact (reported_prefix _ _ _ _ _ _ _ _ Later Frame (fair_output_perror _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root Diag Text)).
Qed.

Lemma fair_guard_print points program call run ep slot fd te k m n temp id len msg :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_root call ep (State code (print_site temp id len) (output_after_stat k) (output_env slot) te m) (at_state run n) ->
  output_diagnostics program run ep m -> input_stream (libc (at_state run n)) = None ->
  PTree.get _fd te = Some (Vint fd) -> _fd <> temp -> PTree.get (MainMmap.main_rename id) (output_env slot) = None ->
  In (id,literal_bytes msg) main_texts ->
  exists regs, PTree.get _fd regs = Some (Vint fd) /\ reported program call run ep n (report_k slot regs k) m.
Proof.
  intros Link Exec Fair At Diag Closed Fd Apart Var Listed.
  destruct (main_literal _ _ _ _ _ Link (proj1 Diag) Listed) as (Symbol & Text & _).
  destruct (active_output_stream _ _ _ _ _ _ _ Exec At Diag) as (cell & stream & log & Stderr & Load & Valid & Log & Owner & Ptr).
  pose proof (print_site_steps program code (output_env slot) te (output_after_stat k) m temp id len cell stream
    Link eq_refl eq_refl Var Symbol Stderr Load) as Steps.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps n At) as (j & Later & Root & Frame).
  pose proof (proj1 (proj2 (proj2 Frame))) as Lib.
  exists (PTree.set temp (Vptr stream Ptrofs.zero) te). split; [now rewrite PTree.gso|].
  eapply (@reported_prefix None); [exact Later|exact Frame|].
  eapply (fair_literal_print _ _ _ _ _ _ _ _ _ msg _ Link Exec Fair Root); [now rewrite Lib|exact Diag| |exact Valid|exact Text].
  exists log. rewrite Lib. exact (conj Log (conj Owner Ptr)).
Qed.

Theorem fair_guard_report points program call run ep slot fd k m n target :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  dispatch_at call run ep k slot fd m n target -> guard_failure target ->
  output_diagnostics program run ep m -> input_stream (libc (at_state run n)) = None ->
  exists regs, PTree.get _fd regs = Some (Vint fd) /\ reported program call run ep n (report_k slot regs k) m.
Proof.
  intros Link Exec Fair (te & At & Fd) [-> | [-> | ->]] Diag Closed.
  - exists te. split; [exact Fd|]. exact (fair_error_site _ _ _ _ _ _ _ _ _ _ _ ___stringlit_7 12 "stat output"%string
      Link Exec Fair At Diag eq_refl eq_refl ltac:(do 3 right; left; reflexivity)).
  - exact (fair_guard_print _ _ _ _ _ _ _ _ _ _ _ _t'12 ___stringlit_6 31 OutputNotRegular Link Exec Fair At Diag Closed
      Fd ltac:(discriminate) eq_refl ltac:(do 2 right; left; reflexivity)).
  - exact (fair_guard_print _ _ _ _ _ _ _ _ _ _ _ _t'7 ___stringlit_5 41 InputOutputAlias Link Exec Fair At Diag Closed
      Fd ltac:(discriminate) eq_refl ltac:(right; left; reflexivity)).
Qed.
