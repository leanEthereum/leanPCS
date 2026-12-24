module

public import Security.Recursion
public import PcsUse

/-!
# π2 in the recursion: the traced experiment and the event π2's soundness bounds

`Security.Recursion.experiment` returns the frame, the calls of the setups and the adversary, and the verdict; the
setups and what the frame check read are not in it. The traced experiment (`experimentT`) is the same computation
returning, besides, the setups and what the check read from the permutation (`Reads`): π2's verifier's reduction
(`Security.Recursion.reduceOf`) and the openings' verdicts. The verdict is a function of those and the frame
(`verdict`; `accepts_eq`), so the experiment's events are the traced experiment's (`Pr_experiment`).

**π2's part** (`Pi2Good`): π1's recorded graph at π1's setup commitment, run at π1's contract IV on the frame's public
input and on the stream π2's extractor reads from `W`'s extracted words, returns three claims whose `h40` hashes are
those π2's stream carries. **π2 fails** (`Pi2Fails`): the frame is accepted with π2's own claims the last ones
declared, and π2's part does not hold; π2's soundness bounds it by `pi2Bound`.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics
open Security.Recursion

/-! ## The frame check: what it reads, then its verdict -/

/-- **What the frame check reads from the permutation**: π2's verifier's reduction (none where it rejects), and,
where the contract's statement is the frame's, the openings' verdicts. -/
structure Reads where
  reduced : Option Spec.Pi2.Reduced
  verdicts : Option (List Bool)

/-- **The frame check, traced** (`Security.Recursion.accepts`): the same calls, returning what they read. -/
def acceptsT (deployment : Spec.Recursion.Deployment) (setup : Setup) (attempt : Security.Frame.Attempt) :
    Rpm.Comp (Option Reads) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some statement => do
    match ← reduceOf deployment setup input with
    | none => pure (some ⟨none, none⟩)
    | some reduced =>
      if statementOf (instanceAt deployment setup) reduced = statement then do
        let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
          LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
        pure (some ⟨some reduced, some verdicts⟩)
      else pure (some ⟨some reduced, none⟩)
  | _, _ => pure none

/-- **The block's verdict** (`Spec.Frame.blockProvesWith` at Keccak-f[1600]) on the openings and their verdicts. -/
def blockOk (statement : Bytes) (openings : List (Bytes × Bytes)) (verdicts : List Bool) : Bool :=
  decide (1 ≤ (openings.map Prod.fst).length) &&
    decide ((openings.map Prod.fst).length ≤ Spec.Frame.maxPcsClaimsPerStatement) &&
    (openings.map Prod.fst).all Spec.Frame.wellFormed && verdicts.all id &&
    Spec.Frame.pcsStatement (openings.map Prod.fst) == statement

/-- **The frame's verdict** from what the check read. -/
def verdict (deployment : Spec.Recursion.Deployment) (setup : Setup) (attempt : Security.Frame.Attempt) :
    Option Reads → Bool
  | some ⟨some reduced, some verdicts⟩ =>
    match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
    | some _, some statement =>
      decide (statementOf (instanceAt deployment setup) reduced = statement) &&
        blockOk statement attempt.openings verdicts
    | _, _ => false
  | _ => false

/-- **The frame check is the traced check, then the verdict.** -/
theorem accepts_eq (deployment : Spec.Recursion.Deployment) (setup : Setup) (attempt : Security.Frame.Attempt) :
    accepts deployment setup attempt = verdict deployment setup attempt <$> acceptsT deployment setup attempt := by
  unfold accepts Security.Frame.frameAccepts acceptsT
  cases h1 : Spec.Frame.piopInput attempt.data with
  | none => simp only [map_pure, verdict]
  | some input =>
    cases h2 : Spec.Frame.statement attempt.data with
    | none => simp only [map_pure, verdict]
    | some statement =>
      simp only
      unfold piop
      simp only [bind_map_left, map_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | reduced
      · simp only [Option.map_none, map_pure, verdict]
      · simp only [Option.map_some]
        by_cases hr : statementOf (instanceAt deployment setup) reduced = statement
        · simp only [hr, ↓reduceIte, Spec.Frame.blockProvesWith, Security.Frame.concretePcsStatement, map_bind,
            map_pure, pure_bind, verdict, h1, h2, decide_true, Bool.true_and, blockOk]
        · simp only [hr, ↓reduceIte, map_pure, verdict]

/-! ## The traced experiment -/

/-- **A traced outcome**: the setups, the frame, the calls of the setups and the adversary, what the check read. -/
structure TraceOutcome where
  setup : Option Setup
  attempt : Security.Frame.Attempt
  log : Rpm.Log
  reads : Option Reads

/-- The traced outcome's verdict. -/
def TraceOutcome.accepted (deployment : Spec.Recursion.Deployment) (o : TraceOutcome) : Bool :=
  match o.setup with
  | some setup => verdict deployment setup o.attempt o.reads
  | none => false

/-- The experiment's outcome of a traced outcome. -/
def TraceOutcome.outcome (deployment : Spec.Recursion.Deployment) (o : TraceOutcome) : Outcome :=
  ⟨o.attempt, o.log, o.accepted deployment, o.setup.getD default⟩

/-- The frame's declared claims. -/
def TraceOutcome.declared (o : TraceOutcome) : List Bytes := o.attempt.openings.map Prod.fst

/-- π2's verifier's reduction, where it was run and accepted. -/
def TraceOutcome.reduced (o : TraceOutcome) : Option Spec.Pi2.Reduced := o.reads.bind (·.reduced)

/-- **The traced knowledge-soundness experiment**: `Security.Recursion.experiment`, the frame checked by `acceptsT`. -/
def experimentT (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Rpm.Comp TraceOutcome := do
  match ← Security.Recursion.setup deployment program with
  | none => return ⟨none, default, [], none⟩
  | some setup =>
    let (attempt, log) ← Security.Frame.recorded (adversary setup)
    let reads ← acceptsT deployment setup attempt
    return ⟨some setup, attempt, setup.log ++ log, reads⟩

/-- **The experiment is the traced experiment, read by `TraceOutcome.outcome`.** -/
theorem experiment_eq (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) :
    experiment deployment program adversary =
      TraceOutcome.outcome deployment <$> experimentT deployment program adversary := by
  unfold experiment experimentT
  simp only [map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | setup
  · simp only [map_pure]
    rfl
  · simp only [map_bind, map_pure]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    rw [accepts_eq, bind_map_left]
    rfl

/-- The probability of `p` after mapping by `f` is that of `p ∘ f`. -/
theorem Pr_map {α β : Type} (f : α → β) (c : Rpm.Coins α) (p : β → Prop) :
    Rpm.Pr (f <$> c) p = Rpm.Pr c fun a ↦ p (f a) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun r ↦ f <$> k r) p = _
    rw [Rpm.Pr_query, Rpm.Pr_query]
    simp only [ih]

/-- `run` commutes with `map`. -/
theorem run_map {α β : Type} (f : α → β) (g : Rpm.Comp α) : Rpm.run (f <$> g) = f <$> Rpm.run g := by
  unfold Rpm.run
  rw [Rpm.Free.interp_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- **An event of the experiment is the traced experiment's.** -/
theorem Pr_experiment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) (p : Outcome → Prop) :
    Rpm.Pr (Rpm.run (experiment deployment program adversary)) p =
      Rpm.Pr (Rpm.run (experimentT deployment program adversary)) fun o ↦ p (o.outcome deployment) := by
  rw [experiment_eq, run_map, Pr_map]

/-! ## π2's part, and π2 failing -/

/-- **π2's part holds**: π1's recorded graph at π1's setup commitment (what π2's circuit is compiled from), run at
π1's contract IV on the frame's public input and the stream π2's extractor reads, returns three claims, whose `h40`
hashes are those π2's verifier read from the stream. -/
def Pi2Good (cells : StreamCells) (pcsExtractor : LeanPcs.CommitmentExtractor)
    (deployment : Spec.Recursion.Deployment) (o : TraceOutcome) : Prop :=
  ∃ setup reduced claims, o.setup = some setup ∧ o.reduced = some reduced ∧
    (Spec.Pi1.record deployment.pi1Shape setup.pi1).run
        (Spec.Pi1.contractIv deployment.pi1Shape programIv setup.pi1) (publicInputOf o.attempt.data)
        (pi2Extractor cells pcsExtractor deployment setup o.attempt o.log) = some claims ∧
      claims.length = 3 ∧ reduced.hashes = claims.map Spec.Frame.claimHash

/-- **π2 fails**: the frame is accepted, the claims π2's contract encodes are the declared list's last ones, and π2's
part does not hold. -/
def Pi2Fails (cells : StreamCells) (pcsExtractor : LeanPcs.CommitmentExtractor)
    (deployment : Spec.Recursion.Deployment) (o : TraceOutcome) : Prop :=
  o.accepted deployment = true ∧
    (∃ setup reduced, o.setup = some setup ∧ o.reduced = some reduced ∧
      o.declared.drop (o.declared.length - ((instanceAt deployment setup).claims reduced).length) =
        (instanceAt deployment setup).claims reduced) ∧
    ¬ Pi2Good cells pcsExtractor deployment o

/-- The adversary's budget: at most `Q` calls of `π`, `π⁻¹` on every path, whatever the setups. -/
def Budget (adversary : Adversary) (Q : Nat) : Prop :=
  ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q

/-- **π2's soundness in the recursion**, of a fold, π2's witness read at `cells`, for leanPCS's extractor `pcsExt`:
at each deployment and every program, an adversary of at most `Q` calls makes π2 fail with probability at most
`pi2Bound fold Q`. -/
def Pi2Sound (fold : Spec.Pi2.Fold) (cells : StreamCells) (pcsExtractor : LeanPcs.CommitmentExtractor) : Prop :=
  ∀ deployment ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q →
    Rpm.Pr (Rpm.run (experimentT deployment program adversary)) (Pi2Fails cells pcsExtractor deployment) ≤
      pi2Bound fold Q

end Pi2.Sound

/-- info: 'Pi2.Sound.accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.accepts_eq

/-- info: 'Pi2.Sound.Pr_experiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.Pr_experiment

end
