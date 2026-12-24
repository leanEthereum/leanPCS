module

public import Security.Membership
public import Common.Probability

/-!
# The knowledge-soundness experiment, traced

`Security.Membership.knowledgeSoundnessExperiment` returns the frame, the calls of the setup and the adversary, and
the verdict; the verifier's own calls (the transcript's challenges, the openings' verdicts, `pcs_statement`) are not
in it. The traced experiment (`experimentT`) is the same computation returning, besides, what the verifier read from
the permutation: the challenges `α, s, t, r` (`chalsWith`), the statement the PIOP contract returned, the openings'
verdicts and their `pcs_statement`. Everything else the verifier computes is a function of those and the frame
(`claimsOfInput`: the commitments and the claims at given challenges, `verdict`: the frame's verdict).

* `verifyFrameAt_eq`: the PIOP contract's function is `chalsWith` then `claimsOfInput`, over any permutation in any
  lawful monad;
* `accepts_eq`: the frame check is `acceptsT` then `verdict`;
* `experiment_eq`: the experiment is `experimentT` read by `TraceOutcome.outcome`; so its events are the traced
  experiment's (`Pr_experiment`).
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics
open Security.Membership (Outcome)

/-! ## The PIOP: the challenges, then a function of them -/

/-- The challenges `α, s, t, r`. -/
abbrev Chals : Type := E × E × E × E

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The challenges the PIOP contract draws** on its input, over `π`, or `none` where it reverts before drawing
them (`verifyFrameAt`, `verifyWith`, `reduceWith` up to the chain). -/
def chalsWith (index : LeanPcs.Commitment) (input : Bytes) : m (Option Chals) := do
  if input.length != inputLen || input.take 2 != [32, 64] then return none
  let (statement, stream) := parseInput input
  if !statement.wellFormed then return none
  let [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] := stream | return none
  if !supported logRows || w0.c2 != 0 || t0.c2 != 0 then return none
  let chain ← Chain.initWith π (label index statement)
  let (alpha, chain) ← (chain.absorbAll [w0, w1, wOod]).sampleWith π
  let (s, chain) ← (chain.absorbAll [t0, t1, tOod]).sampleWith π
  let (t, chain) ← (chain.absorbAll [x, c, sum, nextU, nextV]).sampleWith π
  let (r, _) ← chain.sampleWith π
  return some (alpha, s, t, r)

end With

/-- **The commitments and the claims of a PIOP input at given challenges** (`verifyFrameAt` after its draws), or
`none` where the contract reverts. -/
def claimsOfInput (_index : LeanPcs.Commitment) (input : Bytes) (chals : Chals) : Option (Commitments × Claims) :=
  if input.length != inputLen || input.take 2 != [32, 64] then none
  else
    let (statement, stream) := parseInput input
    if !statement.wellFormed then none
    else
      match stream with
      | [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] =>
        if !supported logRows || w0.c2 != 0 || t0.c2 != 0 then none
        else
          match claimsAt logRows statement.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU nextV with
          | none => none
          | some claims =>
            match halvesRoot (w0, w1), halvesRoot (t0, t1) with
            | some wRoot, some tRoot =>
              some (⟨⟨LeanPcs.digestOfBytes wRoot, wOod⟩, ⟨LeanPcs.digestOfBytes tRoot, tOod⟩⟩, claims)
            | _, _ => none
      | _ => none

/-- The claims' bytes the PIOP contract returns at given challenges (`[]` where it reverts). -/
def claimBytesOf (index : LeanPcs.Commitment) (input : Bytes) (chals : Chals) : Option (List Bytes) :=
  (claimsOfInput index input chals).map fun p ↦ p.2.pcsClaims index p.1

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- The PIOP contract's function is `chalsWith` followed by `claimBytesOf`. -/
theorem verifyFrameAt_eq (index : LeanPcs.Commitment) (input : Bytes) :
    verifyFrameAt π index logRows input = (fun o ↦ o.bind (claimBytesOf index input)) <$> chalsWith π index input := by
  unfold verifyFrameAt verifyWith reduceWith chalsWith claimBytesOf claimsOfInput
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 64]) = true
  · simp only [h1, ↓reduceIte, map_pure, Option.bind_none]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize parseInput input = p
    obtain ⟨statement, stream⟩ := p
    by_cases h2 : (!statement.wellFormed) = true
    · simp only [h2, ↓reduceIte, pure_bind, map_pure, Option.bind_none]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
        ⟨nextU, _ | ⟨nextV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp only [pure_bind, map_pure, Option.bind_none]
      by_cases h3 : (!supported logRows || w0.c2 != 0 || t0.c2 != 0) = true
      · simp only [h3, ↓reduceIte, pure_bind, map_pure, Option.bind_none]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, bind_assoc, map_bind]
        refine bind_congr fun chain ↦ bind_congr fun p₁ ↦ bind_congr fun p₂ ↦ bind_congr fun p₃ ↦
          bind_congr fun p₄ ↦ ?_
        simp only [pure_bind, map_pure, Option.bind_some]
        cases claimsAt logRows statement.words p₁.1 p₂.1 p₃.1 p₄.1 x c sum nextU nextV with
        | none => simp only [Option.map_none, pure_bind, Option.map_none]
        | some cl =>
          simp only [Option.map_some]
          cases halvesRoot (w0, w1) <;> cases halvesRoot (t0, t1) <;> simp only [pure_bind, Option.map_some,
            Option.map_none]

end Lawful

/-! ## The frame check: what it reads, then its verdict -/

/-- **What the frame check reads from the permutation**: the challenges, the statement the PIOP contract returned, and
(when that is the frame's statement) each opening's verdict and the openings' `pcs_statement`. -/
structure FrameReads where
  chals : Chals
  returned : Bytes
  checked : Option (List Bool × Bytes)

/-- **The frame check, traced** (`Security.Membership.accepts`): the same calls, returning what they read. -/
def acceptsT (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option FrameReads) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some statement => do
    match ← chalsWith Rpm.queryPermutation index input with
    | none => pure none
    | some chals =>
      match claimBytesOf index input chals with
      | none => pure none
      | some claims => do
        let returned ← Security.Frame.idealPcsStatement claims
        if returned = statement then do
          let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
            LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
          let computed ← Security.Frame.idealPcsStatement (attempt.openings.map Prod.fst)
          pure (some ⟨chals, returned, some (verdicts, computed)⟩)
        else pure (some ⟨chals, returned, none⟩)
  | _, _ => pure none

/-- **The frame's verdict** from what the check read. -/
def verdict (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Option FrameReads → Bool
  | none => false
  | some r =>
    match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
    | some input, some statement =>
      (claimBytesOf index input r.chals).isSome && decide (r.returned = statement) &&
        match r.checked with
        | some (verdicts, computed) =>
          decide (1 ≤ (attempt.openings.map Prod.fst).length) &&
            decide ((attempt.openings.map Prod.fst).length ≤ Spec.Frame.maxPcsClaimsPerStatement) &&
            (attempt.openings.map Prod.fst).all Spec.Frame.wellFormed && verdicts.all id && computed == statement
        | none => false
    | _, _ => false

/-- **The frame check is the traced check, then the verdict.** -/
theorem accepts_eq (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    Security.Membership.accepts index attempt = verdict index attempt <$> acceptsT index attempt := by
  unfold Security.Membership.accepts Security.Frame.frameAccepts acceptsT
  cases h1 : Spec.Frame.piopInput attempt.data with
  | none => simp only [map_pure, verdict]
  | some input =>
    cases h2 : Spec.Frame.statement attempt.data with
    | none => simp only [map_pure, verdict]
    | some statement =>
      simp only
      unfold Security.Membership.piop Spec.Membership.verifyFrameWith
      rw [verifyFrameAt_eq]
      simp only [bind_map_left, bind_assoc, map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | chals
      · simp only [Option.bind_none, pure_bind, map_pure, verdict]
      · simp only [Option.bind_some]
        cases hc : claimBytesOf index input chals with
        | none => simp only [pure_bind, map_pure, verdict]
        | some claims =>
          simp only [bind_map_left, map_bind]
          refine bind_congr fun returned ↦ ?_
          by_cases hr : returned = statement
          · simp only [hr, ↓reduceIte, Spec.Frame.blockProvesWith, map_bind, map_pure, verdict, h1, h2, hc,
              Option.isSome_some, decide_true, Bool.true_and]
          · simp only [hr, ↓reduceIte, map_pure, verdict, h1, h2, hc, Option.isSome_some, decide_false,
              Bool.true_and, Bool.false_and]

/-! ## The traced experiment -/

/-- **A traced outcome**: the frame, the calls of the setup and the adversary, the index commitment, and what the
frame check read. -/
structure TraceOutcome where
  attempt : Security.Frame.Attempt
  log : Rpm.Log
  index : Option LeanPcs.Commitment
  reads : Option FrameReads

/-- The traced outcome's verdict. -/
def TraceOutcome.accepted (o : TraceOutcome) : Bool :=
  match o.index with
  | some index => verdict index o.attempt o.reads
  | none => false

/-- The experiment's outcome of a traced outcome. -/
def TraceOutcome.outcome (o : TraceOutcome) : Outcome := ⟨o.attempt, o.log, o.accepted⟩

/-- **The traced knowledge-soundness experiment**: `knowledgeSoundnessExperiment`, the frame checked by `acceptsT`. -/
def experimentT (adversary : Security.Membership.Adversary) : Rpm.Comp TraceOutcome := do
  let (index, setupLog) ← Security.Membership.setup
  match index with
  | none => return ⟨default, setupLog, none, none⟩
  | some index =>
    let (attempt, log) ← Security.Frame.recorded (adversary index)
    let reads ← acceptsT index attempt
    return ⟨attempt, setupLog ++ log, some index, reads⟩

/-- **The experiment is the traced experiment, read by `TraceOutcome.outcome`.** -/
theorem experiment_eq (adversary : Security.Membership.Adversary) :
    Security.Membership.knowledgeSoundnessExperiment adversary = TraceOutcome.outcome <$> experimentT adversary := by
  unfold Security.Membership.knowledgeSoundnessExperiment experimentT
  simp only [map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · simp only [map_pure]
    rfl
  · simp only [map_bind, map_pure]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    rw [accepts_eq, bind_map_left]
    rfl

/-! ## Probabilities -/

/-- The probability of `p` under `f <$> c` is that of `p ∘ f` under `c`. -/
theorem Pr_map {α β : Type} (f : α → β) (c : Rpm.Coins α) (p : β → Prop) :
    Rpm.Pr (f <$> c) p = Rpm.Pr c fun a ↦ p (f a) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun r ↦ f <$> k r) p = _
    rw [Rpm.Pr_query, Rpm.Pr_query]
    simp only [ih]

theorem run_map {α β : Type} (f : α → β) (g : Rpm.Comp α) : Rpm.run (f <$> g) = f <$> Rpm.run g := by
  unfold Rpm.run
  rw [Rpm.Free.interp_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- **An event of the experiment is the traced experiment's.** -/
theorem Pr_experiment (adversary : Security.Membership.Adversary) (p : Outcome → Prop) :
    Rpm.Pr (Rpm.run (Security.Membership.knowledgeSoundnessExperiment adversary)) p =
      Rpm.Pr (Rpm.run (experimentT adversary)) fun o ↦ p o.outcome := by
  rw [experiment_eq, run_map, Pr_map]

end Membership.Soundness

/-- info: 'Membership.Soundness.verifyFrameAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.verifyFrameAt_eq

/-- info: 'Membership.Soundness.accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.accepts_eq

/-- info: 'Membership.Soundness.experiment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.experiment_eq

/-- info: 'Membership.Soundness.Pr_experiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_experiment

end
