-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/Trace.lean`, for v5p at `2^23` rows and any circuit.
module

public import Security.Plain
public import Membership.Soundness.Trace
public import LeanPcs.Common.Probability
public import PcsUse.Run

/-!
# The knowledge-soundness experiment, traced

`Plain.Model.knowledgeSoundnessExperiment sigma` returns the frame, the calls of the setup and the adversary, and
the verdict; the verifier's own calls (the transcript's challenges, the openings' verdicts, `pcs_statement`) are not
in it. The traced experiment (`experimentT`) is the same computation returning, besides, what the verifier read from
the permutation: the challenges `α, s, t, r` (`chalsWith`, `t` and `r` of one wide step), the statement the PIOP
contract returned, the openings' verdicts and their `pcs_statement`. Everything else the verifier computes is a
function of those and the frame (`claimsOfInput`: the commitments and the claims at given challenges, `verdict`: the
frame's verdict).

* `verifyFrameAt_eq`: the PIOP contract's function is `chalsWith` then `claimsOfInput`, over any permutation in any
  lawful monad;
* `accepts_eq`: the frame check is `acceptsT` then `verdict`;
* `experiment_eq`: the experiment is `experimentT` read by `TraceOutcome.outcome`; so its events are the traced
  experiment's (`Pr_experiment`).
-/

@[expose] public section

open Security

namespace Plain.Soundness

open Spec Spec.Membership Spec.Field Spec.Keccak Spec.Plain
open Security.Membership (Outcome)

variable (sigma : Array Nat)

/-! ## The PIOP: the challenges, then a function of them -/

/- Membership's: the challenges `α, s, t, r` (`Chals`) and what the frame check reads (`FrameReads`). -/
export Membership.Soundness (Chals FrameReads)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The challenges the PIOP contract draws** on its input, over `π`, or `none` where it reverts before drawing
them (`verifyFrameAt`, `verifyWith`, `reduceWith` up to the chain). -/
def chalsWith (index : Spec.LeanPcs.Commitment) (input : Bytes) : m (Option Chals) := do
  if input.length != inputLen || input.take 2 != [32, 40] then return none
  let (statement, stream) := parseInput input
  if !statement.wellFormed then return none
  let [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] := stream | return none
  if !plainSupported plainLogRows then return none
  let some wRoot := halvesRoot (w0, w1) | return none
  let some tRoot := halvesRoot (t0, t1) | return none
  let chain ← Chain.initWith π (plainLabel index statement)
  let (alpha, chain) ← (chain.absorb (wRoot ++ elementBytes wOod)).sampleWith π
  let (s, chain) ← (chain.absorb (tRoot ++ elementBytes tOod)).sampleWith π
  let ((t, r), _) ← (chain.absorb ([x, c, sum, nextU, nextV].flatMap elementBytes)).sampleTwoWith π
  return some (alpha, s, t, r)

end With

/-- **The commitments and the claims of a PIOP input at given challenges** (`verifyFrameAt` after its draws), or
`none` where the contract reverts. -/
def claimsOfInput (_index : Spec.LeanPcs.Commitment) (input : Bytes) (chals : Chals) : Option (Commitments × Claims) :=
  if input.length != inputLen || input.take 2 != [32, 40] then none
  else
    let (statement, stream) := parseInput input
    if !statement.wellFormed then none
    else
      match stream with
      | [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] =>
        if !plainSupported plainLogRows then none
        else
          match plainClaimsAt plainLogRows statement.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU
              nextV with
          | none => none
          | some claims =>
            match halvesRoot (w0, w1), halvesRoot (t0, t1) with
            | some wRoot, some tRoot =>
              some (⟨⟨Spec.LeanPcs.digestOfBytes wRoot, wOod⟩, ⟨Spec.LeanPcs.digestOfBytes tRoot, tOod⟩⟩, claims)
            | _, _ => none
      | _ => none

/-- The claims' bytes the PIOP contract returns at given challenges (`[]` where it reverts). -/
def claimBytesOf (index : Spec.LeanPcs.Commitment) (input : Bytes) (chals : Chals) : Option (List Bytes) :=
  (claimsOfInput index input chals).map fun p ↦ p.2.pcsClaims index p.1

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- The PIOP contract's function is `chalsWith` followed by `claimBytesOf`. -/
theorem verifyFrameAt_eq (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    plainVerifyFrameAt π index plainLogRows input =
      (fun o ↦ o.bind (claimBytesOf index input)) <$> chalsWith π index input := by
  unfold plainVerifyFrameAt verifyFrameBy plainVerifyWith verifyBy plainReduceWith reduceBy chalsWith claimBytesOf
    claimsOfInput
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 40]) = true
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
      by_cases h3 : (!plainSupported plainLogRows) = true
      · simp only [h3, ↓reduceIte, pure_bind, map_pure, Option.bind_none]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hw : halvesRoot (w0, w1) with
        | none => simp only [pure_bind, map_pure, Option.bind_none]
        | some wRoot =>
          cases ht : halvesRoot (t0, t1) with
          | none => simp only [pure_bind, map_pure, Option.bind_none]
          | some tRoot =>
            simp only [bind_assoc, map_bind]
            refine bind_congr fun chain ↦ bind_congr fun p₁ ↦ bind_congr fun p₂ ↦ bind_congr fun p₃ ↦ ?_
            simp only [pure_bind, map_pure, Option.bind_some]
            cases plainClaimsAt plainLogRows statement.words p₁.1 p₂.1 p₃.1.1 p₃.1.2 x c sum nextU nextV with
            | none => simp only [Option.map_none, pure_bind]
            | some cl => simp only [Option.map_some, pure_bind, hw, ht]

end Lawful

/-! ## The frame check: what it reads, then its verdict -/

/-- **The frame check, traced** (`Plain.Model.accepts`): the same calls, returning what they read. -/
def acceptsT (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option FrameReads) :=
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
            Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
          let computed ← Security.Frame.idealPcsStatement (attempt.openings.map Prod.fst)
          pure (some ⟨chals, returned, some (verdicts, computed)⟩)
        else pure (some ⟨chals, returned, none⟩)
  | _, _ => pure none

/-- **The frame's verdict** from what the check read. -/
def verdict (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Option FrameReads → Bool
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
theorem accepts_eq (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    Plain.Model.accepts index attempt = verdict index attempt <$> acceptsT index attempt := by
  unfold Plain.Model.accepts Security.Frame.frameAccepts acceptsT
  cases h1 : Spec.Frame.piopInput attempt.data with
  | none => simp only [map_pure, verdict]
  | some input =>
    cases h2 : Spec.Frame.statement attempt.data with
    | none => simp only [map_pure, verdict]
    | some statement =>
      simp only
      unfold Plain.Model.piop Spec.Plain.plainVerifyFrameWith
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
  index : Option Spec.LeanPcs.Commitment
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
  let (index, setupLog) ← Plain.Model.setup sigma
  match index with
  | none => return ⟨default, setupLog, none, none⟩
  | some index =>
    let (attempt, log) ← Security.Frame.recorded (adversary index)
    let reads ← acceptsT index attempt
    return ⟨attempt, setupLog ++ log, some index, reads⟩

/-- **The experiment is the traced experiment, read by `TraceOutcome.outcome`.** -/
theorem experiment_eq (adversary : Security.Membership.Adversary) :
    Plain.Model.knowledgeSoundnessExperiment sigma adversary =
      TraceOutcome.outcome <$> experimentT sigma adversary := by
  unfold Plain.Model.knowledgeSoundnessExperiment experimentT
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

/-- **An event of the experiment is the traced experiment's.** -/
theorem Pr_experiment (adversary : Security.Membership.Adversary) (p : Outcome → Prop) :
    Rpm.Pr (Rpm.run (Plain.Model.knowledgeSoundnessExperiment sigma adversary)) p =
      Rpm.Pr (Rpm.run (experimentT sigma adversary)) fun o ↦ p o.outcome := by
  rw [experiment_eq sigma, PcsUse.run_map, PcsUse.Pr_map]

end Plain.Soundness

end
