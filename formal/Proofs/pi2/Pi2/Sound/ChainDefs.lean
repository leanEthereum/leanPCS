module

public import Pi2.Sound.CommitRun
public import Pi1.Sound.Chain.Bound
public import Pi2.Sound.Good
public import Pi2.Sound.Chan

/-!
# π2's Fiat–Shamir chain: its bad answers

π2's verifier hashes its label (`fold.name ‖ iv ‖ claim`), then a chain of messages, each the state its
predecessor's answer leaves (`40` bytes) and the stream's segment since the last challenge, round `j`'s challenges
read off its message's rate answer (`chalsOf (chalCount j)`): `α, γ` (one hash, a wide draw of two), `t`, then D8t's
`ρ` (`roundCount`: 3) or S32's `x` and `ρ` (4). Round `0`'s segment names `W`'s commitment, round `1`'s `Q`'s
(`commitOfSeg`): as a π1 chain specification, `chainSpec`, whose lists and walk π2's chain reuses.

**`roundBad`**: round `j`'s challenges in their bad set (`Pi2.Sound.BadSets`: in round `0`, `α` bad, or `γ` bad at
`α`), from the stream read so far, the rates of the rounds before it and the words named. **`BadAt2 j`**: a message's rate answer is bad when the message is a chain message
whose `j` previous messages and label the evaluations before it give (`walk`), π1's setup commitment the answers
before it give (`c1Of`: the honest commitment recomputed, `honestCommitOf`), and for some choice of words among the
candidates under the named roots, its challenges are in round `j`'s bad set at π2's instance of that commitment
(`instOf`). **`fixedBad`**: a chain hash's answer whose state starts a leaf of π1's setup commitment (fixed by the
program). **`allBad2`**: those, and π1's chain's other bad answers (`stateBad`, `rootBad`, `sameStateBad`, at
`chainSpec` with nothing won, `rTriv`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2
open Pi1.Sound.Chain Pi1.Sound.Rate
open Security.Recursion (Setup instanceAt)

/-! ## The chain's rounds -/

/-- The rounds of a fold's chain: `α, γ` (one hash), `t` and D8t's `ρ`, or S32's `x` and `ρ`. -/
def roundCount : Fold → ℕ
  | .values => 3
  | .block => 4

/-- Round `k`'s challenges: two in round `0` (`α, γ`), one in the others. -/
def chalCount (k : ℕ) : ℕ := if k = 0 then 2 else 1

/-- `W`'s shape at a fold's positions. -/
def wShape0 (fold : Fold) : Spec.LeanPcs.Shape := ⟨(stackVars (foldLogN fold)).1, Spec.Frame.logInvRate⟩

/-- `Q`'s shape at a fold's positions. -/
def qShape0 (fold : Fold) : Spec.LeanPcs.Shape := ⟨(stackVars (foldLogN fold)).2.1, Spec.Frame.logInvRate⟩

/-- **The commitment round `k`'s segment names**: `W`'s in round `0`'s (its root at bytes `120 … 160`, its answer at
`160 … 184`), `Q`'s in round `1`'s (`0 … 40`, `40 … 64`). -/
def commitOfSeg (fold : Fold) (k : ℕ) (seg : Bytes) : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment) :=
  if k = 0 then
    some (wShape0 fold, ⟨Spec.LeanPcs.digestOfBytes (slice seg 120 160), Pi1.scalarOfBytes (slice seg 160 184)⟩)
  else if k = 1 then
    some (qShape0 fold, ⟨Spec.LeanPcs.digestOfBytes (slice seg 0 40), Pi1.scalarOfBytes (slice seg 40 64)⟩)
  else none

/-- **π2's chain as a chain specification**: its rounds, the commitments its segments name, its challenges (two in
round `0`, one in the others). -/
def chainSpec (fold : Fold) : ChainSpec Unit where
  rounds := List.replicate (roundCount fold) ⟨false, 0, 0⟩
  commit := commitOfSeg fold
  values _ _ := []
  chals k a := chalsOf (chalCount k) a
  label _ := some ()
  shapes := [wShape0 fold, qShape0 fold]

/-- **Nothing won**: the round-by-round argument at which π1's chain's bad answers are only its other bad answers. -/
def rTriv (fold : Fold) : Pi1.Rounds.RbrPiop (chainSpec fold).rounds Unit Words where
  pre _ _ _ := False
  post _ _ _ _ := False
  pre_post _ _ _ _ _ h := h
  err _ := 0
  sound _ _ _ _ _ _ := by simp

/-! ## A round's bad challenge -/

/-- **The stream chain messages read**: their segments, in order. -/
def streamOf (xs : List Bytes) : Bytes := (xs.map (·.drop Spec.Pi1.stateBytes)).flatten

/-- Round `k`'s (first) challenge, off the rates. -/
def chOf (sts : List Bytes) (k : ℕ) : E := chalOf (sts.getD k [])

/-- `γ`, round `0`'s second challenge, off the rates. -/
def gammaOf (sts : List Bytes) : E := Pi1.challengeAt (sts.getD 0 []) 1

/-- Round `k`'s challenges off its rate `r`: the rate's challenges `0 … chalCount k − 1`. -/
def roundChals (k : ℕ) (r : Bytes) : List E := (List.range (chalCount k)).map (Pi1.challengeAt r)

/-- The public scalars: the statement's words, then the three claim hashes' limbs (`headOf`). -/
def scalarsOf (statement : List E) (s : Bytes) : List E :=
  statement ++ hashLimbs (slice s 0 40) ++ hashLimbs (slice s 40 80) ++ hashLimbs (slice s 80 120)

/-- D8t's eight fold values (`viewValues`). -/
def foldValuesOf (s : Bytes) : Array E :=
  ((List.range 8).map fun k ↦ Pi1.scalarOfBytes (slice s (248 + 24 * k) (272 + 24 * k))).toArray

/-- D8t's `σ(t)`. -/
def sigmaTOf (s : Bytes) : E := Pi1.scalarOfBytes (slice s 440 464)

/-- S32's `P` coefficients (`viewBlock`). -/
def coeffsOf (s : Bytes) : List E := (List.range 4).map fun k ↦
    Pi1.scalarOfBytes (slice s (248 + 24 * k) (272 + 24 * k))

/-- S32's half row. -/
def halfRowOf (s : Bytes) : Array E :=
  ((List.range 16).map fun k ↦ Pi1.scalarOfBytes (slice s (344 + 24 * k) (368 + 24 * k))).toArray

/-- **Round `j`'s challenges `cs` in their bad set**, of what precedes it: the stream read `s`, the rates `sts` of the
rounds before, `W`'s words, and `Q`'s from round `1` on. Round `0`'s are `α, γ`: `α` bad, or `γ` bad at `α`. -/
def roundBad (fold : Fold) (bad : BadSets) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) (j : ℕ) (cs : List E) : Prop :=
  ∃ W', W = some W' ∧
    match j with
    | 0 => bad.alpha inst (scalarsOf statement s) W' (cs.getD 0 0) ∨
        bad.gamma inst (scalarsOf statement s) W' (cs.getD 0 0) (cs.getD 1 0)
    | 1 => ∃ Q', Q = some Q' ∧ bad.t inst (scalarsOf statement s) W' (chOf sts 0) (gammaOf sts) Q' (cs.getD 0 0)
    | i + 2 => ∃ Q', Q = some Q' ∧
      match fold with
      | .values => i = 0 ∧ bad.rho inst (scalarsOf statement s) W' (chOf sts 0) (gammaOf sts) Q' (chOf sts 1)
          (foldValuesOf s) (sigmaTOf s) (cs.getD 0 0)
      | .block => (i = 0 ∧ bad.x inst (scalarsOf statement s) W' (chOf sts 0) (gammaOf sts) Q' (chOf sts 1)
          (coeffsOf s) (cs.getD 0 0)) ∨ (i = 1 ∧ bad.rhoBlock inst (scalarsOf statement s) W' (chOf sts 0)
          (gammaOf sts) Q' (chOf sts 1) (coeffsOf s) (chOf sts 2) (halfRowOf s) (cs.getD 0 0))

/-- Round `j`'s bound on its bad challenges, in units of `|E|^(chalCount j − 1)`: `α`'s and `γ`'s summed in round `0`
(`2^26 |E|` pairs of each kind), `t`'s, then `2^10`. -/
def roundB : ℕ → ℕ
  | 0 => 2 ^ 27
  | 1 => 2 ^ 26 + 1
  | _ => 2 ^ 10

/-- Round `k`'s choices: two words under `W`'s and `Q`'s commitments (`Pi1.Sound.Chain.survOf_facts`), one elsewhere. -/
def listB (k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then 2 else 1

/-! ## The bad answers -/

/-- The words a choice holds, at `n` variables. -/
def wordsAs (n : ℕ) : Option Words → Option (Vector K (2 ^ n))
  | some w => if h : w.1 = n then some (h ▸ w.2) else none
  | none => none

variable (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **π2's instance at π1's setup commitment** (π2's own setup's default: the bad sets read the circuit only). -/
def instOf (c1 : Spec.LeanPcs.Commitment) : Instance := instanceAt d ⟨c1, default, []⟩

/-- **π1's setup commitment, as the answers `A` give it**: leanPCS's honest commitment of π1's setup words,
recomputed. -/
def c1Of (A : Bytes → Option Spec.LeanPcs.Digest320) : Option Spec.LeanPcs.Commitment :=
  honestCommitOf A (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)

/-- π1's public input a label (`fold.name ‖ iv ‖ claim`) names. -/
def labelInput (lab : Bytes) : Option Bytes := publicInputOf (lab.drop (fold.name.length + Spec.Pi1.stateBytes))

/-- **Round `j`'s bad answers**: `m` a chain message whose `j` previous messages and label `H` gives, π1's setup
commitment `H` gives, and a choice of words among the candidates under the named roots with which `a`'s challenges are
in round `j`'s bad set. -/
def BadAt2 (j : ℕ) (H : RateEvals) (m : Bytes) (a : RateAns) : Prop :=
  m.getLast? = some LeanPcs.chainTag ∧ ∃ lab prev, walk H j m.dropLast = some (lab, prev) ∧
    ∃ c1, c1Of d program (LeanPcs.Protocol.Rpm.lookupEval (digests H)) = some c1 ∧
    ∃ P, labelInput fold lab = some P ∧
    ∃ ws, List.Forall₂ (· ∈ ·) ws ((chainSpec fold).choiceList H (prev.map Prod.fst ++ [m.dropLast])) ∧
      roundBad fold badSets (instOf d c1) (statementWords P) (streamOf (prev.map Prod.fst ++ [m.dropLast]))
        (prev.map fun p ↦ rateOf p.2) (wordsAs _ (ws.getD 0 none)) (wordsAs _ (ws.getD 1 none)) j
        (chalsOf (chalCount j) a)

/-- **The chain's bad answers.** -/
def chainBad2 : RateBadSet := fun H m a ↦ ∃ j < roundCount fold, BadAt2 fold d program j H m a

/-- **A chain hash's answer whose state starts a leaf** of π1's setup commitment. -/
def fixedBad : RateBadSet := fun _ m a ↦
  m.getLast? = some LeanPcs.chainTag ∧
    stateOfA a ∈ leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)

/-- **The transcript's bad rate answers.** -/
def allBad2 : RateBadSet := fun H m a ↦
  chainBad2 fold d program H m a ∨ allBad (chainSpec fold) (rTriv fold) H m a ∨ fixedBad d program H m a

end Pi2.Sound

end
