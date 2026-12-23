module

public import Pi2.Sound.CommitRun
public import Pi1.Sound.Chain.Bound
public import Pi2.Sound.Good

/-!
# π2's Fiat–Shamir chain: its bad answers

π2's verifier hashes its label (`fold.name ‖ iv ‖ claim`), then a chain of Keccak-256 messages, each the state its
predecessor's answer leaves (`32` bytes) and the stream's segment since the last challenge, round `j`'s challenge
read off its message's answer (`Pi1.challengeOf` of the state, `chalAtRate a 0`): `α, γ, t` then D8t's `ρ`
(`roundCount`: 4) or S32's ten sumcheck challenges (13). Round `0`'s segment names `W`'s commitment, round `2`'s `Q`'s
(`commitOfSeg`): as a π1 chain specification, `chainSpec`, whose lists and walk π2's chain reuses.

**`roundBad`**: round `j`'s challenge in its bad set (`Pi2.Sound.BadSets`), from the stream read so far, the states
before it and the words named. **`BadAt2 j`**: a message's rate answer is bad when the message is a chain message
whose `j` previous messages and label the evaluations before it give (`walk`), π1's setup commitment the answers
before it give (`c1Of`: the honest commitment recomputed, `honestCommitOf`), and for some choice of words among the
candidates under the named roots, its challenge is in round `j`'s bad set at π2's instance of that commitment
(`instOf`). **`fixedBad`**: a Keccak-256 answer whose state starts a leaf of π1's setup commitment (fixed by the
program). **`allBad2`**: those, and π1's chain's other bad answers (`stateBad`, `rootBad`, `keccakBad`, at
`chainSpec` with nothing won, `rTriv`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Pi1.Sound.Chain Pi1.Sound.Rate
open Security.Recursion (Setup instanceAt)

/-! ## The chain's rounds -/

/-- The rounds of a fold's chain: `α, γ, t` and D8t's `ρ`, or S32's ten sumcheck challenges. -/
def roundCount : Fold → ℕ
  | .values => 4
  | .sumcheck => 13

/-- `W`'s shape at a fold's positions. -/
def wShape0 (fold : Fold) : LeanPcs.Shape := ⟨(stackVars (foldLogN fold)).1, Spec.Frame.logInvRate⟩

/-- `Q`'s shape at a fold's positions. -/
def qShape0 (fold : Fold) : LeanPcs.Shape := ⟨(stackVars (foldLogN fold)).2.1, Spec.Frame.logInvRate⟩

/-- **The commitment round `k`'s segment names**: `W`'s in round `0`'s (its root at bytes `120 … 160`, its answer at
`160 … 184`), `Q`'s in round `2`'s (`0 … 40`, `40 … 64`). -/
def commitOfSeg (fold : Fold) (k : ℕ) (seg : Bytes) : Option (LeanPcs.Shape × LeanPcs.Commitment) :=
  if k = 0 then
    some (wShape0 fold, ⟨LeanPcs.digestOfBytes (slice seg 120 160), Pi1.scalarOfBytes (slice seg 160 184)⟩)
  else if k = 2 then
    some (qShape0 fold, ⟨LeanPcs.digestOfBytes (slice seg 0 40), Pi1.scalarOfBytes (slice seg 40 64)⟩)
  else none

/-- **π2's chain as a chain specification**: its rounds, the commitments its segments name, one challenge a round
(the state's). -/
def chainSpec (fold : Fold) : ChainSpec Unit where
  rounds := List.replicate (roundCount fold) ⟨false, 0, 0⟩
  commit := commitOfSeg fold
  values _ _ := []
  chals _ a := [chalAtRate a 0]
  label _ := some ()

/-- **Nothing won**: the round-by-round argument at which π1's chain's bad answers are only its other bad answers. -/
def rTriv (fold : Fold) : UniSound.RbrPiop (chainSpec fold).rounds Unit Words where
  pre _ _ _ := False
  post _ _ _ _ := False
  pre_post _ _ _ _ _ h := h
  err _ := 0
  sound _ _ _ _ _ _ := by simp

/-! ## A round's bad challenge -/

/-- **The stream chain messages read**: their segments, in order. -/
def streamOf (xs : List Bytes) : Bytes := (xs.map (·.drop 32)).flatten

/-- Round `k`'s challenge, off the states. -/
def chOf (sts : List Bytes) (k : ℕ) : E := Pi1.challengeOf (sts.getD k [])

/-- The public scalars: the statement's words, then the three claim hashes' limbs (`headOf`). -/
def scalarsOf (statement : List E) (s : Bytes) : List E :=
  statement ++ hashLimbs (slice s 0 40) ++ hashLimbs (slice s 40 80) ++ hashLimbs (slice s 80 120)

/-- D8t's eight fold values (`viewValues`). -/
def foldValuesOf (s : Bytes) : Array E :=
  ((List.range 8).map fun k ↦ Pi1.scalarOfBytes (slice s (248 + 24 * k) (272 + 24 * k))).toArray

/-- D8t's `σ(t)`. -/
def sigmaTOf (s : Bytes) : E := Pi1.scalarOfBytes (slice s 440 464)

/-- S32's round `0` coefficients (`viewSumcheck`). -/
def firstOf (s : Bytes) : List E := (List.range 3).map fun k ↦ Pi1.scalarOfBytes (slice s (248 + 24 * k) (272 + 24 * k))

/-- S32's later rounds' messages. -/
def msgsOf (s : Bytes) : List (E × E) :=
  (List.range 9).map fun k ↦
    (Pi1.scalarOfBytes (slice s (320 + 48 * k) (344 + 48 * k)), Pi1.scalarOfBytes (slice s (344 + 48 * k) (368 + 48 * k)))

/-- S32's sumcheck challenges, rounds `3 …` of the chain. -/
def xsOf (sts : List Bytes) : List E := (List.range 10).map fun k ↦ chOf sts (3 + k)

/-- **Round `j`'s challenge `c` in its bad set**, of what precedes it: the stream read `s`, the states `sts` of the
rounds before, `W`'s words, and `Q`'s from round `3` on. -/
def roundBad (fold : Fold) (bad : BadSets) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) (j : ℕ) (c : E) : Prop :=
  ∃ W', W = some W' ∧
    match j with
    | 0 => bad.alpha inst (scalarsOf statement s) W' c
    | 1 => bad.gamma inst (scalarsOf statement s) W' (chOf sts 0) c
    | 2 => ∃ Q', Q = some Q' ∧ bad.t inst (scalarsOf statement s) W' (chOf sts 0) (chOf sts 1) Q' c
    | i + 3 => ∃ Q', Q = some Q' ∧
      match fold with
      | .values => i = 0 ∧ bad.rho inst (scalarsOf statement s) W' (chOf sts 0) (chOf sts 1) Q' (chOf sts 2)
          (foldValuesOf s) (sigmaTOf s) c
      | .sumcheck => i < 10 ∧ bad.x inst (scalarsOf statement s) W' (chOf sts 0) (chOf sts 1) Q' (chOf sts 2) i
          (firstOf s) ((msgsOf s).take i) ((xsOf sts).take i) c

/-- Round `j`'s bound on its bad challenges. -/
def roundB : ℕ → ℕ
  | 0 => 2 ^ 26
  | 1 => 2 ^ 26
  | 2 => 2 ^ 26 + 1
  | _ => 2 ^ 10

/-- Round `k`'s choices' bound: twice `W`'s or `Q`'s level-`0` list where named, one elsewhere. -/
noncomputable def listB (fold : Fold) (k : ℕ) : ℕ :=
  if k = 0 then 2 * LeanPcs.listMax0 (wShape0 fold) else if k = 2 then 2 * LeanPcs.listMax0 (qShape0 fold) else 1

/-! ## The bad answers -/

/-- The words a choice holds, at `n` variables. -/
def wordsAs (n : ℕ) : Option Words → Option (Vector K (2 ^ n))
  | some w => if h : w.1 = n then some (h ▸ w.2) else none
  | none => none

variable (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **π2's instance at π1's setup commitment** (π2's own setup's default: the bad sets read the circuit only). -/
def instOf (c1 : LeanPcs.Commitment) : Instance := instanceAt d ⟨c1, default, []⟩

/-- **π1's setup commitment, as the answers `A` give it**: leanPCS's honest commitment of π1's setup words,
recomputed. -/
def c1Of (A : Bytes → Option LeanPcs.Digest320) : Option LeanPcs.Commitment :=
  honestCommitOf A (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)

/-- π1's public input a label (`fold.name ‖ iv ‖ claim`) names. -/
def labelInput (lab : Bytes) : Option Bytes := publicInputOf (lab.drop (fold.name.length + 32))

/-- **Round `j`'s bad answers**: `m` a chain message whose `j` previous messages and label `H` gives, π1's setup
commitment `H` gives, and a choice of words among the candidates under the named roots with which `a`'s challenge is
in round `j`'s bad set. -/
def BadAt2 (j : ℕ) (H : RateEvals) (m : Bytes) (a : RateAns) : Prop :=
  m.getLast? = some LeanPcs.keccakTag ∧ ∃ lab prev, walk H j m.dropLast = some (lab, prev) ∧
    ∃ c1, c1Of d program (LeanVM.RpmVcv.lookupEval (digests H)) = some c1 ∧
    ∃ P, labelInput fold lab = some P ∧
    ∃ ws, List.Forall₂ (· ∈ ·) ws ((chainSpec fold).choiceList H (prev.map Prod.fst ++ [m.dropLast])) ∧
      roundBad fold badSets (instOf d c1) (statementWords P) (streamOf (prev.map Prod.fst ++ [m.dropLast]))
        (prev.map fun p ↦ stateOfA p.2) (wordsAs _ (ws.getD 0 none)) (wordsAs _ (ws.getD 2 none)) j
        (chalAtRate a 0)

/-- **The chain's bad answers.** -/
def chainBad2 : RateBadSet := fun H m a ↦ ∃ j < roundCount fold, BadAt2 fold d program j H m a

/-- **A Keccak-256 answer whose state starts a leaf** of π1's setup commitment. -/
def fixedBad : RateBadSet := fun _ m a ↦
  m.getLast? = some LeanPcs.keccakTag ∧
    stateOfA a ∈ leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)

/-- **The transcript's bad rate answers.** -/
def allBad2 : RateBadSet := fun H m a ↦
  chainBad2 fold d program H m a ∨ allBad (chainSpec fold) (rTriv fold) H m a ∨ fixedBad d program H m a

end Pi2.Sound

end
