module

public import Pi2.Sound.Trace
public import Pi2.Piop

/-!
# π2's soundness: what the algebra gives the games

The interface between the games of π2's soundness (the Fiat–Shamir chain, leanPCS's extraction: `Pi2.Sound.Bound`)
and its algebra (the PIOP's rounds on the compiled circuit, π2's circuit computing π1's recorded graph). It is
membership's `Ingredients` for π2: **bad sets** of each challenge (`BadSets`), each a function of what precedes the
challenge in the transcript (the instance, the public scalars, `W`'s extracted words, the challenges before, `Q`'s
extracted words from `t` on, the fold values or the sumcheck's messages before), with their sizes; and **the algebra**
(`Algebra`): at challenges outside the bad sets, where π2's verifier's reduction accepts (`valuesReduced` behind
`valuesAll ≠ 0` with the fold values, `sumcheckTail` with the sumcheck) and π2's claims hold of `W`'s, the setup's and
`Q`'s words, π1's recorded graph on the frame's public input and on the stream `W` holds at `cells` returns three
claims whose hashes are the stream's.

The verifier's view is in terms of `Spec.Pi2` and `Pi2.Piop` (`Head`, `valuesReduced`, `sumcheckTail`, `roundStep`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier
open Security.Recursion (StreamCells deployments instanceAt programIv)

/-! ## The words and the claims -/

/-- The shape of `Q`'s commitment for a circuit (`stack_vars`), at leanPCS's rate. -/
def quotientShape (c : Spec.Pi2.Circuit) : LeanPcs.Shape := ⟨(stackVars c.logN).2.1, Spec.Frame.logInvRate⟩

/-- `W`'s words of an instance. -/
abbrev WWords (inst : Instance) : Type := Vector K (2 ^ inst.circuit.witnessShape.n)

/-- `Q`'s words of an instance. -/
abbrev QWords (inst : Instance) : Type := Vector K (2 ^ (quotientShape inst.circuit).n)

/-- **A claim holds of words**: their multilinear extension takes its value at its point (leanPCS's
`PcsClaim.Holds`). -/
def Holds {n : Nat} (words : Vector K (2 ^ n)) (c : Spec.Pi2.Claim) : Prop :=
  multilinearEval (words.toList.map ofK) c.1 = c.2

/-- A claim hash's five scalars, as π2's verifier reads them (`readPublic`'s `.hash`). -/
def hashLimbs (b : Bytes) : List E := (List.range 5).map fun k ↦ ofK (beK (slice b (8 * k) (8 * k + 8)))

/-- **The sumcheck's rounds, pure** (`sumcheckRounds_eq`): round `0`'s coefficients `first`, round `i > 0`'s message
`msgs[i − 1]`, the challenges `xs`; the state after the `vars` rounds. -/
def roundsPure (vars : Nat) (first : List E) (msgs : List (E × E)) (xs : List E) : RoundState :=
  (List.range vars).foldl (fun st round ↦
    roundStep vars round st (if round > 0 then msgs.getD (round - 1) (0, 0) else (0, 0)) (xs.getD round 0))
    (initState vars first)

/-- The row width's log of a fold (D8t's rows of 8, S32's of 32). -/
def foldLogRow : Spec.Pi2.Fold → Nat
  | .values => 3
  | .sumcheck => 5

/-- The positions' log of a fold (D8t's `2^24`, S32's `2^23`). -/
def foldLogN : Spec.Pi2.Fold → Nat
  | .values => 24
  | .sumcheck => 23

/-! ## The bad sets -/

/-- **The bad sets of the challenges**, each a function of what precedes it: `α` of the instance, the public scalars
and `W`'s words; `γ` of those and `α`; `t` of those, `γ` and `Q`'s words; D8t's `ρ` of those, `t`, the fold values and
`σ(t)`; the sumcheck's challenge of round `i` of those, `t`, the round, round `0`'s coefficients, the messages of
rounds `1 … i` and the challenges before it. -/
structure BadSets where
  alpha : (inst : Instance) → List E → WWords inst → E → Prop
  gamma : (inst : Instance) → List E → WWords inst → E → E → Prop
  t : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → Prop
  rho : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → Array E → E → E → Prop
  x : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → Nat → List E → List (E × E) → List E →
    E → Prop

open Classical in
/-- **The algebra of π2's soundness**, of a fold, π2's witness read at `cells`, for the bad sets `bad`. -/
structure Algebra (fold : Spec.Pi2.Fold) (cells : StreamCells) (bad : BadSets) : Prop where
  /-- The instances' shape: the fold's, its rows and positions, three claim hashes read, π1's claims all hashed. -/
  hFold : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).spec.fold = fold
  hLogRow : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).circuit.logRow = foldLogRow fold
  hLogN : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).circuit.logN = foldLogN fold
  hReads : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).spec.reads = [.hash, .hash, .hash]
  hCalls : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).pi1Calls = []
  /-- The bad sets' sizes. -/
  card_alpha : ∀ inst scalars W, (Finset.univ.filter (bad.alpha inst scalars W)).card ≤ 2 ^ 26
  card_gamma : ∀ inst scalars W α, (Finset.univ.filter (bad.gamma inst scalars W α)).card ≤ 2 ^ 26
  card_t : ∀ inst scalars W α γ Q, (Finset.univ.filter (bad.t inst scalars W α γ Q)).card ≤ 2 ^ 26 + 1
  card_rho : ∀ inst scalars W α γ Q t a σt,
    (Finset.univ.filter (bad.rho inst scalars W α γ Q t a σt)).card ≤ 2 ^ 10
  card_x : ∀ inst scalars W α γ Q t i first msgs xs,
    (Finset.univ.filter (bad.x inst scalars W α γ Q t i first msgs xs)).card ≤ 2 ^ 10
  /-- **D8t**: at challenges outside the bad sets, the fold values' reduction accepted and π2's claims holding, π2's
  part holds. -/
  values : fold = .values → ∀ d ∈ deployments fold, ∀ (st : Security.Recursion.Setup) (P : Bytes) (head : Head)
    (a : Array E) (sigmaT rho : E) (W : WWords (instanceAt d st)) (Q : QWords (instanceAt d st)),
    P.length = 32 → head.hashes.length = 3 → (∀ h ∈ head.hashes, h.length = 40) →
    head.scalars = statementWords P ++ head.hashes.flatMap hashLimbs → head.publicRoots = [] →
    a.size = 2 ^ foldLogRow fold →
    valuesAll (instanceAt d st).spec head a sigmaT ≠ 0 →
    Holds W (valuesReduced (instanceAt d st).spec head a sigmaT rho).witness →
    Holds (setupWords (instanceAt d st).circuit) (valuesReduced (instanceAt d st).spec head a sigmaT rho).setup →
    Holds Q (valuesReduced (instanceAt d st).spec head a sigmaT rho).quotient →
    ¬ bad.alpha (instanceAt d st) head.scalars W head.alpha →
    ¬ bad.gamma (instanceAt d st) head.scalars W head.alpha head.gamma →
    ¬ bad.t (instanceAt d st) head.scalars W head.alpha head.gamma Q head.t →
    ¬ bad.rho (instanceAt d st) head.scalars W head.alpha head.gamma Q head.t a sigmaT rho →
    ∃ claims, (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1) P
        (pi1StreamOf (cells d st.pi1) (positionValues (instanceAt d st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ head.hashes = claims.map Spec.Frame.claimHash
  /-- **S32**: at challenges outside the bad sets, the sumcheck's reduction accepted and π2's claims holding (`W`'s
  two), π2's part holds. -/
  sumcheck : fold = .sumcheck → ∀ d ∈ deployments fold, ∀ (st : Security.Recursion.Setup) (P : Bytes)
    (head : Head) (first : List E) (msgs : List (E × E)) (xs : List E) (g1 g2 : E) (red : Reduced)
    (W : WWords (instanceAt d st)) (Q : QWords (instanceAt d st)),
    P.length = 32 → head.hashes.length = 3 → (∀ h ∈ head.hashes, h.length = 40) →
    head.scalars = statementWords P ++ head.hashes.flatMap hashLimbs → head.publicRoots = [] →
    first.length = 3 → msgs.length = 2 * foldLogRow fold - 1 → xs.length = 2 * foldLogRow fold →
    sumcheckTail (instanceAt d st).spec head (first.getD 1 0 + first.getD 2 0)
        (roundsPure (2 * foldLogRow fold) first msgs xs).2.2
        (roundsPure (2 * foldLogRow fold) first msgs xs).2.1 g1 g2 = some red →
    Holds W red.witness → (∀ c, red.witness2 = some c → Holds W c) →
    Holds (setupWords (instanceAt d st).circuit) red.setup → Holds Q red.quotient →
    ¬ bad.alpha (instanceAt d st) head.scalars W head.alpha →
    ¬ bad.gamma (instanceAt d st) head.scalars W head.alpha head.gamma →
    ¬ bad.t (instanceAt d st) head.scalars W head.alpha head.gamma Q head.t →
    (∀ i < 2 * foldLogRow fold, ¬ bad.x (instanceAt d st) head.scalars W head.alpha head.gamma Q head.t i first
      (msgs.take i) (xs.take i) (xs.getD i 0)) →
    ∃ claims, (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1) P
        (pi1StreamOf (cells d st.pi1) (positionValues (instanceAt d st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ head.hashes = claims.map Spec.Frame.claimHash

end Pi2.Sound

end
