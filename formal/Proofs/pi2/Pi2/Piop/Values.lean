module

public import Pi2.Piop.Quotient
import Mathlib.Tactic.Ring

/-!
# D8t's reduction after `t`, as reads and arithmetic

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce` after `t`: it reads the `2^r` fold values and `σ(t)`, draws `ρ`, and
computes the rest (`reduceValuesWith_eq`): the row's cells (`foldCells`), the pushes' fraction (`valuesFraction`), the
public side, the claim on `Q` (`quotientPure`, behind its one check `valuesAll ≠ 0`), `W`'s claim (`witnessByValues`)
and the setup's (`σ(t)` at `t`'s digits). The soundness proof reasons on this arithmetic (`valuesReduced`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2

/-- **The pushes' fraction** `A / B` from the row's cells (`reduce`'s grouping, `κ`'s share). -/
def valuesFraction (spec : VerifierSpec) (t : E) (gammas : Nat → E) (cells : Array E) : E × E :=
  let v0 := at! cells 0
  let zt := blockVanishing spec t
  let groups := spec.groups.map fun g ↦
    let dens := g.pairs.map fun p ↦ let sp := spec.pairs.getD p default; at! zt sp.logRows + kE sp.z
    (dens.drop 1).foldl (fun (n, d) x ↦ (n * x + d, d * x)) ((1 : E), dens.headD 0)
  let acc := (spec.groups.zip groups).foldl (fun acc (g, (numerator, denominator)) ↦
    let value := g.formula.eval (fun c ↦ at! cells (c ^^^ g.role)) gammas + v0
    addFraction acc (if g.pairs.length = 1 then value else numerator * value) denominator) none
  fractionOf (kappaShare spec (at! zt 0) acc)

/-- The row's cells from the fold values. -/
def valuesCells (spec : VerifierSpec) (head : Head) (a : Array E) : Array E :=
  foldCells (digits head.t spec.logN) a spec.logRow

/-- `γ`'s powers as the verifier takes them. -/
def gammasOf (spec : VerifierSpec) (gamma : E) : Nat → E := at! (powers gamma (spec.maxGamma + 1))

/-- **D8t's identity numerator** `num₁` (`reduce`'s closure). -/
def valuesNum1 (spec : VerifierSpec) (head : Head) (a : Array E) : E → E → E → E → E :=
  let cells := valuesCells spec head a
  let (num, den) := valuesFraction spec head.t (gammasOf spec head.gamma) cells
  let (cNum, cDen) := publicSide spec head.scalars.toArray head.alpha (gammasOf spec head.gamma)
  fun z aT aS cH ↦ z * cH * cNum * den + head.t * cDen * (den * (at! cells 0 * aS + at! cells 0 * aT) + z * num * aT)

/-- **The product D8t's claim on `Q` requires nonzero.** -/
def valuesAll (spec : VerifierSpec) (head : Head) (a : Array E) (sigmaT : E) : E :=
  quotientAll (digits head.t spec.logN) head.alpha head.t sigmaT
    (valuesFraction spec head.t (gammasOf spec head.gamma) (valuesCells spec head a)).2
    (publicSide spec head.scalars.toArray head.alpha (gammasOf spec head.gamma)).2

/-- **What D8t's reduction returns**, the check passed. -/
def valuesReduced (spec : VerifierSpec) (head : Head) (a : Array E) (sigmaT rho : E) : Reduced :=
  let (mm, r) := (spec.logN, spec.logRow)
  let w := digits head.t mm
  let (_, _, sv) := stackVars mm
  { scalars := head.scalars, pairPoints := head.scalars.map pairPoint, hashes := head.hashes
    publicRoots := head.publicRoots, witnessRoot := head.witnessRoot, quotientRoot := head.quotientRoot
    witnessOod := head.witnessOod, quotientOod := head.quotientOod
    witness := witnessByValues a rho w r mm
    quotient := quotientPure w head.alpha head.t sigmaT
      (valuesFraction spec head.t (gammasOf spec head.gamma) (valuesCells spec head a)).2
      (publicSide spec head.scalars.toArray head.alpha (gammasOf spec head.gamma)).2 (valuesNum1 spec head a)
    setup := (padded (w.toList.take mm) sv, sigmaT), witness2 := none }

/-- **D8t's reduction after `t` is its reads, then arithmetic behind one check.** -/
theorem reduceValuesWith_eq {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    (spec : VerifierSpec) (head : Head) :
    reduceValuesWith π spec head = (do
      let a := (← nextScalars (2 ^ spec.logRow)).toArray
      let sigmaT ← nextScalar
      let rho ← sampleWith π
      if valuesAll spec head a sigmaT = 0 then failure else pure (valuesReduced spec head a sigmaT rho)) := by
  unfold reduceValuesWith valuesAll valuesReduced valuesNum1 valuesCells gammasOf valuesFraction
  dsimp only
  refine congrArg (nextScalars (2 ^ spec.logRow) >>= ·) (funext fun l ↦ ?_)
  refine congrArg (nextScalar >>= ·) (funext fun sigmaT ↦ ?_)
  refine congrArg (sampleWith π >>= ·) (funext fun rho ↦ ?_)
  generalize publicSide _ _ _ _ = ps
  obtain ⟨cNum, cDen⟩ := ps
  generalize fractionOf _ = fr
  obtain ⟨num, den⟩ := fr
  generalize stackVars spec.logN = sv
  obtain ⟨_, _, _⟩ := sv
  dsimp only
  rw [quotientClaim_eq]
  split <;> simp

/-- info: 'Pi2.Piop.reduceValuesWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.reduceValuesWith_eq

end Pi2.Piop

end
