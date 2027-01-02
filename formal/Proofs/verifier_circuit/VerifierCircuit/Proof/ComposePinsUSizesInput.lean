module

public import VerifierCircuit.Proof.ComposePinsUCore
import LeanPcs.Field
import LeanVM.Parameters.Generator

/-! # What the placements read of the stacking

`Placements.new` checks the place of each block of the stack, of the push side and of the count side, one run of one
kappa at a time. The check of a block has the power of the block on the right. In a run of one block with no hint bit
below the top, the left side is the constant 1, so the power of that block must be fresh at its check. The factors
`1 + b (x^(2^k) + 1)` of the checks are new gates since `x^(2^k)` is not 0 or 1.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `x` has the order `2^64 - 1`, so a power `x^n` is 1 only where `2^64 - 1` divides `n`. -/
theorem gpow_eq_one_dvd {n : Nat} (h : LeanVM.Protocol.Verifier.gpow n = 1) : 2 ^ 64 - 1 ∣ n := by
  change ofK g ^ n = 1 at h
  rw [← LeanVM.Parameters.ofK_pow,← LeanVM.Parameters.ofK_one] at h
  exact LeanVM.Parameters.orderOf_g ▸ orderOf_dvd_of_pow_eq_one (LeanVM.Parameters.ofK_injective h)

/-- `x` has the odd order `2^64 - 1`, so no power `x^(2^k)` is 1. -/
theorem gpow_two_pow_ne_one (k : Nat) : LeanVM.Protocol.Verifier.gpow (2 ^ k) ≠ 1 := fun h => by
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (by decide)) (gpow_eq_one_dvd h)
  omega

/-- `x` has the order `2^64 - 1`, so no power `x^n` with `0 < n < 2^64 - 1` is 1. -/
theorem gpow_ne_one {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 64 - 1) : LeanVM.Protocol.Verifier.gpow n ≠ 1 := fun h =>
  absurd (Nat.le_of_dvd h0 (gpow_eq_one_dvd h)) (by omega)

/-- No power of `x` is 0. -/
theorem gpow_ne_zero (k : Nat) : LeanVM.Protocol.Verifier.gpow k ≠ 0 := by
  intro h
  change ofK g ^ k = 0 at h
  rw [← LeanVM.Parameters.ofK_pow,← LeanVM.Parameters.ofK_zero] at h
  exact pow_ne_zero k LeanVM.Parameters.g_ne_zero (LeanVM.Parameters.ofK_injective h)

/-- The blocks of the stack whose places `Placements.new` checks. A column in a slot of q_keccak has no check. -/
def checkedStack (st : Stacking) : List Block :=
  ((st.columns.zipIdx.filterMap fun (block, column) => block.map (column, ·)).partition
    fun (column, _) => (LeanVM.Protocol.Verifier.keccakSlot column).isSome).2.map Prod.snd

/-- The runs of one kappa whose places `Placements.new` checks, those of the stack, of the push side and of the count
side in this order. -/
def checkedRuns (st : Stacking) : List (List Block) :=
  [checkedStack st, st.sides[0], st.sides[1]].flatMap fun blocks => blocks.splitBy fun a b => a.kappa == b.kappa

/-- No nonzero word lies in the cells of both values. -/
def Apart (v v' : Val) : Prop :=
  ∀ x y, v.cells = some x → v'.cells = some y → ∀ w ∈ x.toList, w ∈ y.toList → w = 0

/-- What `Placements.new` needs of the stacking. -/
structure PlacementsInput (G : Builder → Ext → Prop) (s : Builder) (st : Stacking) : Prop where
  /-- The second candidate of a run of several blocks has a hint bit only where the least value of the kappa is at most
  its value. -/
  kappas : ∀ (a : Source) (k : Kappa), st.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value
  /-- The check of the place of a block has the power of the block on the right. -/
  powers : ∀ r ∈ checkedRuns st, ∀ b ∈ r, Marked G s b.power
  /-- In a run of one block whose kappa is at least the top, the check has the constant 1 on the left. -/
  alone : ∀ b, [b] ∈ checkedRuns st → b.power.cells = none ∨ AloneVal s b.power
  /-- The checks before a run of one block do not join its power. -/
  apart : (checkedRuns st).Pairwise fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power

end VerifierCircuit.Proof.Pins.Front
