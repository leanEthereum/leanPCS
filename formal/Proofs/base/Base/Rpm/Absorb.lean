-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file common/Common/PiOnly.lean (MIT OR Apache-2.0): its section on
-- Keccak-256 over `π` through a simulation and in permutation calls, which leanVM `3f48028f`'s `common` lacks.
-- Changes: only that section; `simulateQ_keccak256With` (which `3f48028f` has, `Common.simulateQ_keccak256With`)
-- renamed `simulateQ_keccak256With_absorb`.
module

public import Common.RandomPermutation
public import Common.QueryCost

@[expose] public section

/-!
# Keccak-256 over `π`: simulations and permutation calls

* `simulateQ_absorbWith`: absorbing over `π` commutes with a simulation;
* `isWeightBound_absorbWith`, `isWeightBound_absorbWith_inv`: absorbing `n + 1` blocks over the
  model's `π` makes exactly `n + 1` permutation calls on every path, and the last call can answer
  any state.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Protocol

/-- The statement's Keccak state, `25` lanes. -/
local notation "LState" => LeanVM.Semantics.KeccakState

section Absorb

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Absorbing commutes with a simulation. -/
theorem simulateQ_absorbWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState) :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      simulateQ impl (KeccakHash.absorbWith π n s d) =
        KeccakHash.absorbWith (fun x ↦ simulateQ impl (π x)) n s d
  | 0, s, d => rfl
  | n + 1, s, d => by
    simp only [KeccakHash.absorbWith, simulateQ_bind]
    congr 1
    funext s'
    exact simulateQ_absorbWith impl π n s' _

/-- **Keccak-256 over `π` commutes with a simulation** (`Common.simulateQ_keccak256With`, by
absorbing). -/
theorem simulateQ_keccak256With_absorb (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (d : List UInt8) :
    simulateQ impl (KeccakHash.keccak256With π d) =
      KeccakHash.keccak256With (fun x ↦ simulateQ impl (π x)) d := by
  simp only [KeccakHash.keccak256With, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]

end Absorb

/-- Absorbing `n + 1` blocks over `π`, then `g`: within `Q' + (n + 1)` permutation calls when `g`
is within `Q'` from every state. -/
theorem isWeightBound_absorbWith {β : Type} {g : LState → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hg : ∀ s, QueryCostAtMost (g s) permutationCallCost Q') :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      QueryCostAtMost (KeccakHash.absorbWith queryPermutation n s d >>= g) permutationCallCost (Q' + (n + 1))
  | 0, s, d => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g) permutationCallCost (Q' + 1)
    rw [isWeightBound_query_bind_iff]
    exact ⟨by simp [permutationCallCost], fun u ↦ by simpa [permutationCallCost] using hg u⟩
  | n + 1, s, d => by
    simp only [KeccakHash.absorbWith, bind_assoc]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      KeccakHash.absorbWith queryPermutation n s' _ >>= g) permutationCallCost (Q' + (n + 1 + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_absorbWith hg n u (d.drop KeccakHash.rate)
    simpa [permutationCallCost, show Q' + (n + 1 + 1) - 1 = Q' + (n + 1) by omega] using h

/-- Absorbing `n + 1` blocks over `π`, then `g`, within `Q` permutation calls: `n + 1 ≤ Q`, and
`g` is within the rest from every state (the last call of `π` can answer any). -/
theorem isWeightBound_absorbWith_inv {β : Type} {g : LState → OracleComp RandomPermutationOracles β} :
    ∀ (n : ℕ) (s : LState) (d : List UInt8) (Q : ℕ),
      QueryCostAtMost (KeccakHash.absorbWith queryPermutation n s d >>= g) permutationCallCost Q →
        n + 1 ≤ Q ∧ ∀ s', QueryCostAtMost (g s') permutationCallCost (Q - (n + 1))
  | 0, s, d, Q, h => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    exact ⟨by simpa [permutationCallCost] using h.1, fun s' ↦ by simpa [permutationCallCost] using h.2 s'⟩
  | n + 1, s, d, Q, h => by
    simp only [KeccakHash.absorbWith, bind_assoc] at h
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      KeccakHash.absorbWith queryPermutation n s' _ >>= g) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv n s (d.drop KeccakHash.rate) _ (h.2 s)
    refine ⟨by simp [permutationCallCost] at h1; omega, fun s' ↦ ?_⟩
    have := h2 s'
    simpa [permutationCallCost, show Q - 1 - (n + 1) = Q - (n + 1 + 1) by omega] using this

end Common

/-- info: 'Common.simulateQ_absorbWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Common.simulateQ_absorbWith

/-- info: 'Common.isWeightBound_absorbWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.isWeightBound_absorbWith

/-- info: 'Common.isWeightBound_absorbWith_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.isWeightBound_absorbWith_inv
