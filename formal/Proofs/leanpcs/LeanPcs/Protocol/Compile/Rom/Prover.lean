/-
  LeanPcs.Protocol.Compile.Rom.Prover

  The honest prover's proof-of-work search with the permutation in any monad: its `Id` instance
  is the pure search, and its query bound against the random oracle.
-/

module

public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Cost
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash
import LeanPcs.ToMathlib.List
import LeanPcs.Common.MonadMorphism

/-!
# The honest prover's search against the random oracles

The proof-of-work search `searchM` (`Spec/Prover/Run.lean`) and `findNonceBelow`
(`LeanPcs.Protocol.WithHash`) take the permutation `F : KeccakState → m KeccakState` in any monad
`m`; at `F = callKeccakF1600` they are oracle computations.

* `searchM_id`, `findNonceBelow_id`: the `Id` instance is the pure search `findNonce`
  (`LeanPcs.Protocol.Compile.Prover`).
* `isTotalQueryBound_absorb_le`, `isTotalQueryBound_squeeze_le`,
  `isTotalQueryBound_absorbNonce_le`: an absorption queries at most once, a squeeze once, a
  proof-of-work step at most twice; so the search over `fuel` nonces queries at most `2 · fuel`
  times (`isTotalQueryBound_searchM`, `isTotalQueryBound_findNonceBelow`).
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Protocol
open LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rom
open LeanPcs.WhirProver (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash
  searchM findNonceBelow)
open OracleComp OracleSpec

@[expose] public section

/-! ## The `Id` instance is the pure prover -/

section Pure

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

theorem searchM_id (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), searchM (m := Id) F bits sp n count =
      ((List.range' n count).find? fun j ↦ nonceOk F bits sp (nonceOf j)).map nonceOf
  | 0, _ => rfl
  | count + 1, n => by
    rw [List.range'_succ, List.find?_cons]
    show (if nonceOk F bits sp (nonceOf n) then _ else _) = _
    split
    next hp => simp only [hp, Option.map_some]; rfl
    next hp => simp only [hp]; exact searchM_id bits sp count (n + 1)

theorem findNonceBelow_id (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    findNonceBelow (m := Id) F bits sp fuel = findNonce F bits sp fuel := by
  unfold findNonceBelow findNonce
  rw [searchM_id, List.range_eq_range']

end Pure

/-! ## The prover's queries -/

section Queries

/-- An absorption queries at most once. -/
theorem isTotalQueryBound_absorb_le {β : Type} (sp : Sponge) (x : E) (tag : ℕ)
    {g : Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ sp', IsTotalQueryBound (g sp') n) :
    IsTotalQueryBound (Compile.absorb callKeccakF1600 sp x tag >>= g) (n + 1) := by
  rw [absorb_bind]
  split
  · exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · exact (hg _).mono (Nat.le_succ n)

/-- A squeeze queries once. -/
theorem isTotalQueryBound_squeeze_le {β : Type} (sp : Sponge)
    {g : E × Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ r, IsTotalQueryBound (g r) n) :
    IsTotalQueryBound (squeeze callKeccakF1600 sp >>= g) (n + 1) := by
  rcases hs : sp.ground with _ | c
  · rw [squeeze_bind hs]
    exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · rw [squeeze_bind_ground hs]
    exact (hg _).mono (Nat.le_succ n)

/-- A proof-of-work step queries at most twice. -/
theorem isTotalQueryBound_absorbNonce_le {β : Type} (sp : Sponge) (n : E)
    {g : UInt64 × Sponge → OracleComp KeccakCalls β} {c : ℕ}
    (hg : ∀ r, IsTotalQueryBound (g r) c) :
    IsTotalQueryBound (absorbNonce callKeccakF1600 sp n >>= g) (c + 2) := by
  rw [absorbNonce_bind]
  exact isTotalQueryBound_absorb_le _ _ _ fun sp' ↦
    isTotalQueryBound_queryF_bind _ fun st ↦ hg _

theorem isTotalQueryBound_searchM (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), IsTotalQueryBound (searchM callKeccakF1600 bits sp n count) (2 * count)
  | 0, _ => trivial
  | count + 1, n => by
    simp only [searchM]
    rw [show 2 * (count + 1) = 2 * count + 2 by ring]
    refine isTotalQueryBound_absorbNonce_le _ _ fun r ↦ ?_
    split
    · trivial
    · exact isTotalQueryBound_searchM bits sp count (n + 1)

theorem isTotalQueryBound_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    IsTotalQueryBound (findNonceBelow callKeccakF1600 bits sp fuel) (2 * fuel) := by
  unfold findNonceBelow
  exact isTotalQueryBound_searchM bits sp fuel 0

end Queries

end
end LeanPcs.Protocol.Compile
