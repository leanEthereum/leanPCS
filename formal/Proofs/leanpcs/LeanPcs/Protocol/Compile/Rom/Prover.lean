/-
  LeanPcs.Protocol.Compile.Rom.Prover

  The honest prover's proof-of-work search: its `Id` instance, and its queries to the permutation.
-/

module

public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Cost
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash
import LeanPcs.ToMathlib.List
import LeanPcs.Common.MonadMorphism

/-!
# The proof-of-work search against the random oracles

The search (`Spec.Prover.searchM`, `Spec/Prover/Run.lean`) tries the nonces `0, 1, …, fuel - 1` in
order, each absorbed into the sponge with tag `4` and permuted, the permutation's fourth lane checked
(`absorbNonce`).

* `searchM_id`, `findNonceBelow_id`: over `Id`, it is the first nonce that passes (`findNonce`);
* `isTotalQueryBound_absorb_le`, `isTotalQueryBound_squeeze_le`, `isTotalQueryBound_absorbNonce_le`,
  `isTotalQueryBound_searchM`, `isTotalQueryBound_findNonceBelow`: against the oracles, an absorption
  and a squeeze query the permutation at most once, a nonce at most twice, a search of `fuel` nonces at
  most `2 · fuel` times.
-/


open Spec.Verifier.Compile

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol.KeccakHash Spec.Verifier
open LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rom
open Spec.Prover (nonceOf searchM)
open LeanPcs.Protocol (findNonceBelow)
open OracleComp OracleSpec

@[expose] public section

/-! ## Over `Id` -/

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

/-! ## The queries -/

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
