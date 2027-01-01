module

public import LeanVM.Protocol.Whir.Sound.Lanes
import LeanVM.Protocol.ToArkLib.Whir.Ood
import LeanVM.Protocol.ToArkLib.Whir.Counting
public import LeanPcs.Protocol.Whir.Sound.Weights
public import LeanPcs.Protocol.Whir.Sound.Tuple
import LeanVM.Protocol.Whir.NovelCode
import LeanVM.Protocol.ToCompPoly.Multilinear
import LeanVM.Protocol.Whir.SubspaceAt
import LeanPcs.Field
import LeanVM.ToMathlib.List
import LeanVM.ToMathlib.Nat
public import LeanVM.Protocol.Whir.Sound.Novel

/-!
# The novel basis

The escapes at the level interface and the verifier's evaluation in the novel basis are
upstream's, in `LeanVM.Protocol.Whir.Sound`. This module keeps the invariant of the loop of
`novelBasis` (`novelBasis_loop`).
-/

namespace LeanPcs.Protocol.Whir.Sound
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-!
## The novel basis in the verifier

`novel_basis` (`crates/verifier/src/whir.rs`, `LeanVM.Protocol.Verifier.novelBasis`) builds the
novel basis at a domain point from the values `Ŵ_i(x)`, doubling the basis at each value. The
doubling is upstream's `LeanVM.Protocol.Whir.Sound.novel_add_two_pow`, `X_(c + 2^k) = X_c Ŵ_k`
for `c < 2^k`, and the result is upstream's `LeanVM.Protocol.Whir.Sound.novelBasis_subspaceAt`.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)

/-! ### Doubling the basis -/

/-- The invariant of `novel_basis`'s loop after `k` values. -/
private theorem novelBasis_loop (x : K) (count : ℕ) : ∀ (n k : ℕ) (L : List K),
    k + n ≤ 64 →
    L = (List.range L.length).map (fun c ↦ novelAt c x) → (L.length = 2 ^ k ∨ count ≤ L.length) →
    ∃ L', ((List.range' k n).map fun i ↦ normVanishingAt i x).foldl (fun basis value ↦
        if count ≤ basis.length then basis else basis ++ basis.map (· * value)) L = L' ∧
      L' = (List.range L'.length).map (fun c ↦ novelAt c x) ∧
      (L'.length = 2 ^ (k + n) ∨ count ≤ L'.length)
  | 0, k, L, _, hL, hlen => ⟨L, rfl, hL, by simpa using hlen⟩
  | n + 1, k, L, hkn, hL, hlen => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    by_cases hc : count ≤ L.length
    · simp only [hc, ↓reduceIte]
      exact novelBasis_loop x count n (k + 1) L (by omega) hL (Or.inr hc) |>.imp
        fun L' h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
    · simp only [hc, ↓reduceIte]
      have hk : L.length = 2 ^ k := hlen.resolve_right hc
      refine novelBasis_loop x count n (k + 1) _ (by omega) ?_ (Or.inl ?_) |>.imp
        fun L' h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
      · rw [List.length_append, List.length_map, hk, List.range_add, List.map_append, List.map_map]
        congr 1
        · rw [← hk]; exact hL
        · conv_lhs => rw [hL, hk, List.map_map]
          refine List.map_congr_left fun i hi ↦ ?_
          simp only [Function.comp_apply]
          rw [show 2 ^ k + i = i + 2 ^ k by omega,
            novelAt_add_two_pow (List.mem_range.mp hi) (by omega)]
      · rw [List.length_append, List.length_map, hk, ← two_mul, ← pow_succ']

end

end

end LeanPcs.Protocol.Whir.Sound
