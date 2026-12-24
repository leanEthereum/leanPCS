-- New here: a combined claim's inner product from its relations (π1s3's `comm_start` on the honest stacks).
module

public import Pi1.Complete.Core.Batch.Inner.Sum
public import Pi1.Ids.Combine

/-!
# A combined claim's inner product from its relations

The verifier combines each commitment's relations by `ρ` (`combineE`). By π1s3's `comm_start`, the combined claim's
weight summed against the stack, plus its value, is the `ρ`-combination of the relations' differences (`relDiff`:
`Σ_terms c · ⟨termW, stack⟩ + v`, each term read at its merged point). **`inner_of_relDiffs`**: when every
difference vanishes, the claim's inner product holds (`InnerHolds`). **`relDiff_zero_of`**: a relation's difference
vanishes when each term's inner product is its value `f tm` and the values sum to the relation's value (characteristic
two).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids

theorem eq_of_add_eq_zero_E {a b : E} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
  exact this

theorem powComb_zero (a : List E) (ρ : E) (h : ∀ x ∈ a, x = 0) : powComb a ρ = 0 := by
  unfold powComb
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : a[i] = 0 := h _ (List.getElem_mem i.isLt)
  rw [h0, zero_mul]

/-- **A commitment's combined claim holds of its stack** when every relation's difference vanishes. -/
theorem inner_of_relDiffs (rels : List (Relation E)) (c : Commitment) (ρ : E) (L : StackLayout) (rm : List E)
    (V : ℕ) (a : Array K) (hV : V ≤ 64) (hL : LimbsSmall L)
    (hz : ∀ r ∈ mine rels c, relDiff L rm V (stkOf a) (mergedPoint (mine rels c)) r = 0) :
    InnerHolds V L rm ((combineE rels c ρ).getD zeroClaim) a := by
  have h := comm_start weightAtLinear combineEq rels c ρ L rm V (stkOf a) hV hL
  rw [powComb_zero _ ρ (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hz r hr)] at h
  exact eq_of_add_eq_zero_E h

/-- **A relation's difference vanishes** when each term's coefficient times its inner product (at its merged point)
is `f tm` and the `f tm` sum to the relation's value. -/
theorem relDiff_zero_of (L : StackLayout) (rm : List E) (V : ℕ) (C : ℕ → K) (mp : List E → List E)
    (r : Relation E) (f : Term E → E)
    (hterm : ∀ tm ∈ r.terms, tm.coefficient *
      ∑ u ∈ range (2 ^ V), termW L rm V tm.column (mp tm.point) tm.twist u * stE C L.vars u = f tm)
    (hsum : (r.terms.map f).sum = r.value) : relDiff L rm V C mp r = 0 := by
  unfold relDiff
  rw [List.map_congr_left hterm, hsum, CharTwo.add_self_eq_zero]

end Pi1.Complete

end

/-- info: 'Pi1.Complete.inner_of_relDiffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.inner_of_relDiffs

/-- info: 'Pi1.Complete.relDiff_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.relDiff_zero_of
