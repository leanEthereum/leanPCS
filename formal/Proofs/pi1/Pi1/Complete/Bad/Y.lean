-- New here: the bound of the slots' degenerate point draws, and of the glue's degenerate challenges.
module

public import Pi1.Complete.Bad.Y.Walk
public import Pi1.Complete.Bad.Y.Edge
public import Pi1.Complete.Bad.Y.Last
public import Pi1.Complete.Bad.Y.Sponge
public import Pi1.Complete.Bad.Y.Hits
public import Pi1.Complete.Bad.Bus.Coll

/-!
# The slots' degenerate point draws, bounded

The deterministic core's degenerate challenges are `Glue.Bad = BadBetaAt ∨ BadYAt`. The second, the slots' point
draw (`Glue.Stages.BadY`: `t` a root of `Z_bad = (y_0 + X)(y_0 + p_0)`, `p_0` Flock's point's first coordinate), leaves
a bad edge of `YCol` on every outcome of the experiment (**`yHits : YHits`**, `hitsY`), and `YCol` is sparse
with `2^1434 + L · 2^1090` (`sparse_yCol`): `p_0` is read off the point draw's own sponge chain, walked back through the
older edges to its first input (`Walk`, `Edge`, `Sponge`, `Last`, `Hits`).

With the bus draw's bad edges (any `HitsD Glue.BadBetaAt Bβ`, `Bβ` sparse with `2^1438 + L · k`,
`k ≤ 2^1282 + 2^1089`: what the binding gives), **`badBound2_of_beta`**: `BadBound Glue.Bad badBound2`, the bound
`Security.Pi1.completenessBound` charges (`badBound2_of_hits`, `HitsD.or`).
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1

/-- **The `y` edges in the form fork GL's `BadYBound` takes**: `YEdge` and the chain breaks `CapOutColl`, sparse with
`2^1437 + L · 2^1281`; a degenerate point draw for the slots leaves one of them, a binding collision (`BindColl`) or a
broken capacity chain (`CapChain`). -/
theorem yEdges_exist : ∃ YE : Deployment → EdgeBad, (∀ d, SparseLen (YE d) fun L ↦ 2 ^ 1437 + L * 2 ^ 1281) ∧
    HitsD Glue.BadYAt fun d E x y ↦ YE d E x y ∨ BindColl E x y ∨ CapChain E x y := by
  refine ⟨fun d E x y ↦ YEdge d.shape E x y ∨ CapOutColl E x y,
    fun d ↦ ((sparse_yEdge d.shape).or sparseLen_capOutColl).mono fun L ↦ ?_, ?_⟩
  · have h1 : (2 : ℕ) ^ 1433 + 2 * 2 ^ 1088 ≤ 2 ^ 1437 := by norm_num
    have h2 : (2 : ℕ) * 2 ^ 1088 ≤ 2 ^ 1281 := by norm_num
    have h3 := Nat.mul_le_mul_left L h2
    generalize (2 : ℕ) ^ 1088 = c at h1 h2 h3 ⊢
    generalize (2 : ℕ) ^ 1433 = a at h1 ⊢
    generalize (2 : ℕ) ^ 1437 = b at h1 ⊢
    generalize (2 : ℕ) ^ 1281 = e at h2 h3 ⊢
    nlinarith
  · intro deployment hd adversary Q hQ hQs r hr hv hbad
    refine SomeBad.mono ?_ (hitsY deployment hd adversary Q hQ hQs r hr hv hbad)
    rintro E x y (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)

/-- Degenerate challenges of either kind leave a bad edge of either kind. -/
theorem HitsD.or {Bad Bad' : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {B B' : Deployment → EdgeBad} (h : HitsD Bad B) (h' : HitsD Bad' B') :
    HitsD (fun g d ch ↦ Bad g d ch ∨ Bad' g d ch) fun d E x y ↦ B d E x y ∨ B' d E x y := by
  intro deployment hd adversary Q hQ hQs r hr hv hbad
  rcases hbad with hb | hb
  · exact SomeBad.mono (fun _ _ _ h ↦ Or.inl h) (h deployment hd adversary Q hQ hQs r hr hv hb)
  · exact SomeBad.mono (fun _ _ _ h ↦ Or.inr h) (h' deployment hd adversary Q hQ hQs r hr hv hb)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.yEdges_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.yEdges_exist
