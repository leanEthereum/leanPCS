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

/-- **The slots' degenerate point draws leave a bad edge** (`YCol`: the point draw's last call, `t` a root of `Z_bad`
at the challenge of the chain's first input, or a broken capacity chain) on every outcome in scope. -/
def YHits : Prop := HitsD Glue.BadYAt YCol

/-- **`YHits` holds.** -/
theorem yHits : YHits := hitsY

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

/-- **The degenerate challenges' bound at `badBound2` from bad edges**: degenerate challenges leaving a bad edge
sparse with `2^1439 + L · k`, `k ≤ 2^1283`, and the experiment's calls at most `Q + C`, `C ≤ 2^34`. -/
theorem badBound2_of_hits {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {B : Deployment → EdgeBad} {k C : ℕ} (hk : k ≤ 2 ^ 1283)
    (hB : ∀ d : Deployment, d.shape ∈ shapes → SparseLen (B d) fun L ↦ 2 ^ 1439 + L * k)
    (hC : C ≤ 2 ^ 34) (hcost : ExpCost C) (hH : HitsD Bad B) : BadBound Bad badBound2 := by
  refine BadBound.mono (badBoundCol_le_badBound2 hk) ?_
  intro deployment hd adversary Q hQ hQs
  refine le_trans ?_ (fresh_le_badBoundCol (Q := Q) (k := k) hC)
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr h ↦
    hH deployment hd adversary Q hQ hQs r hr h.1 h.2) ?_
  have hmono : Monotone fun L ↦ 2 ^ 1439 + L * k :=
    fun a b h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine Pr_someBad_le_len (hB deployment hd) hmono _ (hcost deployment hd adversary Q hQ) [] ?_ (fun h ↦ h)
  have : (2 : ℕ) ^ 200 + 2 ^ 34 < 2 ^ 255 := by norm_num
  simp only [List.length_nil, zero_add]
  omega

/-- **The glue's degenerate challenges are bounded by `badBound2`**, given the bus draw's bad edges `Bβ` (sparse with
`2^1438 + L · k`, `k ≤ 2^1282 + 2^1089`) and the experiment's calls. -/
theorem badBound2_of_beta {Bβ : Deployment → EdgeBad} {k C : ℕ} (hk : k ≤ 2 ^ 1282 + 2 ^ 1089)
    (hβ : HitsD Glue.BadBetaAt Bβ)
    (hBβ : ∀ d : Deployment, d.shape ∈ shapes → SparseLen (Bβ d) fun L ↦ 2 ^ 1438 + L * k)
    (hC : C ≤ 2 ^ 34) (hcost : ExpCost C) : BadBound Glue.Bad badBound2 := by
  have hk' : k + 2 ^ 1090 ≤ 2 ^ 1283 := by
    have : (2 : ℕ) ^ 1282 + 2 ^ 1089 + 2 ^ 1090 ≤ 2 ^ 1283 := by norm_num
    omega
  refine badBound2_of_hits hk' (fun d hd ↦ ((hBβ d hd).or (sparse_yCol d)).mono fun L ↦ ?_) hC hcost
    (hβ.or yHits)
  have h2 : (2 : ℕ) ^ 1438 + 2 ^ 1434 ≤ 2 ^ 1439 := by norm_num
  generalize (2 : ℕ) ^ 1438 = a at h2 ⊢
  generalize (2 : ℕ) ^ 1434 = b at h2 ⊢
  generalize (2 : ℕ) ^ 1439 = c at h2 ⊢
  generalize (2 : ℕ) ^ 1090 = d
  nlinarith [Nat.zero_le (L * k), Nat.zero_le (L * d)]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.yHits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.yHits

/-- info: 'Pi1.Complete.Bad.yEdges_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.yEdges_exist

/-- info: 'Pi1.Complete.Bad.badBound2_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound2_of_hits

/-- info: 'Pi1.Complete.Bad.badBound2_of_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound2_of_beta
