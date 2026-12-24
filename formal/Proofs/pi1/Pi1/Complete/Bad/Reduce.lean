-- New here: π1's degenerate challenges' bound from the fresh edges of the lazily sampled permutation.
module

public import Pi1.Complete.Bad.Engine
public import Pi1.Complete.Residual

/-!
# The degenerate challenges' bound from bad edges

`BadBound Bad badBound` (`Pi1/Complete/Core.lean`, `Residual.lean`) asks that, in the experiment against the lazily
sampled permutation, a choice in scope whose challenges at the final edges' function are degenerate has probability at
most `badBound Q = (Q + 2^34) / 2^160`. It follows (**`badBound_of_hits`**) from

* **`Hits Bad B`** (deterministic): on every outcome of the experiment, such a choice leaves a bad edge (`SomeBad B`):
  an edge `(x, y)` drawn when the edges older than it were `E'`, with `B E' x y`;
* **`Sparse B b`**, `b ≤ 2^1439`: each end of an edge leaves at most `b` bad points of the other;
* **`ExpCost C`**, `C ≤ 2^34`: the experiment makes at most `Q + C` calls of `π`, `π⁻¹`;

by the fresh edges' bound (`Pr_someBad_le`): `(Q + C) · b / 2^1599 ≤ (Q + 2^34) / 2^160`.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open LeanVM.Parameters Spec Spec.Pi1 Security.Pi1
open scoped ENNReal

/-- **A degenerate choice leaves a bad edge** on every outcome of the experiment. -/
def Hits (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop) (B : EdgeBad) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → Bad (gOf r.2) deployment r.1.choice → SomeBad B r.2

/-- **The experiment's calls**: at most `Q + C` calls of `π`, `π⁻¹` for an adversary within `Q`. -/
def ExpCost (C : Nat) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → QueryCostAtMost (Rpm.toOracleComp (expI deployment adversary)) permutationCallCost (Q + C)

/-- `2^1439 / 2^1599 = 1 / 2^160`. -/
theorem div_pow_1599 : (2 : ℝ≥0∞) ^ 1439 / 2 ^ 1599 = 1 / 2 ^ 160 := by
  rw [show (1599 : ℕ) = 1439 + 160 from rfl, pow_add, ← mul_one ((2 : ℝ≥0∞) ^ 1439), mul_assoc, one_mul]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

/-- The fresh edges' bound at `Q + C` calls is `badBound Q`. -/
theorem fresh_le_badBound {Q C b : ℕ} (hb : b ≤ 2 ^ 1439) (hC : C ≤ 2 ^ 34) :
    ((Q + C : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 1599) ≤ ENNReal.ofReal (badBound Q) := by
  have h1 : ((Q + C : ℕ) : ℝ≥0∞) ≤ ((Q + 2 ^ 34 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.add_le_add_left hC Q
  have h2 : (b : ℝ≥0∞) / 2 ^ 1599 ≤ 1 / 2 ^ 160 := by
    rw [← div_pow_1599]
    exact ENNReal.div_le_div_right (by exact_mod_cast hb) _
  refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
  unfold badBound
  rw [mul_one_div]
  have e : (((((Q : ℚ) + 2 ^ 34) / 2 ^ 160 : ℚ)) : ℝ) = ((Q + 2 ^ 34 : ℕ) : ℝ) / 2 ^ 160 := by push_cast; ring
  rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **The degenerate challenges' bound from bad edges.** -/
theorem badBound_of_hits {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    {B : EdgeBad} {b C : ℕ} (hB : Sparse B b) (hb : b ≤ 2 ^ 1439) (hC : C ≤ 2 ^ 34) (hcost : ExpCost C)
    (hH : Hits Bad B) : BadBound Bad badBound := by
  intro deployment hd adversary Q hQ hQs
  refine le_trans ?_ (fresh_le_badBound (Q := Q) hb hC)
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr h ↦
    hH deployment hd adversary Q hQ hQs r hr h.1 h.2) ?_
  refine Pr_someBad_le hB _ (hcost deployment hd adversary Q hQ) [] ?_ (fun h ↦ h)
  have : (2 : ℕ) ^ 200 + 2 ^ 34 < 2 ^ 255 := by norm_num
  simp only [List.length_nil, zero_add]
  omega

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.badBound_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound_of_hits
