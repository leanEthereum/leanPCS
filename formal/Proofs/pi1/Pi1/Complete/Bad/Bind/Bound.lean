-- New here: the binding's quadratic charge within `Security.Pi1.completenessBound`; the point draw from its chain.
module

public import Pi1.Complete.Bad.Bind.Chain
public import Pi1.Complete.Residual
public import Pi1.Complete.Bad.Small

/-!
# The binding's charge within the completeness bound

`badBound_of_binding` bounds the degenerate challenges by `badBoundCol (k + 2^1088)`: `2^-160` a call and
`k + 2^1088` collisions a pair of calls. With at most `2^1283` collisions a pair it is at most `badBound2`, the charge
`Security.Pi1.completenessBound` makes (**`badBoundCol_le_badBound2`**), so `BadBound` at it follows (**`BadBound.mono`**,
**`badBound2_of_binding`**).

**The point draw from its chain** (**`PointChain`**): the honest point draw is the last call of a sponge chain whose
calls are all edges of the final edges. Then `PointQueried` holds up to a broken capacity chain (`CapChain`,
`pointQueried_of_chain`), whose count has a constant part: **`badBound2_of_chain`** is `badBound2_of_binding` with
`PointChain` for `PointQueried`, the bound unchanged. With it, π1-rec4's completeness from the deterministic core, the
binding's facts, the experiment's calls and the openings' bound (**`completeness_of_binding`**).
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1

/-- **`BadBound` is monotone** in its bound. -/
theorem BadBound.mono {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop} {ε ε' : Nat → ℚ}
    (h : ∀ Q, ε Q ≤ ε' Q) (hB : BadBound Bad ε) : BadBound Bad ε' := by
  intro deployment hd adversary Q hQ hQs
  exact (hB deployment hd adversary Q hQ hQs).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast h Q))

/-- **The binding's charge** with at most `2^1283` collisions a pair of calls is within `badBound2`. -/
theorem badBoundCol_le_badBound2 {k : ℕ} (hk : k ≤ 2 ^ 1283) (Q : Nat) : badBoundCol k Q ≤ badBound2 Q := by
  unfold badBoundCol badBound2
  refine add_le_add le_rfl ?_
  have hk' : (k : ℚ) ≤ 2 ^ 1283 := by exact_mod_cast hk
  calc ((Q : ℚ) + 2 ^ 34) ^ 2 * (k : ℚ) / 2 ^ 1599 ≤ ((Q : ℚ) + 2 ^ 34) ^ 2 * 2 ^ 1283 / 2 ^ 1599 := by gcongr
    _ = ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 316 := by ring

/-- **The degenerate challenges' bound at `badBound2`** from the binding's facts, with at most `2^1282 + 2^1089`
collisions a pair of calls. -/
theorem badBound2_of_binding {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace}
    {Col : Deployment → EdgeBad} {k C : ℕ} (hk : k ≤ 2 ^ 1282 + 2 ^ 1089) (hcol : ∀ d, SparseLen (Col d) fun L ↦ L * k)
    (hC : C ≤ 2 ^ 34) (hcost : ExpCost C) (hbus : BusBound bind Col) (hpt : PointQueried Col)
    (hsmall : PulledSmall) : BadBound (Degenerate Core.BadT) badBound2 :=
  BadBound.mono (badBoundCol_le_badBound2 (by
    have : (2 : ℕ) ^ 1282 + 2 ^ 1089 + 2 ^ 1088 ≤ 2 ^ 1283 := by norm_num
    omega)) (badBound_of_binding hcol hC hcost hbus hpt hsmall)

/-! ## The point draw from its sponge chain -/

/-- **The honest point draw is the end of a recorded sponge chain**: on every outcome in scope, the honest point draw's
`t` is the first challenge of the last call `x_n → y_n` (`n ≥ 1`) of a chain of calls all among the final edges,
`x_0` of the zero state's capacity, `x_(i+1)` of `y_i`'s. -/
def PointChain : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → ∀ t, pointAt (gOf r.2) deployment r.1.choice = some t →
        ∃ (n : ℕ) (x y : ℕ → KeccakState), 0 < n ∧ (∀ i ≤ n, (x i, y i) ∈ r.2) ∧ capOf (x 0) = capZero ∧
          (∀ i < n, capOf (x (i + 1)) = capOf (y i)) ∧ chalsOfState 1 (y n) = [t]

/-- **The point draw queried** from its recorded chain, up to a broken capacity chain or the collisions `Col`. -/
theorem pointQueried_of_chain {Col : Deployment → EdgeBad} (h : PointChain) :
    PointQueried fun d E x y ↦ CapChain E x y ∨ Col d E x y := by
  intro deployment hd adversary Q hQ hQs r hr hv t ht
  obtain ⟨n, x, y, hn, hmem, h0, hstep, hy⟩ := h deployment hd adversary Q hQ hQs r hr hv t ht
  rcases chain_or_capChain r.2 x y n hn hmem h0 hstep with hc | ⟨A, E', hr2, e, he, hc⟩
  · exact Or.inl (SomeBad.mono (fun _ _ _ h ↦ Or.inl h) hc)
  · exact Or.inr ⟨A, x n, y n, E', hr2, ⟨e, he, hc⟩, hy⟩

/-- `BusBound` for a larger collision set. -/
theorem BusBound.mono {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace} {Col Col' : Deployment → EdgeBad}
    (h : ∀ d E x y, Col d E x y → Col' d E x y) (hb : BusBound bind Col) : BusBound bind Col' := by
  intro deployment hd adversary Q hQ hQs r hr hv trace bus hbus
  rcases hb deployment hd adversary Q hQ hQs r hr hv trace bus hbus with hc | hc
  · exact Or.inl (SomeBad.mono (h deployment) hc)
  · exact Or.inr hc

/-- **The degenerate challenges' bound at `badBound2`** from the bus draw's binding (collisions `Col`, at most
`2^1282 + 2^1089` a pair of calls), the point draw's recorded chain, the honest trace small and the experiment's
calls. -/
theorem badBound2_of_chain {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace}
    {Col : Deployment → EdgeBad} {k C : ℕ} (hk : k ≤ 2 ^ 1282 + 2 ^ 1089) (hcol : ∀ d, SparseLen (Col d) fun L ↦ L * k)
    (hC : C ≤ 2 ^ 34) (hcost : ExpCost C) (hbus : BusBound bind Col) (hpt : PointChain) (hsmall : PulledSmall) :
    BadBound (Degenerate Core.BadT) badBound2 := by
  have hk' : k + 2 ^ 1089 ≤ 2 ^ 1283 := by
    have : (2 : ℕ) ^ 1282 + 2 ^ 1089 + 2 ^ 1089 ≤ 2 ^ 1283 := by norm_num
    omega
  refine BadBound.mono (badBoundCol_le_badBound2 hk') ?_
  intro deployment hd adversary Q hQ hQs
  refine le_trans ?_ (fresh_le_badBoundCol (Q := Q) (k := k + 2 ^ 1089) hC)
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ _ fun r hr h ↦
    hits_of_binding (Col := fun d E x y ↦ CapChain E x y ∨ Col d E x y)
      (BusBound.mono (fun _ _ _ _ h ↦ Or.inr h) hbus) (pointQueried_of_chain hpt) hsmall deployment hd adversary Q hQ hQs r hr
      h.1 h.2) ?_
  have hB : SparseLen (fun E x y ↦ BetaTEdge bind deployment E x y ∨ (CapChain E x y ∨ Col deployment E x y))
      fun L ↦ 2 ^ 1439 + L * (k + 2 ^ 1089) := by
    refine ((((sparse_betaEdge bind deployment.program).len.or (sparse_tEdge deployment.shape)).or
      (sparseLen_capChain.or (hcol deployment))).mono fun L ↦ ?_)
    have : (2 : ℕ) ^ 1438 + 2 ^ 1434 + 2 ^ 1088 ≤ 2 ^ 1439 := by norm_num
    nlinarith
  have hmono : Monotone fun L ↦ 2 ^ 1439 + L * (k + 2 ^ 1089) :=
    fun a b h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine Pr_someBad_le_len hB hmono _ (hcost deployment hd adversary Q hQ) [] ?_ (fun h ↦ h)
  have : (2 : ℕ) ^ 200 + 2 ^ 34 < 2 ^ 255 := by norm_num
  simp only [List.length_nil, zero_add]
  omega

/-- **π1-rec4's completeness** from the deterministic core at the degenerate challenges (`CoreAccepts`), the bus
draw's binding (collisions `Col`, at most `2^1282 + 2^1089` a pair of calls), the point draw's recorded chain, the
experiment's calls (`ExpCost`, at most `Q + 2^34`) and the openings' bound at the honest run's calls (at most
`2^33`). -/
theorem completeness_of_binding {bind : PermutationEdges KeccakState → Spec.Bytes → Option Trace}
    {Col : Deployment → EdgeBad} {k C C' : ℕ} (hcore : CoreAccepts (Degenerate Core.BadT))
    (hk : k ≤ 2 ^ 1282 + 2 ^ 1089) (hcol : ∀ d, SparseLen (Col d) fun L ↦ L * k) (hC : C ≤ 2 ^ 34)
    (hcost : ExpCost C) (hbus : BusBound bind Col) (hpt : PointChain) (hO : OpeningBounds C') (hC' : C' ≤ 2 ^ 33) :
    Security.Pi1.Completeness :=
  completeness_of_core' hcore (badBound2_of_chain hk hcol hC hcost hbus hpt pulledSmall) hO hC'

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.badBoundCol_le_badBound2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBoundCol_le_badBound2

/-- info: 'Pi1.Complete.Bad.badBound2_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound2_of_binding

/-- info: 'Pi1.Complete.Bad.pointQueried_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.pointQueried_of_chain

/-- info: 'Pi1.Complete.Bad.badBound2_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.badBound2_of_chain

/-- info: 'Pi1.Complete.Bad.completeness_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.completeness_of_binding
