-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3, `PostSwap`): `LeafProgOpen.avg_open` disintegrated over a
-- prover's output, generic in the permutation's state `S`.
import ZK5End.LeafProgOpen

/-!
# Every leaf programmed against the opened ones, after a prover: `avg_post_le`

A prover `P m` (a distribution of outputs `x = (o, E, W)`: its answer `o`, the permutation's own edges `E` and the
programmed ones `W` after it) runs on the mask `m`; then the chains of every leaf (`allChains`) or of the opened ones
only (`openChains`, the leaves `R o`) are programmed in front of `W`, and `post o` runs (`accP`). Averaged over the
masks `m ∈ Fm` (weights `μ`), the prover's outputs and the chain answers `ys` with digests `dg` (uniform weight
`wy`), the two are within **`(Q · β + δ)`** times the weights' mass (`avg_post_le`, both ways), given

* a set `B` of the prover's outputs of mass at most `δ` (`hB`), off which every **class** (the masks weighted by
  `μ m · Pr[P m = x]`) has the opened rows constant (`hrows`) and each unopened leaf's first input unpredictable to
  `p` (`hunpred`): `avg_open` on each class and each value `yr` of the opened answers (`ysSet`);
* `post o` of at most `Q` calls of `π`, `π⁻¹`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

namespace V5z.LeafProg

open MerkleHide
open PcsQuotient.EndToEnd (CloseF)

noncomputable section

variable {S Ω Row Dg X : Type} {N L : ℕ}
variable [DecidableEq S] [Fintype S] [SampleableType S] [DecidableEq Dg]

/-- **`post` accepts** with the programmed edges `V`, from the permutation's edges `E`. -/
def accP (V : PermutationEdges S) (oa : OracleComp (unifSpec + permutationOracleSpec S) Bool)
    (E : PermutationEdges S) : ℝ≥0∞ :=
  Pr{let a ← (simulateQ (pImpl V) oa).run E}[a.1 = true]

theorem accP_le_one (V : PermutationEdges S) (oa : OracleComp (unifSpec + permutationOracleSpec S) Bool)
    (E : PermutationEdges S) : accP V oa E ≤ 1 := prEvent_le_one _

/-- **Pointwise, every leaf against the opened ones.** -/
theorem accP_all_le (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (W : PermutationEdges S) (oa : OracleComp (unifSpec + permutationOracleSpec S) Bool) (E : PermutationEdges S) :
    accP (allChains c row ys ++ W) oa E ≤
      accP (openChains c row ys R ++ W) oa E +
        expCost (pImpl (openChains c row ys R ++ W)) (openCost c row ys R W) oa E :=
  CloseF.prEvent_le (close_run_open c row ys R W oa E) _

/-- **Pointwise, the opened leaves against every one.** -/
theorem accP_open_le (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (W : PermutationEdges S) (oa : OracleComp (unifSpec + permutationOracleSpec S) Bool) (E : PermutationEdges S) :
    accP (openChains c row ys R ++ W) oa E ≤
      accP (allChains c row ys ++ W) oa E +
        expCost (pImpl (openChains c row ys R ++ W)) (openCost c row ys R W) oa E :=
  CloseF.prEvent_le (CloseF.symm (close_run_open c row ys R W oa E)) _

/-! ### One class -/

open Classical in
/-- **The answers with given digests, split by their opened answers** into `ysSet`s. -/
theorem sum_digests_split (c : Chain S Row Dg L) (dg : Fin N → Dg) (R : Finset (Fin N)) (ys₀ : Ys N L S)
    (f : Ys N L S → ℝ≥0∞) :
    ∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), f ys =
      ∑ v ∈ (Finset.univ.filter (fun ys ↦ c.digests ys = dg)).image
          (fun ys i ↦ if i ∈ R then ys i else ys₀ i),
        ∑ ys ∈ ysSet c dg R v, f ys := by
  set key : Ys N L S → Ys N L S := fun ys i ↦ if i ∈ R then ys i else ys₀ i
  rw [← Finset.sum_fiberwise_of_maps_to (g := key)
    (t := (Finset.univ.filter (fun ys ↦ c.digests ys = dg)).image key)
    fun ys hys ↦ Finset.mem_image_of_mem key hys]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨ys₁, -, rfl⟩ := Finset.mem_image.1 hv
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ys
  simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and, key]
  constructor
  · rintro ⟨hd, hk⟩
    refine ⟨hd, fun i hi ↦ ?_⟩
    have := congrFun hk i
    simp only [hi, ite_true] at this
    rw [this, if_pos hi]
  · rintro ⟨hd, hk⟩
    refine ⟨hd, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ R
    · simp only [hi, ite_true]
      rw [hk i hi, if_pos hi]
    · simp only [hi, ite_false]

open Classical in
/-- **One class of the prover's outputs**: the expected cost, averaged over the masks weighted by
`μ m · Pr[P m = x]` and the chain answers with digests `dg`, is at most `Q · β` times the weights' mass. -/
theorem avg_class (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (Fm : Finset Ω) (μ : Ω → ℝ≥0∞) (ν : Ω → ℝ≥0∞) (R : Finset (Fin N)) (p : ℝ≥0∞)
    (hrows : ∀ i ∈ R, ∀ m ∈ Fm, ∀ m' ∈ Fm, ν m ≠ 0 → ν m' ≠ 0 → row m i = row m' i)
    (hunpred : ∀ i ∉ R, ∀ y : S, ∑ m ∈ Fm with c.start (row m i) = y, μ m * ν m ≤
      p * ∑ m ∈ Fm, μ m * ν m)
    (dg : Fin N → Dg) (wy : ℝ≥0∞) (W : PermutationEdges S)
    (oa : OracleComp (unifSpec + permutationOracleSpec S) Bool) (Q : ℕ) (hQ : QueryCostAtMost oa pCost Q)
    (E : PermutationEdges S) :
    ∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), ∑ m ∈ Fm, wy * (μ m * ν m) *
        expCost (pImpl (openChains c (row m) ys R ++ W)) (openCost c (row m) ys R W) oa E ≤
      Q * hybBeta S N L p F * ((∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy) *
        ∑ m ∈ Fm, μ m * ν m) := by
  have : Nonempty S := SampleableType.nonempty S
  set HΩ := Fm.filter fun m ↦ ν m ≠ 0
  set μ' : Ω → ℝ≥0∞ := fun m ↦ μ m * ν m
  have hdrop : ∀ g : Ω → ℝ≥0∞, ∑ m ∈ HΩ, μ' m * g m = ∑ m ∈ Fm, μ' m * g m := fun g ↦
    Finset.sum_filter_of_ne fun m _ hm h0 ↦ hm (by simp [μ', h0])
  have hdrop' : ∑ m ∈ HΩ, μ' m = ∑ m ∈ Fm, μ' m := by simpa using hdrop fun _ ↦ 1
  have hrows' : ∀ i ∈ R, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, row ω i = row ω' i := fun i hi ω hω ω' hω' ↦
    hrows i hi ω (Finset.mem_filter.1 hω).1 ω' (Finset.mem_filter.1 hω').1 (Finset.mem_filter.1 hω).2
      (Finset.mem_filter.1 hω').2
  have hunpred' : ∀ i ∉ R, ∀ y : S, ∑ ω ∈ HΩ with c.start (row ω i) = y, μ' ω ≤ p * ∑ ω ∈ HΩ, μ' ω := by
    intro i hi y
    rw [hdrop']
    refine le_trans (le_of_eq ?_) (hunpred i hi y)
    simp only [HΩ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h0 : ν m = 0 <;> simp [μ', h0]
  set ys₀ : Ys N L S := fun _ _ ↦ Classical.arbitrary S
  set Yd := Finset.univ.filter (fun ys : Ys N L S ↦ c.digests ys = dg)
  set key : Ys N L S → Ys N L S := fun ys i ↦ if i ∈ R then ys i else ys₀ i
  set ec : Ω → Ys N L S → ℝ≥0∞ := fun m ys ↦
    expCost (pImpl (openChains c (row m) ys R ++ W)) (openCost c (row m) ys R W) oa E
  calc ∑ ys ∈ Yd, ∑ m ∈ Fm, wy * (μ m * ν m) * ec m ys
      = ∑ v ∈ Yd.image key, ∑ ys ∈ ysSet c dg R v, ∑ m ∈ HΩ, μ' m * (wy * ec m ys) := by
        rw [sum_digests_split c dg R ys₀]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun ys _ ↦ ?_
        rw [hdrop fun m ↦ wy * ec m ys]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ v ∈ Yd.image key, ∑ θ ∈ HΩ ×ˢ ysSet c dg R v, μ' θ.1 * wy * ec θ.1 θ.2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ys _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ∑ v ∈ Yd.image key, Q * hybBeta S N L p F * ∑ θ ∈ HΩ ×ˢ ysSet c dg R v, μ' θ.1 * wy :=
        Finset.sum_le_sum fun v _ ↦
          avg_open c hnext F hF hfib row R μ' p wy HΩ hrows' hunpred' dg v W oa Q hQ E
    _ = Q * hybBeta S N L p F * ∑ v ∈ Yd.image key, ∑ ys ∈ ysSet c dg R v, ∑ m ∈ HΩ, μ' m * wy := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_comm]
    _ = Q * hybBeta S N L p F * ((∑ ys ∈ Yd, wy) * ∑ m ∈ Fm, μ m * ν m) := by
        rw [← sum_digests_split c dg R ys₀ fun _ ↦ ∑ m ∈ HΩ, μ' m * wy]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ys _ ↦ ?_
        rw [← Finset.sum_mul, hdrop', mul_comm]

/-! ### Over the prover's outputs -/

open Classical in
/-- **The error, summed over the prover's outputs**: `δ` for the bad outputs, `Q · β` a class for the others. -/
theorem avg_err (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (Fm : Finset Ω) (μ : Ω → ℝ≥0∞)
    (P : Ω → ProbComp (X × PermutationEdges S × PermutationEdges S)) (R : X → Finset (Fin N))
    (B : X × PermutationEdges S × PermutationEdges S → Prop) (p δ : ℝ≥0∞)
    (hB : ∑ m ∈ Fm, μ m * Pr{let x ← P m}[B x] ≤ δ * ∑ m ∈ Fm, μ m)
    (hrows : ∀ x, ¬ B x → ∀ i ∈ R x.1, ∀ m ∈ Fm, ∀ m' ∈ Fm, Pr{let y ← P m}[y = x] ≠ 0 →
      Pr{let y ← P m'}[y = x] ≠ 0 → row m i = row m' i)
    (hunpred : ∀ x, ¬ B x → ∀ i ∉ R x.1, ∀ y : S,
      ∑ m ∈ Fm with c.start (row m i) = y, μ m * Pr{let z ← P m}[z = x] ≤
        p * ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x])
    (post : X → OracleComp (unifSpec + permutationOracleSpec S) Bool) (Q : ℕ)
    (hQ : ∀ o, QueryCostAtMost (post o) pCost Q) (dg : Fin N → Dg) (wy : ℝ≥0∞) :
    ∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), ∑ m ∈ Fm, ∑' x,
        wy * (μ m * Pr{let z ← P m}[z = x]) *
          (if B x then 1 else expCost (pImpl (openChains c (row m) ys (R x.1) ++ x.2.2))
            (openCost c (row m) ys (R x.1) x.2.2) (post x.1) x.2.1) ≤
      (Q * hybBeta S N L p F + δ) * ((∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy) *
        ∑ m ∈ Fm, μ m) := by
  set Yd := Finset.univ.filter (fun ys : Ys N L S ↦ c.digests ys = dg)
  set β := Q * hybBeta S N L p F
  set e : X × PermutationEdges S × PermutationEdges S → Ω → Ys N L S → ℝ≥0∞ := fun x m ys ↦
    if B x then 1 else expCost (pImpl (openChains c (row m) ys (R x.1) ++ x.2.2))
      (openCost c (row m) ys (R x.1) x.2.2) (post x.1) x.2.1
  -- the outputs outside
  have hswap : ∑ ys ∈ Yd, ∑ m ∈ Fm, ∑' x, wy * (μ m * Pr{let z ← P m}[z = x]) * e x m ys =
      ∑' x, ∑ ys ∈ Yd, ∑ m ∈ Fm, wy * (μ m * Pr{let z ← P m}[z = x]) * e x m ys := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  have hcls : ∀ x, ∑ ys ∈ Yd, ∑ m ∈ Fm, wy * (μ m * Pr{let z ← P m}[z = x]) * e x m ys ≤
      (if B x then 1 else β) * ((∑ ys ∈ Yd, wy) * ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x]) := by
    intro x
    by_cases hx : B x
    · simp only [e, hx, ite_true, mul_one, one_mul]
      refine le_of_eq ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · simp only [e, hx, ite_false]
      exact avg_class c hnext F hF hfib row Fm μ (fun m ↦ Pr{let z ← P m}[z = x]) (R x.1) p
        (hrows x hx) (hunpred x hx) dg wy x.2.2 (post x.1) Q (hQ x.1) x.2.1
  rw [hswap]
  refine (ENNReal.tsum_le_tsum hcls).trans ?_
  -- sum the classes
  have hsplit : ∀ x, (if B x then 1 else β) * ((∑ ys ∈ Yd, wy) * ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x]) ≤
      (∑ ys ∈ Yd, wy) * (β * ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x] +
        ∑ m ∈ Fm, μ m * (if B x then Pr{let z ← P m}[z = x] else 0)) := by
    intro x
    by_cases hx : B x
    · simp only [hx, ite_true, one_mul]
      gcongr
      exact le_add_self
    · simp only [hx, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
      ring_nf
      exact le_refl _
  refine (ENNReal.tsum_le_tsum hsplit).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have hmass : ∑' x, ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x] = ∑ m ∈ Fm, μ m := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ENNReal.tsum_mul_left, tsum_prEvent_eq_one, mul_one]
  have hbad : ∑' x, ∑ m ∈ Fm, μ m * (if B x then Pr{let z ← P m}[z = x] else 0) =
      ∑ m ∈ Fm, μ m * Pr{let x ← P m}[B x] := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ENNReal.tsum_mul_left, prEvent_eq_tsum_ite]
  rw [hmass, hbad]
  calc (∑ ys ∈ Yd, wy) * (β * ∑ m ∈ Fm, μ m + ∑ m ∈ Fm, μ m * Pr{let x ← P m}[B x])
      ≤ (∑ ys ∈ Yd, wy) * (β * ∑ m ∈ Fm, μ m + δ * ∑ m ∈ Fm, μ m) := by gcongr
    _ = (β + δ) * ((∑ ys ∈ Yd, wy) * ∑ m ∈ Fm, μ m) := by ring

open Classical in
/-- **Every leaf programmed after a prover against the opened ones only**, averaged over the masks, the prover's
outputs and the chain answers with given digests: within `(Q · β + δ)` times the weights' mass, both ways. -/
theorem avg_post_le (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (Fm : Finset Ω) (μ : Ω → ℝ≥0∞)
    (P : Ω → ProbComp (X × PermutationEdges S × PermutationEdges S)) (R : X → Finset (Fin N))
    (B : X × PermutationEdges S × PermutationEdges S → Prop) (p δ : ℝ≥0∞)
    (hB : ∑ m ∈ Fm, μ m * Pr{let x ← P m}[B x] ≤ δ * ∑ m ∈ Fm, μ m)
    (hrows : ∀ x, ¬ B x → ∀ i ∈ R x.1, ∀ m ∈ Fm, ∀ m' ∈ Fm, Pr{let y ← P m}[y = x] ≠ 0 →
      Pr{let y ← P m'}[y = x] ≠ 0 → row m i = row m' i)
    (hunpred : ∀ x, ¬ B x → ∀ i ∉ R x.1, ∀ y : S,
      ∑ m ∈ Fm with c.start (row m i) = y, μ m * Pr{let z ← P m}[z = x] ≤
        p * ∑ m ∈ Fm, μ m * Pr{let z ← P m}[z = x])
    (post : X → OracleComp (unifSpec + permutationOracleSpec S) Bool) (Q : ℕ)
    (hQ : ∀ o, QueryCostAtMost (post o) pCost Q) (dg : Fin N → Dg) (wy : ℝ≥0∞) :
    (∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy * ∑ m ∈ Fm, μ m * ∑' x,
        Pr{let z ← P m}[z = x] * accP (allChains c (row m) ys ++ x.2.2) (post x.1) x.2.1 ≤
      ∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy * ∑ m ∈ Fm, μ m * ∑' x,
        Pr{let z ← P m}[z = x] * accP (openChains c (row m) ys (R x.1) ++ x.2.2) (post x.1) x.2.1 +
      (Q * hybBeta S N L p F + δ) * ((∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy) *
        ∑ m ∈ Fm, μ m)) ∧
    (∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy * ∑ m ∈ Fm, μ m * ∑' x,
        Pr{let z ← P m}[z = x] * accP (openChains c (row m) ys (R x.1) ++ x.2.2) (post x.1) x.2.1 ≤
      ∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy * ∑ m ∈ Fm, μ m * ∑' x,
        Pr{let z ← P m}[z = x] * accP (allChains c (row m) ys ++ x.2.2) (post x.1) x.2.1 +
      (Q * hybBeta S N L p F + δ) * ((∑ ys ∈ Finset.univ.filter (fun ys ↦ c.digests ys = dg), wy) *
        ∑ m ∈ Fm, μ m)) := by
  set Yd := Finset.univ.filter (fun ys : Ys N L S ↦ c.digests ys = dg)
  set e : X × PermutationEdges S × PermutationEdges S → Ω → Ys N L S → ℝ≥0∞ := fun x m ys ↦
    if B x then 1 else expCost (pImpl (openChains c (row m) ys (R x.1) ++ x.2.2))
      (openCost c (row m) ys (R x.1) x.2.2) (post x.1) x.2.1
  have herr := avg_err c hnext F hF hfib row Fm μ P R B p δ hB hrows hunpred post Q hQ dg wy
  -- a pointwise comparison with the error `e` gives the averaged one
  have key : ∀ g₀ g₁ : X × PermutationEdges S × PermutationEdges S → Ω → Ys N L S → ℝ≥0∞,
      (∀ x m ys, g₀ x m ys ≤ g₁ x m ys + e x m ys) →
      ∑ ys ∈ Yd, wy * ∑ m ∈ Fm, μ m * ∑' x, Pr{let z ← P m}[z = x] * g₀ x m ys ≤
        ∑ ys ∈ Yd, wy * ∑ m ∈ Fm, μ m * ∑' x, Pr{let z ← P m}[z = x] * g₁ x m ys +
          (Q * hybBeta S N L p F + δ) * ((∑ ys ∈ Yd, wy) * ∑ m ∈ Fm, μ m) := by
    intro g₀ g₁ hg
    refine le_trans ?_ (add_le_add (le_refl _) herr)
    calc ∑ ys ∈ Yd, wy * ∑ m ∈ Fm, μ m * ∑' x, Pr{let z ← P m}[z = x] * g₀ x m ys
        ≤ ∑ ys ∈ Yd, wy * ∑ m ∈ Fm, μ m * ∑' x, Pr{let z ← P m}[z = x] * (g₁ x m ys + e x m ys) := by
          gcongr with ys _ m _ x
          exact hg x m ys
      _ = _ := by
          simp_rw [mul_add, ENNReal.tsum_add, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun ys _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x ↦ by ring
  refine ⟨key _ _ fun x m ys ↦ ?_, key _ _ fun x m ys ↦ ?_⟩
  · by_cases hx : B x
    · simp only [e, hx, ite_true]
      exact (accP_le_one _ _ _).trans le_add_self
    · simp only [e, hx, ite_false]
      exact accP_all_le c (row m) ys (R x.1) x.2.2 (post x.1) x.2.1
  · by_cases hx : B x
    · simp only [e, hx, ite_true]
      exact (accP_le_one _ _ _).trans le_add_self
    · simp only [e, hx, ite_false]
      exact accP_open_le c (row m) ys (R x.1) x.2.2 (post x.1) x.2.1

end

end V5z.LeafProg

/-- info: 'V5z.LeafProg.avg_post_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.LeafProg.avg_post_le
