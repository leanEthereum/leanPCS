-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D; `docs/ZK_PLAIN_WHIR.md` §9.3, Lemma 6; `crates/pcs_claim/src/mask.rs`,
-- `cancel_kernel`).
import MaskKer.Algebra

/-!
# Lemma 6 on the grid: the conditions `KConds` and the three stages

`ZK_PLAIN_WHIR.md` §9.3 for `T`'s layout with partner lanes (the claim point's lane bit `a` is `0`, so the lanes
`a = 1` are invisible to it, and `κ` is invisible to every point with `T`'s slot coordinates). With `c_u = eq(α, u)`:

* **Stage 1** (`N'`, the lanes `a = 1`): `f₁ ≡ 0` modulo `E κ` by three basis lanes of groups `0–3` at every
  position (`stage1a`, (N1)); then the claim's line points `R_1 … R_5` by moves `ν ⊗ H` at the slot `fstar` in the
  lanes `a = 1`, `ν` a `K`-relation of `c` on those lanes (so `f₁` is kept), `H` below `2^11` with `H(P^x)` any value
  ((N2)), the relations spanning the annihilator of `φ^t(c)` (Lemma 4 (c)) and that reaching the line points ((N3))
  (`stage1b`).
* **Stage 2** (`N_κ`): every lane but the three basis lanes interpolates its rows at the query points (any target,
  below `2^11`: `interp`; `⟨X(y), κ⟩ ≠ 0`, (C2)); the basis lanes then cancel `f₁`'s `κ`-part at every position
  (`stage2`), and their rows follow from `f₁ = 0` (`sum_rowv`).
* **Stage 3** (`N_κ ⊗ G`): the out-of-domain points' line points `R^z_0 … R^z_5` by `ν ⊗ G` with `ν` a relation of
  `c` (keeps `f₁`), `G` vanishing at the query points and taking any values at the points' positions ((N4)), the
  effect scaled by `⟨e_z, κ⟩ ≠ 0`, the relations reaching the line points ((N5)) (`stage3`).

`construct` assembles them: for any grid `G₀` that vanishes at the claim point and any row targets `τ`, a grid `ρ ∈ M` with `f₁(G₀ + ρ) = 0`, the rows of `G₀ + ρ` at the query points `τ` on the
lanes of groups `≥ 4` and zero where `τ` is, and `G₀ + ρ` zero at every line point of the claim and of the
out-of-domain points. `τ = 0` is Lemma 6; `τ` a first block at an extra query is (V5)'s construction.
-/

set_option linter.unusedSectionVars false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg

noncomputable section

/-! ## The conditions -/

/-- The slot `(f₀, f₁) = (0, 1)` (weight `Y` in `T`'s layout), where stage 1's moves sit. -/
def fstar : Slot := ![false, true]

/-- **(N3)'s points** in `E^5` (lane bits `1–5`): the claim's line points `R_1 … R_5` (`i < 5`: lane bit `b + 1` at
`α (b + 1)` for `b < i`, else the claim's), then the conjugates `φ^t(α_1, …, α_5)` (`i = 5 + t`). -/
def n3Pt (α L : Fin 6 → E) (i : Fin 8) : Fin 5 → E := fun b ↦
  if i.val < 5 then (if b.val < i.val then α b.succ else L b.succ) else (frob K E)^[i.val - 5] (α b.succ)

/-- **(N5)'s points** in `E^6`: an out-of-domain point's line points `R^z_0 … R^z_5` (`i < 6`), then the conjugates
`φ^t(α)` (`i = 6 + t`). -/
def n5Pt (α L : Fin 6 → E) (i : Fin 9) : Fin 6 → E := fun b ↦
  if i.val < 6 then Lpt α L i.val b else (frob K E)^[i.val - 6] (α b)

/-- **The conditions of Lemma 6** (`ZK_PLAIN_WHIR.md` §9.3, "The bad set"), at the lane challenges `α`, the claim
point `P`, the out-of-domain points `z` and the query points `Qy` (the domain points `K.ofBits π` of the opened
rows), as rank conditions:

* `n1` (N1): three lanes `a = 1` of the groups `0–3` whose weights `c_u` are `K`-independent;
* `n2` (N2): `H ↦ H(P^x)`, `H` below `2^11`, onto `E`;
* `n3` (N3): the claim's line points `R_1 … R_5` and `φ^t(α_{1..5})` have independent `eq` vectors;
* `n4` (N4): `G ↦ (G(z_k^x))_k`, `G` below `2^11` and vanishing at the query points, onto `E^m`;
* `n5` (N5): for each out-of-domain point, its line points `R^z_0 … R^z_5` and `φ^t(α)` have independent `eq`
  vectors;
* `interp`: any values at the query points by a function below `2^11` (`Q`'s points are distinct domain points and
  fewer than `2^11`);
* `k2` (K2'), at partner lanes `α_0 ≠ 0`; `ez`: `⟨e_z, κ⟩ ≠ 0`; `lineP`, `lineZ`: every lane challenge differs from
  the claim points' lane coordinate (each lane line has two points). -/
structure KConds {m nq : ℕ} (α : Fin 6 → E) (P : Fin 28 → E) (z : Fin m → Fin 28 → E) (Qy : Fin nq → K) :
    Prop where
  n1 : ∃ bl : Fin 3 → (Fin 5 → Bool), (∀ i, bl i 2 = false ∧ bl i 3 = false ∧ bl i 4 = false) ∧
    LinearIndependent K (fun i ↦ cubeEq α (Fin.cons true (bl i) : Lane))
  n2 : ∀ e : E, ∃ H : Pos → K, lowSupp H ∧ mleK H (pX P) = e
  n3 : LinearIndependent E (fun i : Fin 8 ↦ cubeEq (n3Pt α (pL P) i))
  n4 : ∀ e : Fin m → E, ∃ G : Pos → K, lowSupp G ∧ (∀ j, laneVal G (Qy j) = 0) ∧ ∀ k, mleK G (pX (z k)) = e k
  n5 : ∀ k, LinearIndependent E (fun i : Fin 9 ↦ cubeEq (n5Pt α (pL (z k)) i))
  interp : ∀ v : K → K, ∃ A : Pos → K, lowSupp A ∧ ∀ j, laneVal A (Qy j) = v (Qy j)
  k2 : α 0 ≠ 0
  ez : ∀ k, eκ (pF (z k)) ≠ 0
  lineP : ∀ b : Fin 6, α b ≠ pL P b
  lineZ : ∀ k (b : Fin 6), α b ≠ pL (z k) b

/-! ## Small facts -/

theorem Lpt_zero (α L : Fin 6 → E) : Lpt α L 0 = L := by funext b; simp [Lpt]

theorem frob_iter_ne_zero {x : E} (hx : x ≠ 0) (t : ℕ) : (frob K E)^[t] x ≠ 0 := by
  intro h
  exact hx (frob_iter_injective (K := K) t (h.trans (frob_iter_zero t).symm))

/-- A lane of groups `0–3` with first bit `1` is not of a group `≥ 4`. -/
theorem not_groupHigh_cons {g : Fin 5 → Bool} (h : g 2 = false ∧ g 3 = false ∧ g 4 = false) :
    ¬ groupHigh (Fin.cons true g : Lane) := by
  rintro (h3 | h4 | h5)
  · have : (Fin.cons true g : Lane) 3 = g 2 := rfl
    rw [this] at h3; simp [h.1] at h3
  · have : (Fin.cons true g : Lane) 4 = g 3 := rfl
    rw [this] at h4; simp [h.2.1] at h4
  · have : (Fin.cons true g : Lane) 5 = g 4 := rfl
    rw [this] at h5; simp [h.2.2] at h5

theorem cubeEq_cons_true (p : Fin 6 → E) (g : Fin 5 → Bool) :
    cubeEq p (Fin.cons true g : Lane) = p 0 * cubeEq (fun b ↦ p b.succ) g := by
  rw [cubeEq_cons]; simp

/-- `Σ_g c_g Σ_i [g = bl i] s_i = Σ_i c_{bl i} s_i`. -/
theorem sum_indicator {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] (c : γ → E) (bl : ι → γ)
    (s : ι → K) : ∑ g, c g * ofK (∑ i, if g = bl i then s i else 0) = ∑ i, ofK (s i) * c (bl i) := by
  simp only [oK_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (bl i) (fun g _ hg ↦ by simp [hg]) (by simp)]
  simp [mul_comm]

/-! ## Stage 1 -/

/-- **Stage 1a**: `f₁ ≡ 0` modulo `E κ` at every position, by three basis lanes `a = 1`. -/
theorem stage1a (α : Fin 6 → E) (bl : Fin 3 → (Fin 5 → Bool))
    (hbl : LinearIndependent K (fun i ↦ cubeEq α (Fin.cons true (bl i) : Lane))) (G₀ : Grid) :
    ∃ S : Pos → Slot → (Fin 5 → Bool) → K, (∀ x f g, (∀ i, g ≠ bl i) → S x f g = 0) ∧
      ∀ x f, f1 α (G₀ + oddGrid S) x f = ofK (κ f) * f1 α (G₀ + oddGrid S) x slot0 := by
  classical
  have hs : ∀ x f, ∃ s : Fin 3 → K, ∑ i, ofK (s i) * cubeEq α (Fin.cons true (bl i) : Lane) =
      -(f1 α G₀ x f - ofK (κ f) * f1 α G₀ x slot0) := fun x f ↦ exists_combo _ hbl _
  choose s hs using hs
  refine ⟨fun x f g ↦ ∑ i, if g = bl i then s x f i else 0, fun x f g hg ↦ ?_, fun x f ↦ ?_⟩
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [hg i]
  · have hS : ∀ f', f1 α (oddGrid fun x f g ↦ ∑ i, if g = bl i then s x f i else 0) x f' =
        -(f1 α G₀ x f' - ofK (κ f') * f1 α G₀ x slot0) := fun f' ↦ by
      rw [f1_oddGrid, sum_indicator (fun g ↦ cubeEq α (Fin.cons true g : Lane)) bl (s x f'), hs]
    rw [f1_add, f1_add, hS, hS, κ_slot0, oK_one]
    ring

/-- **The moves of stage 1b**: `ν ⊗ H` at the slot `fstar` in the lanes `a = 1`. -/
def moveGrid (ν : Fin 3 → (Fin 5 → Bool) → K) (H : Fin 3 → Pos → K) : Pos → Slot → (Fin 5 → Bool) → K :=
  fun x f g ↦ if f = fstar then ∑ i, ν i g * H i x else 0

theorem f1_moveGrid (α : Fin 6 → E) (ν : Fin 3 → (Fin 5 → Bool) → K) (H : Fin 3 → Pos → K)
    (hν : ∀ i, ∑ g, ofK (ν i g) * cubeEq α (Fin.cons true g : Lane) = 0) (x : Pos) (f : Slot) :
    f1 α (oddGrid (moveGrid ν H)) x f = 0 := by
  rw [f1_oddGrid]
  by_cases hf : f = fstar
  · simp only [moveGrid, hf, ite_true, oK_sum, oK_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := hν i
    calc ∑ g, cubeEq α (Fin.cons true g : Lane) * (ofK (ν i g) * ofK (H i x))
        = ofK (H i x) * ∑ g, ofK (ν i g) * cubeEq α (Fin.cons true g : Lane) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  · simp [moveGrid, hf]

theorem lineV_moveGrid (ν : Fin 3 → (Fin 5 → Bool) → K) (H : Fin 3 → Pos → K) (wx : Fin 20 → E)
    (wf : Fin 2 → E) (L : Fin 6 → E) :
    lineV (oddGrid (moveGrid ν H)) wx wf L = cubeEq wf fstar *
      ∑ g, cubeEq L (Fin.cons true g) * ∑ i, ofK (ν i g) * mleK (H i) wx := by
  rw [lineV_oddGrid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single fstar (fun f _ hf ↦ by simp [moveGrid, hf]) (by simp)]
  simp only [moveGrid, ite_true, oK_sum, oK_mul, mleK, mle, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ofK_eq_algebraMap, ofK_eq_algebraMap]
  ring

/-- **Stage 1b**: the claim's line points `R_1 … R_5`, keeping `f₁`. -/
theorem stage1b {α : Fin 6 → E} {P : Fin 28 → E}
    (n2 : ∀ e : E, ∃ H : Pos → K, lowSupp H ∧ mleK H (pX P) = e)
    (n3 : LinearIndependent E (fun i : Fin 8 ↦ cubeEq (n3Pt α (pL P) i))) (k2 : α 0 ≠ 0)
    (hstar : cubeEq (pF P) fstar ≠ 0) (G₁ : Grid) :
    ∃ S : Pos → Slot → (Fin 5 → Bool) → K, (∀ x f g, posHigh x → S x f g = 0) ∧
      (∀ x f, f1 α (oddGrid S) x f = 0) ∧
      ∀ j : Fin 5, lineV (G₁ + oddGrid S) (pX P) (pF P) (Lpt α (pL P) (j.val + 1)) = 0 := by
  classical
  obtain ⟨b, θ, hdec⟩ := exists_rel_decomp
  -- the scaled rows: `eq(R_{j+1}, cons true ·)` and `φ^t(c (cons true ·))`
  set w : (Fin 5 → Bool) → E := fun g ↦ cubeEq α (Fin.cons true g : Lane) with hw
  let sc : Fin 8 → E := fun i ↦ if i.val < 5 then α 0 else (frob K E)^[i.val - 5] (α 0)
  have hsc : ∀ i, sc i ≠ 0 := fun i ↦ by
    simp only [sc]; split_ifs
    · exact k2
    · exact frob_iter_ne_zero k2 _
  let F : Fin 8 → (Fin 5 → Bool) → E := fun i ↦ sc i • cubeEq (n3Pt α (pL P) i)
  have hF : LinearIndependent E F := n3.units_smul fun i ↦ Units.mk0 (sc i) (hsc i)
  have hFline : ∀ (j : Fin 5) g, F (Fin.castLE (by norm_num) j) g =
      cubeEq (Lpt α (pL P) (j.val + 1)) (Fin.cons true g) := by
    intro j g
    have h1 : sc (Fin.castLE (by norm_num) j) = α 0 := by simp [sc, j.isLt]
    have h2 : n3Pt α (pL P) (Fin.castLE (by norm_num) j) = fun b ↦ Lpt α (pL P) (j.val + 1) b.succ := by
      funext b'
      simp only [n3Pt, Fin.val_castLE, j.isLt, ite_true, Lpt, Fin.val_succ]
      by_cases hb : b'.val < j.val
      · simp [hb, show b'.val + 1 < j.val + 1 by omega]
      · simp [hb, show ¬ b'.val + 1 < j.val + 1 by omega]
    have h3 : Lpt α (pL P) (j.val + 1) 0 = α 0 := by simp [Lpt]
    show sc _ • cubeEq (n3Pt α (pL P) _) g = _
    rw [h1, h2, cubeEq_cons_true, h3, smul_eq_mul]
  have hFconj : ∀ (t : Fin 3) g, F ⟨5 + t.val, by omega⟩ g = (frob K E)^[t] (w g) := by
    intro t g
    have h1 : sc ⟨5 + t.val, by omega⟩ = (frob K E)^[t] (α 0) := by
      simp [sc, show 5 + t.val - 5 = t.val by omega]
    have h2 : n3Pt α (pL P) ⟨5 + t.val, by omega⟩ = fun b ↦ (frob K E)^[t] (α b.succ) := by
      funext b'
      simp [n3Pt, show 5 + t.val - 5 = t.val by omega]
    show sc _ • cubeEq (n3Pt α (pL P) _) g = (frob K E)^[t] (cubeEq α (Fin.cons true g))
    rw [h1, h2, cubeEq_cons_true, frob_iter_mul, frob_iter_cubeEq, smul_eq_mul]
  let tgt : Fin 5 → E := fun j ↦ -lineV G₁ (pX P) (pF P) (Lpt α (pL P) (j.val + 1)) * (cubeEq (pF P) fstar)⁻¹
  obtain ⟨ℓ, hℓ⟩ := exists_dot_eq F hF (fun i ↦ if h : i.val < 5 then tgt ⟨i.val, h⟩ else 0)
  have hann : ∀ t : Fin 3, ∑ g, ℓ g * (frob K E)^[t] (w g) = 0 := fun t ↦ by
    have := hℓ ⟨5 + t.val, by omega⟩
    simp only [show ¬ (5 + t.val < 5) by omega, dite_false, hFconj] at this
    rw [← this]; exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
  have hline : ∀ j : Fin 5, ∑ g, cubeEq (Lpt α (pL P) (j.val + 1)) (Fin.cons true g) * ℓ g = tgt j :=
    fun j ↦ by
      have := hℓ (Fin.castLE (by norm_num) j)
      simp only [hFline, Fin.val_castLE, j.isLt, dite_true] at this
      exact this
  obtain ⟨hrel, hdecomp⟩ := hdec w ℓ hann
  choose H hH using fun i : Fin 3 ↦ n2 (b i)
  set ν : Fin 3 → (Fin 5 → Bool) → K := fun i g ↦ trK (K := K) (θ i * ℓ g)
  refine ⟨moveGrid ν H, fun x f g hx ↦ ?_, f1_moveGrid α ν H hrel, fun j ↦ ?_⟩
  · simp only [moveGrid]; split_ifs
    · exact Finset.sum_eq_zero fun i _ ↦ by rw [(hH i).1 x hx, mul_zero]
    · rfl
  · rw [lineV_add, lineV_moveGrid]
    have : ∀ g, ∑ i, ofK (ν i g) * mleK (H i) (pX P) = ℓ g := fun g ↦ by
      rw [hdecomp g]; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hH i).2]
    simp only [this]
    rw [hline j]
    simp only [tgt]
    field_simp
    ring

/-! ## Stage 2 -/

/-- **Stage 2**: the rows of every lane but the basis lanes at the query points (any targets), then `f₁ = 0` by the
basis lanes. -/
theorem stage2 {nq : ℕ} {α : Fin 6 → E} {Qy : Fin nq → K} (bl : Fin 3 → (Fin 5 → Bool))
    (hbl : LinearIndependent K (fun i ↦ cubeEq α (Fin.cons true (bl i) : Lane)))
    (hlow : ∀ i, bl i 2 = false ∧ bl i 3 = false ∧ bl i 4 = false)
    (interp : ∀ v : K → K, ∃ A : Pos → K, lowSupp A ∧ ∀ j, laneVal A (Qy j) = v (Qy j))
    (hc2 : ∀ j, c2 (Qy j) ≠ 0) (G₂ : Grid)
    (hrel : ∀ x f, f1 α G₂ x f = ofK (κ f) * f1 α G₂ x slot0) (τ : K → Lane → K) :
    ∃ A : Pos → Lane → K, (∀ x u, groupHigh u → posHigh x → A x u = 0) ∧
      (∀ x f, f1 α (G₂ + kapGrid A) x f = 0) ∧
      ∀ j u, (∀ i, u ≠ Fin.cons true (bl i)) → rowv (G₂ + kapGrid A) (Qy j) u = τ (Qy j) u := by
  classical
  set BL : Fin 3 → Lane := fun i ↦ Fin.cons true (bl i) with hBL
  choose Aint hAint using fun u : Lane ↦ interp fun y ↦ (τ y u - rowv G₂ y u) * (c2 y)⁻¹
  let A2n : Pos → Lane → K := fun x u ↦ if ∃ i, u = BL i then 0 else Aint u x
  have hs : ∀ x, ∃ s : Fin 3 → K, ∑ i, ofK (s i) * cubeEq α (BL i) =
      -(f1 α G₂ x slot0 + ∑ u, cubeEq α u * ofK (A2n x u)) := fun x ↦ exists_combo _ hbl _
  choose s hs using hs
  let A2b : Pos → Lane → K := fun x u ↦ ∑ i, if u = BL i then s x i else 0
  have hA2b : ∀ x u, (∀ i, u ≠ BL i) → A2b x u = 0 := fun x u hu ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hu i]
  refine ⟨A2n + A2b, fun x u hu hx ↦ ?_, fun x f ↦ ?_, fun j u hu ↦ ?_⟩
  · have hu' : ∀ i, u ≠ BL i := fun i h ↦ not_groupHigh_cons (hlow i) (by rw [h] at hu; exact hu)
    simp only [Pi.add_apply, A2n, hA2b x u hu', add_zero]
    split_ifs with h
    · rfl
    · exact (hAint u).1 x hx
  · rw [f1_add, f1_kapGrid, hrel]
    have : ∑ u, cubeEq α u * ofK ((A2n + A2b) x u) =
        -(f1 α G₂ x slot0 + ∑ u, cubeEq α u * ofK (A2n x u)) + ∑ u, cubeEq α u * ofK (A2n x u) := by
      rw [← hs x, ← sum_indicator (fun u ↦ cubeEq α u) BL (s x)]
      simp only [Pi.add_apply, oK_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [this]; ring
  · rw [rowv_add, rowv_kapGrid]
    have hA : (fun x ↦ (A2n + A2b) x u) = Aint u := by
      funext x
      simp only [Pi.add_apply, A2n, hA2b x u hu, add_zero]
      split_ifs with h
      · obtain ⟨i, hi⟩ := h; exact absurd hi (hu i)
      · rfl
    rw [hA, (hAint u).2 j]
    field_simp [hc2 j]
    ring

/-! ## Stage 3 -/

/-- **Stage 3**: the out-of-domain points' line points, by `ν ⊗ G ⊗ κ`, keeping `f₁` and the rows. -/
theorem stage3 {m nq : ℕ} {α : Fin 6 → E} {P : Fin 28 → E} {z : Fin m → Fin 28 → E} {Qy : Fin nq → K}
    (hK : KConds α P z Qy) (G₃ : Grid) :
    ∃ A : Pos → Lane → K, (∀ x u, posHigh x → A x u = 0) ∧ (∀ x f, f1 α (kapGrid A) x f = 0) ∧
      (∀ j u, rowv (kapGrid A) (Qy j) u = 0) ∧
      ∀ k, ∀ j < 6, lineV (G₃ + kapGrid A) (pX (z k)) (pF (z k)) (Lpt α (pL (z k)) j) = 0 := by
  classical
  obtain ⟨b, θ, hdec⟩ := exists_rel_decomp
  set c : Lane → E := fun u ↦ cubeEq α u with hc
  let tgt : Fin m → Fin 6 → E := fun k j ↦
    -lineV G₃ (pX (z k)) (pF (z k)) (Lpt α (pL (z k)) j.val) * (eκ (pF (z k)))⁻¹
  have hℓ : ∀ k, ∃ ℓ : Lane → E, ∀ i : Fin 9,
      ∑ u, cubeEq (n5Pt α (pL (z k)) i) u * ℓ u = if h : i.val < 6 then tgt k ⟨i.val, h⟩ else 0 :=
    fun k ↦ exists_dot_eq _ (hK.n5 k) _
  choose ℓ hℓ using hℓ
  have hann : ∀ k (t : Fin 3), ∑ u, ℓ k u * (frob K E)^[t] (c u) = 0 := fun k t ↦ by
    have := hℓ k ⟨6 + t.val, by omega⟩
    simp only [show ¬ (6 + t.val < 6) by omega, dite_false] at this
    rw [← this]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hc, frob_iter_cubeEq, mul_comm]
    congr 2
    funext b'
    simp [n5Pt, show 6 + t.val - 6 = t.val by omega]
  have hline : ∀ k (j : Fin 6), ∑ u, cubeEq (Lpt α (pL (z k)) j.val) u * ℓ k u = tgt k j := fun k j ↦ by
    have := hℓ k (Fin.castLE (by norm_num) j)
    simp only [Fin.val_castLE, j.isLt, dite_true] at this
    rw [← this]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2
    funext b'
    simp [n5Pt, j.isLt]
  have hdk := fun k ↦ hdec c (ℓ k) (hann k)
  set ν : Fin m → Fin 3 → Lane → K := fun k i u ↦ trK (K := K) (θ i * ℓ k u)
  choose Gk hGk using fun (p : Fin m × Fin 3) ↦ hK.n4 fun k' ↦ if k' = p.1 then b p.2 else 0
  let A : Pos → Lane → K := fun x u ↦ ∑ p : Fin m × Fin 3, ν p.1 p.2 u * Gk p x
  have hlv : ∀ k u, ∑ x, cubeEq (pX (z k)) x * ofK (A x u) = ℓ k u := fun k u ↦ by
    simp only [A, oK_sum, oK_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ p : Fin m × Fin 3, ∑ x, cubeEq (pX (z k)) x * (ofK (ν p.1 p.2 u) * ofK (Gk p x)) =
        ofK (ν p.1 p.2 u) * (if k = p.1 then b p.2 else 0) := fun p ↦ by
      rw [← (hGk p).2.2 k, mleK, mle, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [ofK_eq_algebraMap, ofK_eq_algebraMap]; ring
    simp only [this, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk']) (by simp)]
    simp only [ite_true]
    exact ((hdk k).2 u).symm
  refine ⟨A, fun x u hx ↦ ?_, fun x f ↦ ?_, fun j u ↦ ?_, fun k j hj ↦ ?_⟩
  · exact Finset.sum_eq_zero fun p _ ↦ by rw [(hGk p).1 x hx, mul_zero]
  · rw [f1_kapGrid]
    refine mul_eq_zero_of_right _ ?_
    simp only [A, oK_sum, oK_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have := (hdk p.1).1 p.2
    calc ∑ u, cubeEq α u * (ofK (ν p.1 p.2 u) * ofK (Gk p x))
        = ofK (Gk p x) * ∑ u, ofK (ν p.1 p.2 u) * c u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hc]; ring
      _ = 0 := by rw [this, mul_zero]
  · rw [rowv_kapGrid]
    refine mul_eq_zero_of_right _ ?_
    simp only [laneVal, A, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have := (hGk p).2.1 j
    simp only [laneVal] at this
    calc ∑ x, ν p.1 p.2 u * Gk p x * prodW (Wx (Qy j)) 1 x
        = ν p.1 p.2 u * ∑ x, Gk p x * prodW (Wx (Qy j)) 1 x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  · rw [lineV_add, lineV_kapGrid]
    simp only [hlv]
    rw [hline k ⟨j, hj⟩]
    simp only [tgt]
    field_simp [hK.ez k]
    ring


/-! ## The construction -/

/-- A sum over lanes vanishing off three distinct lanes is the sum over them. -/
theorem sum_lanes_of_zero {M : Type*} [AddCommMonoid M] (BL : Fin 3 → Lane) (hBL : Function.Injective BL)
    (F : Lane → M) (hF : ∀ u, (∀ i, u ≠ BL i) → F u = 0) : ∑ u, F u = ∑ i, F (BL i) := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h ↦ hBL h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ hF u fun i hi ↦ hu ?_).symm
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩

/-- **Lemma 6 on the grid** (with the row targets of (V5)): for every grid `G₀` vanishing at the claim point and
every row target `τ`, a grid `ρ ∈ M` such that `G₀ + ρ` has `f₁ = 0`, rows `τ` at
the query points on the lanes of groups `≥ 4` and zero at the query points where `τ` is zero, and vanishes at every
lane line point `R_0 … R_5` of the claim and of the out-of-domain points. -/
theorem construct {m nq : ℕ} {α : Fin 6 → E} {P : Fin 28 → E} {z : Fin m → Fin 28 → E} {Qy : Fin nq → K}
    (hK : KConds α P z Qy) (hC1 : eκ (pF P) = 0) (hstar : cubeEq (pF P) fstar ≠ 0) (hP0 : pL P 0 = 0)
    (hc2 : ∀ j, c2 (Qy j) ≠ 0) (G₀ : Grid) (h0 : lineV G₀ (pX P) (pF P) (pL P) = 0)
    (τ : K → Lane → K) :
    ∃ ρ : Grid, InM ρ ∧ (∀ x f, f1 α (G₀ + ρ) x f = 0) ∧
      (∀ j u, groupHigh u → rowv (G₀ + ρ) (Qy j) u = τ (Qy j) u) ∧
      (∀ j, τ (Qy j) = 0 → ∀ u, rowv (G₀ + ρ) (Qy j) u = 0) ∧
      (∀ j < 6, lineV (G₀ + ρ) (pX P) (pF P) (Lpt α (pL P) j) = 0) ∧
      (∀ k, ∀ j < 6, lineV (G₀ + ρ) (pX (z k)) (pF (z k)) (Lpt α (pL (z k)) j) = 0) := by
  classical
  obtain ⟨bl, hlow, hbl⟩ := hK.n1
  obtain ⟨S1, hS1supp, hS1⟩ := stage1a α bl hbl G₀
  obtain ⟨S2, hS2supp, hS2f1, hS2line⟩ := stage1b hK.n2 hK.n3 hK.k2 hstar (G₀ + oddGrid S1)
  have hrel2 : ∀ x f, f1 α (G₀ + oddGrid S1 + oddGrid S2) x f =
      ofK (κ f) * f1 α (G₀ + oddGrid S1 + oddGrid S2) x slot0 := fun x f ↦ by
    rw [f1_add α (G₀ + oddGrid S1) (oddGrid S2), f1_add α (G₀ + oddGrid S1) (oddGrid S2) x slot0, hS2f1,
      hS2f1, add_zero, add_zero]
    exact hS1 x f
  obtain ⟨A2, hA2supp, hA2f1, hA2row⟩ :=
    stage2 bl hbl hlow hK.interp hc2 (G₀ + oddGrid S1 + oddGrid S2) hrel2 τ
  obtain ⟨A3, hA3supp, hA3f1, hA3row, hA3line⟩ :=
    stage3 hK (G₀ + oddGrid S1 + oddGrid S2 + kapGrid A2)
  set G₄ := G₀ + oddGrid S1 + oddGrid S2 + kapGrid A2 + kapGrid A3 with hG₄
  have hG : G₀ + (oddGrid S1 + oddGrid S2 + kapGrid A2 + kapGrid A3) = G₄ := by rw [hG₄]; abel
  set BL : Fin 3 → Lane := fun i ↦ Fin.cons true (bl i) with hBL
  have hBLinj : Function.Injective BL := fun i j h ↦ hbl.injective (by simp only [hBL] at h ⊢; rw [h])
  have hf1 : ∀ x f, f1 α G₄ x f = 0 := fun x f ↦ by
    rw [hG₄, f1_add, hA2f1, hA3f1, add_zero]
  have hrowN : ∀ j u, (∀ i, u ≠ BL i) → rowv G₄ (Qy j) u = τ (Qy j) u := fun j u hu ↦ by
    rw [hG₄, rowv_add, hA2row j u hu, hA3row, add_zero]
  have hgh : ∀ u, groupHigh u → ∀ i, u ≠ BL i := fun u hu i h ↦
    not_groupHigh_cons (hlow i) (by rw [h] at hu; exact hu)
  refine ⟨oddGrid S1 + oddGrid S2 + kapGrid A2 + kapGrid A3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine InM_add (InM_add (InM_add (InM_oddGrid fun x f g hg hx ↦ ?_) (InM_oddGrid fun x f g _ hx ↦
      hS2supp x f g hx)) (InM_kapGrid hA2supp)) (InM_kapGrid fun x u _ hx ↦ hA3supp x u hx)
    exact hS1supp x f g fun i hgi ↦ not_groupHigh_cons (hlow i) (by rw [hgi] at hg; exact hg)
  · intro x f; rw [hG]; exact hf1 x f
  · intro j u hu; rw [hG]; exact hrowN j u (hgh u hu)
  · intro j hτj u
    rw [hG]
    by_cases hu : ∃ i, u = BL i
    · obtain ⟨i₀, rfl⟩ := hu
      have hsum := sum_rowv α G₄ (Qy j)
      simp only [hf1, mul_zero, Finset.sum_const_zero] at hsum
      rw [sum_lanes_of_zero BL hBLinj _ fun u hu ↦ by rw [hrowN j u hu, hτj]; simp] at hsum
      have := Fintype.linearIndependent_iff.1 hbl (fun i ↦ rowv G₄ (Qy j) (BL i)) (by
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, ← ofK_eq_algebraMap, mul_comm])
      exact this i₀
    · push Not at hu
      rw [hrowN j u hu, hτj]; rfl
  · intro j hj
    rw [hG, hG₄, lineV_add, lineV_kapGrid_eq_zero hC1, add_zero, lineV_add, lineV_kapGrid_eq_zero hC1, add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [Lpt_zero, lineV_add, lineV_oddGrid_eq_zero _ _ _ hP0, add_zero, lineV_add,
        lineV_oddGrid_eq_zero _ _ _ hP0, add_zero, h0]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hS2line ⟨j', by omega⟩
  · intro k j hj
    rw [hG, hG₄]
    exact hA3line k j hj

end

end V5zCore.MaskKer
