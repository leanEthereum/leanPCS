module

public import Pi2.Piop.Copy
public import Pi2.Piop.Vanishing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The identity at `t` and the sum by `Q`'s layout

`docs/recursion.md` §6, §7 steps 2–3 (`crates/leanvm/rec/src/pi2/{prover,verifier}.rs`). `Q`'s slots hold
`H = x h'` (below `N`), `q`'s digits (`A`, below `2N`) and `G` (below `N`). With `D = (α + x)(α + σ)`,
`p = P_v + κ` the pushes, `c = c(α)` the public side's sum and `L_0 = Z_V / x`,

`R = c L_0 D + w (α + σ) + p (α + x)`,   `I = D² H + x Z_V D A + x² Z_V³ G + x D R`   (`iPoly`).

**The layout lemma** (`lcOK_of_iPoly`): if `I = 0` then either `α` is a pole or `D(0) ≠ 0`, so `H(0) = 0`, `h' = H/x`
has degree below `N − 1`, `Σ_V h' = 0`, and `I/x = D (D h' + R) + Z_V D A + x Z_V³ G = 0` gives `D h' = R` on `V`;
with `h = h' + c L_0` (`Σ_V L_0 = 1`) that is the state after `α, γ` (`LCOK`). `G` weighs `x² Z_V³`, so it moves neither
`H(0)` nor `h'`.

**The `t` round** (`card_iPoly_eval_eq_zero_le`): `I` has degree at most `4N + 1` (`natDegree_iPoly_le`), so unless it
is zero it vanishes at at most `4N + 1` points `t`. **The claim on `Q`** (`QClaim`, the verifier's identity cleared of
its denominators) is `I(t) = 0` with the true values at `t` (`iPoly_eval_eq_zero_of_qClaim`).
-/

@[expose] public section

namespace Pi2.Piop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2]

/-- `D = (α + x)(α + σ)`. -/
noncomputable def dPoly (σP : F[X]) (α : F) : F[X] := (C α + X) * (C α + σP)

/-- `R = c L_0 D + w (α + σ) + p (α + x)`, `L_0 = Z / x`. -/
noncomputable def rPoly (Z σP wP pP : F[X]) (α c : F) : F[X] :=
  C c * (Z /ₘ X) * dPoly σP α + wP * (C α + σP) + pP * (C α + X)

/-- **The identity's polynomial** `I = D² H + x Z D A + x² Z³ G + x D R`. -/
noncomputable def iPoly (Z σP wP pP H A G : F[X]) (α c : F) : F[X] :=
  dPoly σP α ^ 2 * H + X * Z * dPoly σP α * A + X ^ 2 * Z ^ 3 * G + X * dPoly σP α * rPoly Z σP wP pP α c

omit [CharP F 2] in
theorem iPoly_X_mul (Z σP wP pP h A G : F[X]) (α c : F) :
    iPoly Z σP wP pP (X * h) A G α c = X * (dPoly σP α * (dPoly σP α * h + rPoly Z σP wP pP α c) +
      Z * dPoly σP α * A + X * Z ^ 3 * G) := by
  unfold iPoly
  ring

section Layout

variable {N J : ℕ} {ω : ℕ → F} {Z : F[X]} {σ τ : ℕ → ℕ}

omit [CharP F 2] in
theorem Vanishing.eval_zero (hZ : Vanishing N ω Z) : Z.eval 0 = 0 := by
  have := hZ.eval_omega 0 (by have := hZ.two_le; omega)
  rwa [hZ.omega_zero] at this

omit [CharP F 2] in
theorem Vanishing.X_mul_divX (hZ : Vanishing N ω Z) : X * (Z /ₘ X) = Z := by
  have h := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := Z) (a := (0 : F))).mpr hZ.eval_zero
  simpa using h

omit [CharP F 2] in
theorem Vanishing.divX_eval (hZ : Vanishing N ω Z) {t : F} (ht : t ≠ 0) : (Z /ₘ X).eval t = Z.eval t / t := by
  have h := congrArg (fun p ↦ p.eval t) hZ.X_mul_divX
  simp only [eval_mul, eval_X] at h
  rw [eq_div_iff ht, mul_comm, h]

/-- **The layout lemma**: `I = 0`, for `H` below `N`, gives the state after `α, γ` with the values `w(ω_i)` and the
pushes `p(ω_i)`. -/
theorem lcOK_of_iPoly (hZ : Vanishing N ω Z) (hσ : ∀ i < N, σ i ∈ tags N J τ) {σP : F[X]}
    (hσP : ∀ i < N, σP.eval (ω i) = ω (σ i)) (pub : ℕ → F) {wP pP H A G : F[X]} {α : F}
    (hI : iPoly Z σP wP pP H A G α (cOf ω J τ pub α) = 0) (hH : H.natDegree < N) :
    LCOK ω N σ J τ (fun i ↦ wP.eval (ω i)) (fun i ↦ pP.eval (ω i)) pub α := by
  by_cases hpole : ∃ k ∈ tags N J τ, α = ω k
  · exact Or.inr hpole
  refine Or.inl ?_
  have hα : ∀ k ∈ tags N J τ, α + ω k ≠ 0 := fun k hk h0 ↦ hpole ⟨k, hk, CharTwo.add_eq_zero.mp h0⟩
  have h2N := hZ.two_le
  have hD : ∀ i < N, (dPoly σP α).eval (ω i) ≠ 0 := by
    intro i hi
    unfold dPoly
    simp only [eval_mul, eval_add, eval_C, eval_X]
    rw [hσP i hi]
    exact mul_ne_zero (hα i (Finset.mem_union_left _ (Finset.mem_range.mpr hi))) (hα _ (hσ i hi))
  have hH0 : H.eval 0 = 0 := by
    have h0 := congrArg (fun p ↦ p.eval 0) hI
    simp only [iPoly, eval_add, eval_mul, eval_pow, eval_X, eval_zero] at h0
    have hD0 := hD 0 (by omega)
    rw [hZ.omega_zero] at hD0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hD0)
  obtain ⟨h, rfl⟩ : X ∣ H := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hH0
  have hdeg : h.natDegree + 2 ≤ N := by
    by_cases h0 : h = 0
    · rw [h0, natDegree_zero]; exact h2N
    · rw [natDegree_X_mul h0] at hH; omega
  have hsum := hZ.sum_low h hdeg
  rw [iPoly_X_mul] at hI
  have hQ := (mul_eq_zero.mp hI).resolve_left X_ne_zero
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨fun i ↦ h.eval (ω i) + cOf ω J τ pub α * (Z /ₘ X).eval (ω i), fun i hi ↦ ?_, ?_⟩
  · have hi' := congrArg (fun p ↦ p.eval (ω i)) hQ
    simp only [eval_add, eval_mul, eval_pow, hZ.eval_omega i hi, zero_mul, mul_zero, add_zero,
      zero_pow three_ne_zero, eval_zero] at hi'
    have key := (mul_eq_zero.mp hi').resolve_left (hD i hi)
    unfold rPoly dPoly at key
    simp only [eval_add, eval_mul, eval_C, eval_X, hσP i hi] at key
    linear_combination key - (wP.eval (ω i) * (α + ω (σ i)) + pP.eval (ω i) * (α + ω i)) * h2
  · rw [Finset.sum_add_distrib, hsum, zero_add, ← Finset.mul_sum, hZ.sum_divX, mul_one]

/-! ## The degrees and the `t` round -/

omit [CharP F 2] in
/-- Adding a constant keeps a degree bound. -/
theorem natDegree_C_add_le (α : F) {p : F[X]} {d : ℕ} (hp : p.natDegree ≤ d) : (C α + p).natDegree ≤ d :=
  natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _) hp

omit [CharP F 2] in
/-- `D = (α + x)(α + σ)` has degree at most `N`. -/
theorem natDegree_dPoly_le {σP : F[X]} (hσ : σP.natDegree < N) (α : F) (h1 : 1 ≤ N) :
    (dPoly σP α).natDegree ≤ N := by
  have h1' : (C α + X : F[X]).natDegree ≤ 1 := natDegree_C_add_le α natDegree_X_le
  have h2 : (C α + σP).natDegree ≤ N - 1 := natDegree_C_add_le α (by omega)
  exact (natDegree_mul_le_of_le h1' h2).trans (by omega)

omit [CharP F 2] in
/-- **`I` has degree at most `4N + 1`**, for `w, σ, H, G` below `N`, `A` below `2N`, the pushes at most `3N − 3`. -/
theorem natDegree_iPoly_le (hZ : Vanishing N ω Z) {σP wP pP H A G : F[X]} (hσ : σP.natDegree < N)
    (hw : wP.natDegree < N) (hp : pP.natDegree + 3 ≤ 3 * N) (hh : H.natDegree < N) (ha : A.natDegree < 2 * N)
    (hg : G.natDegree < N) (α c : F) : (iPoly Z σP wP pP H A G α c).natDegree ≤ 4 * N + 1 := by
  have h2N := hZ.two_le
  have hd := natDegree_dPoly_le hσ α (by omega)
  have hz : Z.natDegree ≤ N := hZ.natDegree_eq.le
  have hl : (Z /ₘ X).natDegree ≤ N - 1 := by
    rw [natDegree_divByMonic _ (monic_X), natDegree_X, hZ.natDegree_eq]
  have hX : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
  have hX2 : (X ^ 2 : F[X]).natDegree ≤ 2 := by rw [natDegree_X_pow]
  have hcl : (C c * (Z /ₘ X)).natDegree ≤ N - 1 := (natDegree_C_mul_le _ _).trans hl
  have hs : (C α + σP).natDegree ≤ N - 1 := natDegree_C_add_le α (by omega)
  have hx : (C α + X : F[X]).natDegree ≤ 1 := natDegree_C_add_le α natDegree_X_le
  have hr : (rPoly Z σP wP pP α c).natDegree ≤ 3 * N - 1 := by
    have t1 := natDegree_mul_le_of_le hcl hd
    have t2 := natDegree_mul_le_of_le (Nat.le_sub_one_of_lt hw) hs
    have t3 := natDegree_mul_le_of_le (le_refl pP.natDegree) hx
    unfold rPoly
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans ?_) (t2.trans ?_))
      (t3.trans ?_) <;> omega
  have t1 := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hd) (Nat.le_sub_one_of_lt hh)
  have t2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le hX hz) hd)
    (Nat.le_sub_one_of_lt ha)
  have t3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX2 (natDegree_pow_le_of_le 3 hz))
    (Nat.le_sub_one_of_lt hg)
  have t4 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX hd) hr
  unfold iPoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (t1.trans ?_) (t2.trans ?_)) (t3.trans ?_)) (t4.trans ?_) <;> omega

open Classical in
omit [CharP F 2] in
/-- **The `t` round**: unless `I` is zero, it vanishes at at most `4N + 1` points `t`. -/
theorem card_iPoly_eval_eq_zero_le [Fintype F] (hZ : Vanishing N ω Z) {σP wP pP H A G : F[X]}
    (hσ : σP.natDegree < N) (hw : wP.natDegree < N) (hp : pP.natDegree + 3 ≤ 3 * N) (hh : H.natDegree < N)
    (ha : A.natDegree < 2 * N) (hg : G.natDegree < N) (α c : F) (hne : iPoly Z σP wP pP H A G α c ≠ 0) :
    (univ.filter fun t ↦ (iPoly Z σP wP pP H A G α c).eval t = 0).card ≤ 4 * N + 1 := by
  refine (Finset.card_le_card fun t ht ↦ ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_iPoly_le hZ hσ hw hp hh ha hg α c)))
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  exact (Finset.mem_filter.mp ht).2

/-! ## The claim on `Q` -/

/-- **The claim on `Q` at `t`**, cleared of its denominators: `c_h² H + t Z c_h A + t² Z³ G = t c_h R`, with
`c_h = (α + t)(α + σ')`, `R = c (Z/t) c_h + v_0 (α + σ') + p (α + t)`; `Z = Z_V(t)`, `σ' = σ(t)`, `v_0 = w(t)`,
`p = P_v(t) + κ(t)` and `H, A, G` the slots' values at `t`. -/
def QClaim (Zt t α σ' c v0 pt Ht At Gt : F) : Prop :=
  ((α + t) * (α + σ')) ^ 2 * Ht + t * Zt * ((α + t) * (α + σ')) * At + t ^ 2 * Zt ^ 3 * Gt =
    t * ((α + t) * (α + σ')) * (c * (Zt / t) * ((α + t) * (α + σ')) + v0 * (α + σ') + pt * (α + t))

/-- **The claim on `Q` with the true values is `I(t) = 0`** (`t ≠ 0`). -/
theorem iPoly_eval_eq_zero_of_qClaim (hZ : Vanishing N ω Z) {σP wP pP H A G : F[X]} {α c t : F} (ht : t ≠ 0)
    (hq : QClaim (Z.eval t) t α (σP.eval t) c (wP.eval t) (pP.eval t) (H.eval t) (A.eval t) (G.eval t)) :
    (iPoly Z σP wP pP H A G α c).eval t = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold iPoly rPoly dPoly
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, hZ.divX_eval ht]
  unfold QClaim at hq
  linear_combination hq + (t * ((α + t) * (α + σP.eval t)) * (c * (Z.eval t / t) * ((α + t) * (α + σP.eval t)) +
    wP.eval t * (α + σP.eval t) + pP.eval t * (α + t))) * h2

end Layout

/-- info: 'Pi2.Piop.lcOK_of_iPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.lcOK_of_iPoly

/-- info: 'Pi2.Piop.card_iPoly_eval_eq_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_iPoly_eval_eq_zero_le

/-- info: 'Pi2.Piop.iPoly_eval_eq_zero_of_qClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.iPoly_eval_eq_zero_of_qClaim

end Pi2.Piop

end
