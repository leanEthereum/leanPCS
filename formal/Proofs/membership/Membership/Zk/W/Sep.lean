module

public import Membership.Zk.W.Basic
public import LeanVM.Pcs.Zk.Alg.Sep

/-!
# Separation on a set of lanes: (N3′) and (N5′)

`docs/membership.md` §6.4: the eight (nine) `eq` vectors of the lines of the claim's (the
out-of-domain) point and the conjugates of the fold challenges stay independent when restricted to
the groups `G` (the lanes `L`), by **triangular separation**: each point has a product
`Π_b (t_b − κ_b)` that is not zero at it, is zero at the points after it, and is supported (as a
function on the cube) in the subset, `κ_b = 1` on the coordinates the support leaves clear.

* `pair_restrict`: a relation of the restricted vectors, paired with such a product.
* `linearIndependent_linePts_restrict`: the points `R_j = (α_{<j}, c_{≥j})`, `j < D`, and `φ^t(α)`
  of `E^D` (`linePts`), restricted to any set of the cube that holds `SepSupp D` (the points whose
  bits `2 … D − 2` are clear, and those with at most one bit set), when every `α_b` is outside `K`,
  no `c_b` is `1`, and no `α_b` is a conjugate of `c_b`. The order: `φ(α)`, `φ²(α)`, `α`, then
  `R_{D−1}`, …, `R_0`.
* `sepSupp_inG`, `sepSupp_inL`: `G` holds `SepSupp 5`, `L` holds `SepSupp 6`.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs.Zk LeanPcs.ZkAlg Finset

/-! ## Pairing restricted relations -/

section Restrict

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {m : ℕ}

/-- The separating product `x ↦ Π_b (x_b − κ_b)` on the cube. -/
def sepProd (κ : Fin m → F) (x : Fin m → Bool) : F := ∏ b, ((if x b then 1 else 0) - κ b)

/-- The separating product is zero at a point with a bit set where `κ` is `1`. -/
theorem sepProd_eq_zero {κ : Fin m → F} {x : Fin m → Bool} {b : Fin m} (hκ : κ b = 1)
    (hx : x b = true) : sepProd κ x = 0 :=
  prod_eq_zero (mem_univ b) (by simp [hx, hκ])

/-- **A relation of the `eq` vectors restricted to `S`, paired with a separating product supported
in `S`**: `Σ_i g_i Π_b (P_{i,b} − κ_b) = 0`. -/
theorem pair_restrict (S : (Fin m → Bool) → Prop) [DecidablePred S] (P : ι → Fin m → F)
    (g : ι → F) (hg : ∑ i, g i • (fun x : {x // S x} ↦ cubeEq (P i) x.val) = 0)
    (κ : Fin m → F) (hκ : ∀ x, ¬ S x → sepProd κ x = 0) :
    ∑ i, g i * ∏ b, (P i b - κ b) = 0 := by
  have hx : ∀ x : {x // S x}, ∑ i, g i * cubeEq (P i) x.val = 0 := fun x ↦ by
    have := congrFun hg x
    simpa [Finset.sum_apply] using this
  have hP : ∀ i, ∏ b, (P i b - κ b) =
      ∑ x : {x // S x}, sepProd κ x.val * cubeEq (P i) x.val := by
    intro i
    have h := mle_prod_sub univ κ (P i)
    unfold mle at h
    rw [← h]
    conv_lhs => rw [← Fintype.sum_subtype_add_sum_subtype S]
    have h0 : ∑ x : {x // ¬ S x}, (∏ b ∈ univ, ((if x.val b then 1 else 0) - κ b)) *
        cubeEq (P i) x.val = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [show (∏ b ∈ univ, ((if x.val b then 1 else 0) - κ b)) = sepProd κ x.val from rfl,
          hκ x.val x.2, zero_mul]
    rw [h0, add_zero]
    rfl
  simp only [hP, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ ↦ ?_
  have : ∑ i, g i * (sepProd κ x.val * cubeEq (P i) x.val) =
      sepProd κ x.val * ∑ i, g i * cubeEq (P i) x.val := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  rw [this, hx x, mul_zero]

/-- **Triangular separation, one point at a time**: in a relation `g` of the `eq` vectors
restricted to `S`, the coefficient of `P i0` is zero when a separating product supported in `S`
is nonzero at `P i0` (`κ` differs from it everywhere) and zero at every other point whose
coefficient is not already known to be zero (`κ` meets it somewhere). -/
theorem coeff_eq_zero_of_sep [DecidableEq ι] (S : (Fin m → Bool) → Prop) [DecidablePred S]
    (P : ι → Fin m → F) (g : ι → F) (hg : ∑ i, g i • (fun x : {x // S x} ↦ cubeEq (P i) x.val) = 0)
    (i0 : ι) (κ : Fin m → F) (hκ : ∀ x, ¬ S x → sepProd κ x = 0) (hd : ∀ b, P i0 b ≠ κ b)
    (ho : ∀ i, i ≠ i0 → g i = 0 ∨ ∃ b, P i b = κ b) : g i0 = 0 := by
  have h := pair_restrict S P g hg κ hκ
  rw [sum_eq_single i0 (fun i _ hi ↦ by
    rcases ho i hi with h | ⟨b, hb⟩
    · rw [h, zero_mul]
    · rw [prod_eq_zero (mem_univ b) (sub_eq_zero.2 hb), mul_zero]) (by simp)] at h
  exact (mul_eq_zero.1 h).resolve_right (prod_ne_zero_iff.2 fun b _ ↦ sub_ne_zero.2 (hd b))

end Restrict

/-! ## The lines against the conjugates, on a set of lanes -/

section Lines

variable {D : ℕ}

/-- **The support of the separating products**: the points of the cube whose bits `2 … D − 2` are
clear, and those with at most one bit set. -/
def SepSupp (D : ℕ) (x : Fin D → Bool) : Prop :=
  (∀ b : Fin D, 2 ≤ b.val → b.val + 2 ≤ D → x b = false) ∨
    ∀ b b' : Fin D, x b = true → x b' = true → b = b'

/-- The separating product of `φ^t(α)`: `c_{D−1}` at the last coordinate (it kills every `R_j`),
`α_0` at coordinate `0` for `t ≠ 0` (it kills `α`), `φ²(α_1)` at coordinate `1` for `t = 1` (it
kills `φ²(α)`), and `1` elsewhere. -/
noncomputable def κC (D : ℕ) (c a : Fin D → E) (t : ℕ) : Fin D → E := fun b ↦
  if b.val + 1 = D then c b
  else if b.val = 0 ∧ t ≠ 0 then a b
  else if b.val = 1 ∧ t = 1 then frob^[2] (a b) else 1

/-- The separating product of `R_j`: `c_{j−1}` at coordinate `j − 1` (it kills `R_{<j}`), `1`
elsewhere. -/
def κP (c : Fin D → E) (j : ℕ) : Fin D → E := fun b ↦ if b.val + 1 = j then c b else 1

/-- An iterate of the Frobenius of an element outside `K` is not `1`. -/
theorem frob_iter_ne_one {x : E} (hx : x ∉ Set.range (algebraMap K E)) (t : ℕ) :
    frob^[t] x ≠ 1 := fun h ↦
  hx ⟨1, by rw [map_one]; exact (frob_iter_injective t (h.trans (frob_iter_one t).symm)).symm⟩

/-- The separating product of `φ^t(α)` is supported in any set holding `SepSupp D`. -/
theorem sepProd_κC_eq_zero (c a : Fin D → E) {S : (Fin D → Bool) → Prop}
    (hS : ∀ x, SepSupp D x → S x) (t : ℕ) (x : Fin D → Bool) (hx : ¬ S x) :
    sepProd (κC D c a t) x = 0 := by
  have h1 : ¬ ∀ b : Fin D, 2 ≤ b.val → b.val + 2 ≤ D → x b = false :=
    fun h ↦ hx (hS x (.inl h))
  push Not at h1
  obtain ⟨b, hb2, hbD, hb⟩ := h1
  refine sepProd_eq_zero (b := b) ?_ (by simpa using hb)
  simp only [κC]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The separating product of `R_j` is supported in any set holding `SepSupp D`. -/
theorem sepProd_κP_eq_zero (c : Fin D → E) {S : (Fin D → Bool) → Prop}
    (hS : ∀ x, SepSupp D x → S x) (j : ℕ) (x : Fin D → Bool) (hx : ¬ S x) :
    sepProd (κP c j) x = 0 := by
  have h1 : ¬ ∀ b b' : Fin D, x b = true → x b' = true → b = b' :=
    fun h ↦ hx (hS x (.inr h))
  push Not at h1
  obtain ⟨b, b', hb, hb', hbb⟩ := h1
  by_cases hj : b.val + 1 = j
  · refine sepProd_eq_zero (b := b') ?_ hb'
    simp only [κP]
    rw [ite_eq_right (fun h ↦ hbb (Fin.ext (by omega)))]
  · refine sepProd_eq_zero (b := b) ?_ hb
    simp only [κP]
    rw [ite_eq_right hj]

/-- The separating product of `φ^t(α)` is not zero at `φ^t(α)`, for `t < 3`. -/
theorem linePts_ne_κC (c a : Fin D → E) (ha : ∀ b, a b ∉ Set.range (algebraMap K E))
    (hc : ∀ b, ¬ IsConjugate (a b) (c b)) (t : Fin 3) (b : Fin D) :
    linePts c a (.inr t) b ≠ κC D c a t b := by
  have hne : ∀ s s', frob^[s] (a b) ≠ frob^[s'] (c b) := iter_ne_iter_of_not_conj (hc b)
  simp only [linePts, κC]
  fin_cases t
  · split_ifs with h1 h2 h3
    · exact hne 0 0
    · exact absurd h2.2 (by decide)
    · exact absurd h3.2 (by decide)
    · exact frob_iter_ne_one (ha b) 0
  · split_ifs with h1 h2 h3
    · exact hne 1 0
    · exact frob_ne_self_of_notMem (ha b)
    · exact frob_iter_ne_succ (ha b) 1
    · exact frob_iter_ne_one (ha b) 1
  · split_ifs with h1 h2 h3
    · exact hne 2 0
    · exact frob_frob_ne_self_of_notMem (ha b)
    · exact absurd h3.2 (by decide)
    · exact frob_iter_ne_one (ha b) 2

/-- The separating product of `φ^t(α)` is zero at every `R_j`: they meet at the last coordinate. -/
theorem linePts_meets_κC (hD : 3 ≤ D) (c a : Fin D → E) (t : ℕ) (j : Fin D) :
    ∃ b, linePts c a (.inl j) b = κC D c a t b := by
  refine ⟨⟨D - 1, by omega⟩, ?_⟩
  simp only [linePts, LeanPcs.ZkAlg.linePt, κC]
  rw [ite_eq_right (by have := j.isLt; omega), ite_eq_left (by omega)]

/-- The separating product of `φ^t(α)`, `t ≠ 0`, is zero at `α`: they meet at coordinate `0`. -/
theorem linePts_zero_meets_κC (hD : 3 ≤ D) (c a : Fin D → E) {t : ℕ} (ht : t ≠ 0) :
    ∃ b, linePts c a (.inr 0) b = κC D c a t b := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp only [linePts, κC]
  rw [ite_eq_right (by omega), ite_eq_left (by simp [ht])]
  rfl

/-- The separating product of `φ(α)` is zero at `φ²(α)`: they meet at coordinate `1`. -/
theorem linePts_two_meets_κC_one (hD : 3 ≤ D) (c a : Fin D → E) :
    ∃ b, linePts c a (.inr 2) b = κC D c a 1 b := by
  refine ⟨⟨1, by omega⟩, ?_⟩
  simp only [linePts, κC]
  rw [ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_left (by simp)]
  rfl

/-- The separating product of `R_j` is not zero at `R_j`. -/
theorem linePts_ne_κP (c a : Fin D → E) (ha : ∀ b, a b ∉ Set.range (algebraMap K E))
    (hc1 : ∀ b, c b ≠ 1) (hc : ∀ b, ¬ IsConjugate (a b) (c b)) (j : Fin D) (b : Fin D) :
    linePts c a (.inl j) b ≠ κP c j.val b := by
  simp only [linePts, LeanPcs.ZkAlg.linePt, κP]
  split_ifs with h1 h2 h2
  · exact iter_ne_iter_of_not_conj (hc b) 0 0
  · exact frob_iter_ne_one (ha b) 0
  · omega
  · exact hc1 b

/-- The separating product of `R_j` is zero at every `R_{j'}`, `j' < j`: they meet at `j − 1`. -/
theorem linePts_meets_κP (c a : Fin D → E) {j j' : Fin D} (h : j'.val < j.val) :
    ∃ b, linePts c a (.inl j') b = κP c j.val b := by
  refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
  simp only [linePts, LeanPcs.ZkAlg.linePt, κP]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- **The lines of `c` against the conjugates of `α`, restricted to a set that holds
`SepSupp D`, are independent** over `E` (`D ≥ 3`), when every `α_b` is outside `K`, no `c_b` is
`1`, and no `α_b` is a conjugate of `c_b`. Triangular separation (`coeff_eq_zero_of_sep`) in the
order `φ(α)`, `φ²(α)`, `α` (by `κC`), then `R_{D−1}`, …, `R_0` (by `κP`). -/
theorem linearIndependent_linePts_restrict (hD : 3 ≤ D) (c a : Fin D → E)
    (ha : ∀ b, a b ∉ Set.range (algebraMap K E)) (hc1 : ∀ b, c b ≠ 1)
    (hc : ∀ b, ¬ IsConjugate (a b) (c b))
    (S : (Fin D → Bool) → Prop) [DecidablePred S] (hS : ∀ x, SepSupp D x → S x) :
    LinearIndependent E (fun i (x : {x // S x}) ↦ cubeEq (linePts c a i) x.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have peelC : ∀ t : Fin 3, (∀ i, i ≠ .inr t → g i = 0 ∨ ∃ b, linePts c a i b = κC D c a t b) →
      g (.inr t) = 0 := fun t ↦
    coeff_eq_zero_of_sep S _ g hg _ _ (sepProd_κC_eq_zero c a hS t) (linePts_ne_κC c a ha hc t)
  have hC1 : g (.inr 1) = 0 := peelC 1 fun i hi ↦ .inr <| by
    rcases i with j | t
    · exact linePts_meets_κC hD c a 1 j
    · fin_cases t
      · exact linePts_zero_meets_κC hD c a one_ne_zero
      · exact absurd rfl hi
      · exact linePts_two_meets_κC_one hD c a
  have hC2 : g (.inr 2) = 0 := peelC 2 fun i hi ↦ by
    rcases i with j | t
    · exact .inr (linePts_meets_κC hD c a 2 j)
    · fin_cases t
      · exact .inr (linePts_zero_meets_κC hD c a two_ne_zero)
      · exact .inl hC1
      · exact absurd rfl hi
  have hC0 : g (.inr 0) = 0 := peelC 0 fun i hi ↦ by
    rcases i with j | t
    · exact .inr (linePts_meets_κC hD c a 0 j)
    · fin_cases t
      · exact absurd rfl hi
      · exact .inl hC1
      · exact .inl hC2
  have hCt : ∀ t, g (.inr t) = 0 := fun t ↦ by
    fin_cases t
    · exact hC0
    · exact hC1
    · exact hC2
  -- `R_{D−1}`, …, `R_0`
  have hPk : ∀ k : ℕ, ∀ j : Fin D, D ≤ j.val + k → g (.inl j) = 0 := by
    intro k
    induction k with
    | zero => intro j hj; have := j.isLt; omega
    | succ k ih =>
      intro j hj
      by_cases hjk : D ≤ j.val + k
      · exact ih j hjk
      refine coeff_eq_zero_of_sep S _ g hg _ _ (sepProd_κP_eq_zero c hS j.val)
        (linePts_ne_κP c a ha hc1 hc j) fun i hi ↦ ?_
      rcases i with j' | t
      · rcases lt_trichotomy j'.val j.val with h | h | h
        · exact .inr (linePts_meets_κP c a h)
        · exact absurd (congrArg Sum.inl (Fin.ext h)) hi
        · exact .inl (ih j' (by omega))
      · exact .inl (hCt t)
  intro i
  rcases i with j | t
  · exact hPk D j (by omega)
  · exact hCt t

end Lines

/-! ## `G` and `L` hold the supports -/

/-- `⟨v⟩` of five bits. -/
theorem bitsToNat_five (v : Fin 5 → Bool) :
    bitsToNat v = (v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat + 8 * (v 3).toNat +
      16 * (v 4).toNat := by
  simp only [bitsToNat, Fin.sum_univ_five]
  simp; ring

/-- **`G` holds the supports of (N3′)'s separating products.** -/
theorem sepSupp_inG (v : Fin 5 → Bool) (h : SepSupp 5 v) : inG v = true := by
  unfold inG gG gD gS
  rw [bitsToNat_five]
  rcases h with h | h
  · have h2 := h 2 (by decide) (by decide)
    have h3 := h 3 (by decide) (by decide)
    rw [h2, h3]
    cases v 0 <;> cases v 1 <;> cases v 4 <;> decide
  · cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      cases h4 : v 4 <;> first
      | decide
      | (exfalso
         first
         | exact absurd (h 0 1 h0 h1) (by decide)
         | exact absurd (h 0 2 h0 h2) (by decide)
         | exact absurd (h 0 3 h0 h3) (by decide)
         | exact absurd (h 1 2 h1 h2) (by decide)
         | exact absurd (h 1 3 h1 h3) (by decide)
         | exact absurd (h 2 3 h2 h3) (by decide)
         | exact absurd (h 2 4 h2 h4) (by decide)
         | exact absurd (h 3 4 h3 h4) (by decide))

/-- **`L` holds the supports of (N5′)'s separating products.** -/
theorem sepSupp_inL (u : Fin 6 → Bool) (h : SepSupp 6 u) : inL u = true := by
  unfold inL
  cases hu : u 0
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    apply sepSupp_inG
    rcases h with h | h
    · refine .inl fun b hb1 hb2 ↦ ?_
      have := h b.succ (by simp; omega) (by simp; omega)
      simpa [Fin.tail] using this
    · exact .inr fun b b' hb hb' ↦ Fin.succ_injective _ (h b.succ b'.succ hb hb')

end Membership.Zk.W

end
