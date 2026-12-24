-- Ported from b928045d:formal/legacy/Kc5/Kc5/Half.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J1; `docs/membership/V5Z_POLES.md` §1, "On `T'`"): on the half domain the
-- identity fixes `h`, and `Σ_{T'} h = A(α) + Y³ B(α)`.
module

public import Membership.F1.Core

@[expose] public section

/-!
# On `T'`, `Σ h = A(α) + Y³ B(α)`

On `Membership.F1.Params` (rows `R'`, `T' = R' ∪ (R' + 1)`): position `y_r + j` (`j ∈ {0, 1}`) carries the copy slot's
`ũ`-cell `ũ(y_r + j)`, the cell `(r, 0)` (`X`) or `(r, 3)` (`V`), and its `ṽ`-cell `ṽ(y_r + j + 1)`, the cell `(r, 2)`
(`C`) or `(r, 1)` (`Y`) (`uCell`, `vCell`, `half::label`; v5c, `docs/night/mgas.md`).
With `D(c) = (α + ℓ c)(α + ℓ σc)`, the identity at a position of `T'`, where `Z'` vanishes, reads

  `h D(u) D(v) = w(u) (ℓ u + ℓ σu) D(v) + w(v) (ℓ v + ℓ σv) D(u) + Y³ [κ D(v) + z]`

(`κ = (Z'/Z_{P'})(y) (ũ(y) + v(y))`, `z = Z_{R'+1}(y) G(y)`, both in `K`). **`sum_eq_A_add_Y3B`**: off the labels,
`Σ_{T'} h = A(α) + Y³ Σ_{T'} (κ / D(u) + z / (D(u) D(v)))`; **`errors_sum_eq`**: when `z` vanishes on `R' + 1`
and `κ` off the pins' positions, that sum is `B(α)` with the errors `ε (row r) = z(y_r)`,
`ε (pin k) = κ(y_k + 1)` (`errOf`). **`sum_eq_A_add_Y3B'`** combines them.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

open Membership.F1 (Wiring Cell Term Params label)

variable {K E : Type*} [Field K] [DecidableEq K] [Field E] [Algebra K E] [CharP E 2]

/-- Position `j` of row `r`: `y_r + j`. -/
def pos (P : Params K) (r : P.R') (j : Fin 2) : K := r.1 + (if j = 0 then 0 else 1)

/-- The `ũ`-cell at position `y_r + j`: `X = ũ(y_r)` (`j = 0`) or `V = ũ(y_r + 1)` (`j = 1`). -/
def uCell (P : Params K) (r : P.R') (j : Fin 2) : Cell P.R' := (r, if j = 0 then 0 else 3)

/-- The `ṽ`-cell the copy slot at `y_r + j` pairs with it, `ṽ(y_r + j + 1)`: `C` (`j = 0`) or `Y` (`j = 1`). -/
def vCell (P : Params K) (r : P.R') (j : Fin 2) : Cell P.R' := (r, if j = 0 then 2 else 1)

/-- `D(c) = (α + ℓ c)(α + ℓ σc)` over `E`. -/
noncomputable def Dc (P : Params K) (α : E) (c : Cell P.R') : E :=
  (α + algebraMap K E (P.ℓ c)) * (α + algebraMap K E (P.ℓ (P.wiring.σ c)))

/-- `ℓ c + ℓ σc` over `E`. -/
noncomputable def Sc (P : Params K) (c : Cell P.R') : E :=
  algebraMap K E (P.ℓ c) + algebraMap K E (P.ℓ (P.wiring.σ c))

/-- **The identity on `T'`** at position `y_r + j`, `Z'` there zero. -/
def IdentityOnT' (P : Params K) (w : Cell P.R' → K) (kap z : K → K) (α Y3 : E) (h : K → E) : Prop :=
  ∀ r j, h (pos P r j) * (Dc P α (uCell P r j) * Dc P α (vCell P r j)) =
    algebraMap K E (w (uCell P r j)) * Sc P (uCell P r j) * Dc P α (vCell P r j) +
      algebraMap K E (w (vCell P r j)) * Sc P (vCell P r j) * Dc P α (uCell P r j) +
        Y3 * (algebraMap K E (kap (pos P r j)) * Dc P α (vCell P r j) + algebraMap K E (z (pos P r j)))

theorem label_X (P : Params K) (r : P.R') : P.ℓ (r, 0) = r.1 := by
  simp [Params.ℓ, label]

theorem label_V (P : Params K) (r : P.R') : P.ℓ (r, 3) = r.1 + 1 := by
  simp [Params.ℓ, label]

/-- `T' = R' ∪ (R' + 1)` sums as the rows' two positions. -/
theorem sum_T' {M : Type*} [AddCommMonoid M] (P : Params K) (f : K → M) :
    ∑ y ∈ P.T', f y = ∑ r : P.R', ∑ j : Fin 2, f (pos P r j) := by
  have hdisj : Disjoint P.R' (P.R'.image (· + 1)) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨r', hr', hr'y⟩ := mem_image.mp hy'
    have : P.ℓ (⟨y, hy⟩, 0) = P.ℓ (⟨r', hr'⟩, 3) := by rw [label_X, label_V]; exact hr'y.symm
    have := congrArg Prod.snd (P.hLabel this)
    simp at this
  unfold Params.T'
  rw [sum_union hdisj, sum_image (fun a _ b _ hab => add_right_cancel hab), ← sum_add_distrib]
  rw [← sum_coe_sort P.R']
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_two]
  simp [pos]

theorem sum_cells {M : Type*} [AddCommMonoid M] (P : Params K) (f : Cell P.R' → M) :
    ∑ c, f c = ∑ r : P.R', ∑ j : Fin 2, (f (uCell P r j) + f (vCell P r j)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_four, Fin.sum_univ_two]
  simp [uCell, vCell]
  abel

theorem Dc_ne_zero (P : Params K) {α : E} (hα : ∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) (c : Cell P.R') :
    Dc P α c ≠ 0 := mul_ne_zero (hα c) (hα _)

/-- `(a + b) / ((α + a)(α + b)) = 1/(α + a) + 1/(α + b)` in characteristic 2. -/
theorem Sc_div_Dc (P : Params K) {α : E} (hα : ∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) (c : Cell P.R') :
    Sc P c * (Dc P α c)⁻¹ =
      (α + algebraMap K E (P.ℓ c))⁻¹ + (α + algebraMap K E (P.ℓ (P.wiring.σ c)))⁻¹ := by
  unfold Sc Dc
  rw [inv_add_inv (hα c) (hα _), div_eq_mul_inv]
  congr 1
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **On `T'` the identity fixes `h`, and `Σ_{T'} h = A(α) + Y³ (κ- and z-part)`.** -/
theorem sum_eq_A_add_Y3B (P : Params K) (w : Cell P.R' → K) (kap z : K → K) (α Y3 : E) (h : K → E)
    (hα : ∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) (hI : IdentityOnT' P w kap z α Y3 h) :
    ∑ y ∈ P.T', h y =
      copySum (fun c => algebraMap K E (P.ℓ c)) P.wiring.σ (fun c => algebraMap K E (w c)) α +
        Y3 * ∑ r : P.R', ∑ j : Fin 2,
          (algebraMap K E (kap (pos P r j)) * (Dc P α (uCell P r j))⁻¹ +
            algebraMap K E (z (pos P r j)) * (Dc P α (uCell P r j) * Dc P α (vCell P r j))⁻¹) := by
  rw [sum_T', copySum, sum_cells, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hu := Dc_ne_zero P hα (uCell P r j)
  have hv := Dc_ne_zero P hα (vCell P r j)
  have hId := hI r j
  rw [← Sc_div_Dc P hα, ← Sc_div_Dc P hα]
  have hh : h (pos P r j) = (algebraMap K E (w (uCell P r j)) * Sc P (uCell P r j) * Dc P α (vCell P r j) +
      algebraMap K E (w (vCell P r j)) * Sc P (vCell P r j) * Dc P α (uCell P r j) +
        Y3 * (algebraMap K E (kap (pos P r j)) * Dc P α (vCell P r j) + algebraMap K E (z (pos P r j)))) *
      (Dc P α (uCell P r j) * Dc P α (vCell P r j))⁻¹ := by
    rw [← hId, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hu hv), mul_one]
  rw [hh]
  field_simp

/-- The errors of the half domain's terms: row `r`'s `z(y_r)`, pin `k`'s `κ(y_k + 1)`. -/
def errOf (P : Params K) (kap z : K → K) : Term P.R' → K
  | .inl r => z r.1
  | .inr k => kap ((P.wiring.pins k).1 + 1)

/-- **The `κ`- and `z`-part is `B(α)`**, when `z` vanishes on `R' + 1` and `κ` on `R'` and off the pins. -/
theorem errors_sum_eq (P : Params K) (kap z : K → K) (α : E)
    (hz : ∀ r : P.R', z (r.1 + 1) = 0) (hk0 : ∀ r : P.R', kap r.1 = 0)
    (hk1 : ∀ r : P.R', (∀ k, P.wiring.pins k ≠ r) → kap (r.1 + 1) = 0) :
    ∑ r : P.R', ∑ j : Fin 2,
        (algebraMap K E (kap (pos P r j)) * (Dc P α (uCell P r j))⁻¹ +
          algebraMap K E (z (pos P r j)) * (Dc P α (uCell P r j) * Dc P α (vCell P r j))⁻¹) =
      errSum (fun c => algebraMap K E (P.ℓ c)) P.wiring.σ (own P.wiring)
        (fun t => algebraMap K E (errOf P kap z t)) α := by
  have hrow : ∀ r : P.R', ∑ j : Fin 2,
      (algebraMap K E (kap (pos P r j)) * (Dc P α (uCell P r j))⁻¹ +
        algebraMap K E (z (pos P r j)) * (Dc P α (uCell P r j) * Dc P α (vCell P r j))⁻¹) =
      algebraMap K E (z r.1) * (Dc P α (r, 0) * Dc P α (r, 2))⁻¹ +
        algebraMap K E (kap (r.1 + 1)) * (Dc P α (r, 3))⁻¹ := fun r => by
    rw [Fin.sum_univ_two]
    simp [pos, uCell, vCell, hz, hk0]
  rw [sum_congr rfl fun r _ => hrow r, sum_add_distrib]
  unfold errSum
  rw [Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    have hne : ((r, 0) : Cell P.R') ≠ (r, 2) := by simp
    simp only [own, errOf, prod_pair hne, Dc]
  · -- the pins: the sum over the rows' `C` positions is the sum over the pins
    have hsub : ∑ r : P.R', algebraMap K E (kap (r.1 + 1)) * (Dc P α (r, 3))⁻¹ =
        ∑ r ∈ univ.image P.wiring.pins, algebraMap K E (kap (r.1 + 1)) * (Dc P α (r, 3))⁻¹ := by
      refine (sum_subset (subset_univ _) fun r _ hr => ?_).symm
      rw [hk1 r fun k hk => hr (mem_image.mpr ⟨k, mem_univ _, hk⟩), map_zero, zero_mul]
    rw [hsub, sum_image fun a _ b _ hab => P.wiring.pins.injective hab]
    refine sum_congr rfl fun k _ => ?_
    simp [own, errOf, Wiring.pinCell, Dc]

/-- **`Σ_{T'} h = A(α) + Y³ B(α)`** (`V5Z_POLES.md` §1). -/
theorem sum_eq_A_add_Y3B' (P : Params K) (w : Cell P.R' → K) (kap z : K → K) (α Y3 : E) (h : K → E)
    (hα : ∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) (hI : IdentityOnT' P w kap z α Y3 h)
    (hz : ∀ r : P.R', z (r.1 + 1) = 0) (hk0 : ∀ r : P.R', kap r.1 = 0)
    (hk1 : ∀ r : P.R', (∀ k, P.wiring.pins k ≠ r) → kap (r.1 + 1) = 0) :
    ∑ y ∈ P.T', h y =
      copySum (fun c => algebraMap K E (P.ℓ c)) P.wiring.σ (fun c => algebraMap K E (w c)) α +
        Y3 * errSum (fun c => algebraMap K E (P.ℓ c)) P.wiring.σ (own P.wiring)
          (fun t => algebraMap K E (errOf P kap z t)) α := by
  rw [sum_eq_A_add_Y3B P w kap z α Y3 h hα hI, errors_sum_eq P kap z α hz hk0 hk1]

open Classical in
/-- **The copy round on the half domain** (`V5Z.md` §3, step 4): under (P5z), `Y³ ∉ K`, `z` zero on `R' + 1`
and `κ` zero on `R'` and off the pins, unless `w` is constant on `σ`'s cycles and every error `errOf` is zero, at
most `n + d` values `α ∈ E` off the labels admit an `h` meeting the identity on `T'` with `Σ_{T'} h = 0`. -/
theorem card_round1_half [CharP K 2] [Fintype E] [DecidableEq E] (P : Params K) (hP : P.P5z)
    (w : Cell P.R' → K) (kap z : K → K)
    (hz : ∀ r : P.R', z (r.1 + 1) = 0) (hk0 : ∀ r : P.R', kap r.1 = 0)
    (hk1 : ∀ r : P.R', (∀ k, P.wiring.pins k ≠ r) → kap (r.1 + 1) = 0)
    {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    (hbad : ¬ ((∀ c, w (P.wiring.σ c) = w c) ∧ ∀ t, errOf P kap z t = 0)) :
    (univ.filter fun α : E => (∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) ∧
        ∃ h : K → E, IdentityOnT' P w kap z α Y3 h ∧ ∑ y ∈ P.T', h y = 0).card ≤
      Fintype.card (Cell P.R') + dCount P.wiring.σ (own P.wiring) := by
  refine le_trans (card_le_card fun α hα => ?_) (card_round1 P.wiring P.hLabel hP w (errOf P kap z) hY hbad)
  obtain ⟨hα, h, hI, hs⟩ := (mem_filter.mp hα).2
  refine mem_filter.mpr ⟨mem_univ _, hα, ?_⟩
  have := sum_eq_A_add_Y3B' P w kap z α Y3 h hα hI hz hk0 hk1
  rw [hs] at this
  exact this.symm

end Membership.F1

end
