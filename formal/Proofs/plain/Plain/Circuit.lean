-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The wiring's construction follows
-- `Proofs/membership/Membership/F0/Padded/Deployed.lean` (`sigma5`, `pins5`, `wiring5`).
module

public import Plain.Claims.Accepts
public import Base.Chi.Protocol

/-!
# A circuit on the half domain of `2^22` rows

A circuit is its padded wiring `σ` (`Spec.Plain`). Here:

* **`wiringOf σ hσ`**: for `σ` a permutation of the `2^24` cells (`Spec.Plain.PermOn`), F1's wiring on the cells
  `R' × Fin 4` numbered `4 r + role` (`Plain.idx`): a cell's successor is `σ`'s at its number (`idx_wiringOf`), the
  pins the `V` cells of rows `0 … 7` (`pins_wiringOf`).
* **`PoleCondition σ hσ`**: (P5z) of that wiring (`docs/membership.md` §5): the hypothesis knowledge soundness takes.
* **`cellsOf`**: cells on `R' × Fin 4`, by number (`0` past `2^24`); **`satisfies_of_sat`**: cells satisfying F1's
  `Params.Sat` at a statement's pins, for any F1 wiring whose successors are `σ`'s and whose pin `k` is row `k`, are
  numbered cells satisfying the circuit (`Spec.Plain.Satisfies σ`).
* **`decodeCells`**: the cells plain `W` holds, by number: `X, Y, C, V` of row `r` are `ũ(y), ṽ(y), ṽ(y + 1),
  ũ(y + 1)`, `y = point(2r)`, `ũ, ṽ` the novel-basis polynomials of `W`'s halves; `cellsOf_cells`: F1's cells of
  `readW W`, numbered, are these.
-/

open LeanPCS

@[expose] public section

open Finset

namespace Plain

open Spec.Field Spec.Membership Base.Ntt
open Membership.F1 (Wiring Cell pinCount)

/-! ## The wiring of a padded wiring -/

variable (sigma : Array ℕ)

/-- `σ` on the cells' numbers. -/
theorem plainCells_eq : Spec.Plain.plainCells = 2 ^ 24 := rfl

def sigFin (hσ : Spec.Plain.PermOn sigma) (c : Fin (2 ^ 24)) : Fin (2 ^ 24) :=
  ⟨sigma.getD c 0, by have := hσ.1 c (by rw [plainCells_eq]; exact c.isLt); rwa [plainCells_eq] at this⟩

theorem sigFin_injective (hσ : Spec.Plain.PermOn sigma) : Function.Injective (sigFin sigma hσ) := fun c d h =>
  Fin.ext (hσ.2 c (by rw [plainCells_eq]; exact c.isLt) d (by rw [plainCells_eq]; exact d.isLt) (congrArg Fin.val h))

/-- The pins: rows `0 … 7`. -/
noncomputable def pinsOf : Fin pinCount ↪ R' where
  toFun k := rowE ⟨k.val, by have := k.isLt; unfold pinCount at this; omega⟩
  inj' := fun a b h => Fin.ext (by have := congrArg Fin.val (rowE.injective h); simpa using this)

/-- **F1's wiring of a padded wiring**: `σ` on the cells, the pins the `V` cells of rows `0 … 7`. -/
noncomputable def wiringOf (hσ : Spec.Plain.PermOn sigma) : Wiring R' :=
  ⟨cellE.symm.permCongr (Equiv.ofBijective (sigFin sigma hσ) (sigFin_injective sigma hσ).bijective_of_finite),
    pinsOf⟩

/-- A cell's successor under `wiringOf σ` is `σ`'s at its number. -/
theorem idx_wiringOf (hσ : Spec.Plain.PermOn sigma) (i : Cell R') :
    idx ((wiringOf sigma hσ).σ i) = sigma.getD (idx i) 0 := by
  unfold wiringOf idx
  simp [Equiv.permCongr_apply, sigFin]

/-- Pin `k` of `wiringOf σ` is row `k`. -/
theorem pins_wiringOf (hσ : Spec.Plain.PermOn sigma) (k : Fin pinCount) :
    (wiringOf sigma hσ).pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩ := rfl

/-- **The pole condition (P5z)** of the circuit `σ`: every error term of the half domain's `wiringOf σ` is peeled
(`Membership.F1.Wiring.P5z`, `docs/membership.md` §5; the Rust's `half::peel`, `Spec.Membership.poleConditionHolds`,
decides the same peeling on the numbers). -/
def PoleCondition (hσ : Spec.Plain.PermOn sigma) : Prop := (wiringOf sigma hσ).P5z

/-! ## Cells by number -/

/-- **Cells on `R' × Fin 4`, by number**: cell `c < 2^24` is `cellE.symm c`; `0` past. -/
noncomputable def cellsOf (w : Cell R' → K) (c : ℕ) : K := if h : c < 2 ^ 24 then w (cellE.symm ⟨c, h⟩) else 0

/-- A cell's value, by its number. -/
theorem cellsOf_idx (w : Cell R' → K) (i : Cell R') : cellsOf w (idx i) = w i := by
  unfold cellsOf
  rw [dite_eq_left (show idx i < 2 ^ 24 by have := idx_lt i; omega)]
  congr 1
  apply cellE.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- **Cells satisfying F1's instance satisfy the circuit**: for an F1 wiring whose successors are `σ`'s and whose
pin `k` is row `k`, cells satisfying `Params.Sat` at a statement's pins are, numbered, cells satisfying
`Spec.Plain.Satisfies σ` at its words. -/
theorem satisfies_of_sat (wiring : Wiring R') (hσ : ∀ i, idx (wiring.σ i) = sigma.getD (idx i) 0)
    (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (st : Statement) (w : Cell R' → K) (h : (Claims.params wiring).Sat (Membership.F0.stmtOf st) w) :
    Spec.Plain.Satisfies sigma st.words (cellsOf w) := by
  obtain ⟨hg, hc, hp⟩ := h
  refine ⟨fun r hr' => ?_, fun c hcl => ?_, fun k hk => ?_⟩
  · have hr : r < 2 ^ 22 := hr'
    have e : ∀ j : Fin 4, cellsOf w (4 * r + j) = w (rowE ⟨r, hr⟩, j) := fun j => by
      rw [show 4 * r + (j : ℕ) = idx (rowE ⟨r, hr⟩, j) from (idx_row ⟨r, hr⟩ j).symm, cellsOf_idx]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
    rw [e0, e1, e2, show (4 * r + 3) = 4 * r + ((3 : Fin 4) : ℕ) from rfl, e3]
    have h := hg (rowE ⟨r, hr⟩)
    unfold Chi.gate at h
    unfold Spec.Membership.gateK
    rw [← add_assoc, ← add_assoc]
    exact h
  · obtain ⟨i, rfl⟩ := exists_idx (by rw [plainCells_eq] at hcl; omega)
    rw [← hσ, cellsOf_idx, cellsOf_idx]
    exact hc i
  · have e : idx (wiring.pinCell ⟨k, hk⟩) = 4 * k + 3 := by
      show idx (wiring.pins ⟨k, hk⟩, 3) = _
      rw [hpins, idx_row]
      rfl
    rw [← e, cellsOf_idx]
    exact hp ⟨k, hk⟩

/-! ## The cells plain `W` holds -/

/-- **The cells plain `W` holds, by number**: `X, Y, C, V` of row `r` are `ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)`,
`y = point(2r)`, `ũ, ṽ` the novel-basis polynomials of `W`'s halves (`0` past `2^24`). -/
noncomputable def decodeCells (W : Vector K (2 ^ 24)) (c : ℕ) : K :=
  let u := QuotientSecurity.tablePoly (Claims.uTab W)
  let v := QuotientSecurity.tablePoly (Claims.vTab W)
  let y := point (2 * (c / 4))
  if c < 2 ^ 24 then ![u.eval y, v.eval y, v.eval (y + 1), u.eval (y + 1)] ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩
  else 0

/-- **F1's cells of `readW W`, numbered, are `decodeCells W`.** -/
theorem cellsOf_cells (wiring : Wiring R') (W : Vector K (2 ^ 24)) :
    cellsOf (Membership.F1.cells (Claims.params wiring) (Claims.readW wiring W).1) = decodeCells W := by
  funext c
  unfold cellsOf decodeCells
  by_cases hc : c < 2 ^ 24
  · rw [dite_eq_left hc, ite_eq_left hc]
    set i := cellE.symm ⟨c, hc⟩ with hi
    have hidx : idx i = c := by
      unfold idx; rw [hi, Equiv.apply_symm_apply]
    have e := idx_eq i
    rw [hidx] at e
    have hr : rowIdx i.1 = c / 4 := by have := i.2.isLt; omega
    have hj : (i.2 : ℕ) = c % 4 := by have := i.2.isLt; omega
    have hy : (i.1 : K) = point (2 * (c / 4)) := by rw [← hr, point_rowIdx]
    have h2 : i.2 = ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext hj
    unfold Membership.F1.cells
    rw [hy, h2]
    rfl
  · rw [dite_eq_right hc, ite_eq_right hc]

end Plain

end
