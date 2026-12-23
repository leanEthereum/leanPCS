-- Ported from formal/legacy/Kc5Circuit/Kc5Circuit/Deployed.lean: leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc5.Labels
public import Membership.F1.Wiring
public import Membership.F1.Cantor

@[expose] public section

/-!
# The deployed v5c circuit as `Membership.F1.Params`

The half domain of `docs/membership/V5Z.md` §1 and v5c's placement (`docs/night/mgas.md` §2) on the statement's Cantor basis: the rows' points
`R' = span(β₁ … β₂₂) = {B(2r) : r < 2^22}` (`R5`, `Kc5.cantorR'`), `γ = β₂₃`, the cells `R' × Fin 4` numbered `4 r + role` (`cellE`), the wiring
`σ` the padded wiring (`sigP`, `half::padded_sigma`) on those numbers, the pins the `V` cells of anchor rows `0 … 10`
(`deployedParams5`, built by WP-J3's `Kc5.Params.ofCantor5`). Its labels are `half::label`'s (`deployedParams5_ℓ`).

* **`relation_of_sat_deployed5`**: cells satisfying `Params.Sat` at the statement's pinned values spell a secret of
  the statement (the input rows' `V` cells, read `= 1`), by `Kc5Circuit.relation_of_sat5`;
* **`sat_honest_deployed5`**: the honest cells (`Kc5Circuit.cells5`: the circuit's on the used rows, the padding
  rows from `Coins5.pad`) satisfy it, for every padding.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc5Deployed

open Spec.Membership Spec.Membership Kc3Closed Kc3Wiring Kc5Circuit LeanVM.Parameters Finset Membership.F1

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT

/-! ## Rows and cells by number -/

/-- The rows' points `R' = span(β₁ … β₂₂)`, as `Kc5.Params.ofCantor5` takes them on the statement's basis. -/
noncomputable abbrev R5 : Finset K := Kc5.cantorR' cB 22

theorem bitsOf_two_mul (r : ℕ) : bitsOf 23 (2 * r) = (Fin.cons false (bitsOf 22 r) : Fin 23 → Bool) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [bitsOf, Nat.testBit_zero]
  · simp only [bitsOf, Fin.cons_succ, Fin.val_succ]
    rw [Nat.testBit_succ, show 2 * r / 2 = r by omega]

theorem row_mem (r : Fin (2 ^ 22)) : point (2 * (r : ℕ)) ∈ R5 := by
  rw [point_eq_cB (M := 23) (by norm_num) (by have := r.isLt; omega), bitsOf_two_mul]
  exact mem_image_of_mem _ (mem_univ _)

/-- The rows' points by number: row `r` at `B(2r)`. -/
noncomputable def rowE : Fin (2 ^ 22) ≃ R5 :=
  have hinj : Function.Injective (fun r : Fin (2 ^ 22) => (⟨point (2 * (r : ℕ)), row_mem r⟩ : R5)) :=
    fun r r' h => Fin.ext (by
      have := point_injOn (i := 2 * (r : ℕ)) (j := 2 * (r' : ℕ)) (by omega) (by omega) (congrArg Subtype.val h)
      omega)
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, Kc5.card_cantorR' cB (by norm_num)]⟩)

theorem rowE_val (r : Fin (2 ^ 22)) : (rowE r : K) = point (2 * (r : ℕ)) := rfl

/-- A row's number. -/
noncomputable def rowIdx (y : R5) : ℕ := (rowE.symm y : ℕ)

theorem rowIdx_lt (y : R5) : rowIdx y < 2 ^ 22 := (rowE.symm y).isLt

theorem point_rowIdx (y : R5) : point (2 * rowIdx y) = y := by
  have := rowE_val (rowE.symm y)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem rowIdx_rowE (r : Fin (2 ^ 22)) : rowIdx (rowE r) = r := by unfold rowIdx; rw [Equiv.symm_apply_apply]

/-- **The cells by number**: `(y, role) ↦ 4 · rowIdx y + role`. -/
noncomputable def cellE : Cell R5 ≃ Fin (2 ^ 24) :=
  (Equiv.prodCongr rowE.symm (Equiv.refl (Fin 4))).trans (finProdFinEquiv.trans (finCongr (by norm_num)))

/-- A cell's number. -/
noncomputable def idx (i : Cell R5) : ℕ := cellE i

theorem idx_eq (i : Cell R5) : idx i = 4 * rowIdx i.1 + i.2 := by
  unfold idx cellE rowIdx
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, finCongr_apply,
    Fin.val_cast]
  show (i.2 : ℕ) + 4 * (rowE.symm i.1 : ℕ) = _
  ring

theorem idx_lt (i : Cell R5) : idx i < 4 * 2 ^ 22 := by
  have := (cellE i).isLt; unfold idx; norm_num at this ⊢; omega

theorem idx_injective : Function.Injective idx := fun _ _ h => cellE.injective (Fin.ext h)

theorem idx_row (r : Fin (2 ^ 22)) (j : Fin 4) : idx (rowE r, j) = 4 * (r : ℕ) + j := by
  rw [idx_eq, rowIdx_rowE]

theorem exists_idx {c : ℕ} (hc : c < 4 * 2 ^ 22) : ∃ i, idx i = c :=
  ⟨cellE.symm ⟨c, by norm_num at hc ⊢; omega⟩, by unfold idx; rw [Equiv.apply_symm_apply]⟩

/-! ## The wiring -/

theorem sigP_inj {c d : ℕ} (hc : c < 4 * 2 ^ 22) (hd : d < 4 * 2 ^ 22) (h : sigP c = sigP d) : c = d := by
  rw [sigP_eq] at h
  exact sigma_inj _ _ pcell_slots_lt (by rw [prows_size]; exact hc) (by rw [prows_size]; exact hd) h

/-- The padded σ on the cells' numbers. -/
noncomputable def sigFinP (c : Fin (2 ^ 24)) : Fin (2 ^ 24) :=
  ⟨sigP c, by have := sigP_lt (c := c) (by have := c.isLt; norm_num at this ⊢; omega); norm_num at this ⊢; omega⟩

theorem sigFinP_injective : Function.Injective sigFinP := fun c d h =>
  Fin.ext (sigP_inj (by have := c.isLt; norm_num at this ⊢; omega) (by have := d.isLt; norm_num at this ⊢; omega)
    (congrArg Fin.val h))

/-- **The deployed wiring on the half domain's cells**: the padded σ. -/
noncomputable def sigma5 : Equiv.Perm (Cell R5) :=
  cellE.symm.permCongr (Equiv.ofBijective sigFinP sigFinP_injective.bijective_of_finite)

theorem idx_sigma5 (i : Cell R5) : idx (sigma5 i) = sigP (idx i) := by
  unfold sigma5 idx
  simp [Equiv.permCongr_apply, sigFinP]

/-- The pins: anchor rows `0 … 10`. -/
noncomputable def pins5 : Fin pinCount ↪ R5 where
  toFun k := rowE ⟨k.val, by have := k.isLt; unfold pinCount at this; omega⟩
  inj' := fun a b h => Fin.ext (by have := congrArg Fin.val (rowE.injective h); simpa using this)

/-- **The deployed wiring.** -/
noncomputable def wiring5 : Wiring R5 := ⟨sigma5, pins5⟩

theorem idx_pinCell (k : Fin pinCount) : idx (wiring5.pinCell k) = 4 * (k : ℕ) + 3 := by
  show idx (rowE ⟨k.val, _⟩, 3) = _
  rw [idx_row]; rfl

/-! ## The labels and the instance -/

theorem label_eq_halfLabel (i : Cell R5) : Membership.F1.label (R' := R5) gammaH i = halfLabel (idx i) := by
  rw [idx_eq, halfLabel_row _ _ i.2.isLt, point_rowIdx]
  unfold Membership.F1.label
  obtain ⟨y, j⟩ := i
  fin_cases j <;> simp

/-- **The deployed instance on the half domain**: `Kc5.Params.ofCantor5` on the statement's basis, `2^22` rows, the
padded wiring. -/
noncomputable def deployedParams5 : Params K := Kc5.Params.ofCantor5 cB 22 (by norm_num) wiring5

/-- Its labels are `half::label`'s. -/
theorem deployedParams5_ℓ (i : Cell R5) : deployedParams5.ℓ i = halfLabel (idx i) := label_eq_halfLabel i

/-! ## The relation -/

/-- The statement's pinned values: its eight words, then `0`, `1`, `3`. -/
def stmtOf (s : Statement) : Params.Stmt K := fun k => anchorValues s.words k.val

/-- The values of the cells' numbers, in `E`. -/
noncomputable def wIdx (w : Cell R5 → K) (c : ℕ) : E :=
  if hc : c < 4 * 2 ^ 22 then ofK (w (cellE.symm ⟨c, by norm_num at hc ⊢; omega⟩)) else 0

theorem wIdx_idx (w : Cell R5 → K) (i : Cell R5) : wIdx w (idx i) = ofK (w i) := by
  unfold wIdx
  rw [dif_pos (idx_lt i)]
  congr 2
  apply cellE.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem kc3_gate_ofK (x y c v : K) : Kc3.gate (ofK x) (ofK y) (ofK c) (ofK v) = ofK (gate x y c v) := by
  simp only [Kc3.gate, gate, LeanVM.Parameters.ofK_add, LeanVM.Parameters.ofK_mul]

/-- The input bits read off cells: input row `r`'s `V` cell `= 1`. -/
noncomputable def inputBits (w : Cell R5 → K) : List Bool :=
  (membershipT 22).inputs.toList.map fun r => decide (wIdx w (4 * r + 3) = 1)

/-- **Cells satisfying the deployed v5z instance spell a secret**: for the statement's pinned values, the input
rows' `V` cells, read `= 1`, are a secret of `s`. -/
theorem relation_of_sat_deployed5 (s : Statement) (w : Cell R5 → K)
    (h : deployedParams5.Sat (stmtOf s) w) : Relation s (secretOfInputs (inputBits w)) := by
  obtain ⟨hg, hc, hp⟩ := h
  refine relation_of_sat5 (fun r hr => ?_) (fun c hcl => ?_) (fun k hk => ?_)
  · have hr' : r < 2 ^ 22 := lt_of_lt_of_le hr (usedR_le.trans (Nat.sub_le _ _))
    have e : ∀ j : Fin 4, wIdx w (4 * r + j) = ofK (w (rowE ⟨r, hr'⟩, j)) := fun j => by
      rw [← wIdx_idx, idx_row]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
    rw [e0, e1, e2, show (4 * r + 3) = 4 * r + ((3 : Fin 4) : ℕ) from rfl, e3, kc3_gate_ofK]
    exact (congrArg ofK (hg (rowE ⟨r, hr'⟩))).trans ofK_zero
  · obtain ⟨i, rfl⟩ := exists_idx hcl
    rw [← idx_sigma5, wIdx_idx, wIdx_idx]
    exact congrArg ofK (hc i)
  · have := idx_pinCell ⟨k, hk⟩
    rw [← this, wIdx_idx]
    exact congrArg ofK (hp ⟨k, hk⟩)

/-! ## The honest cells -/

/-- The padding of `Coins5`: the `k`-th padding row's `(X, Y, C)` words (`0` past `padRows`). -/
def padAt (pad : Fin V5zCore.padRows → K × K × K) (k : ℕ) : K × K × K :=
  if h : k < V5zCore.padRows then pad ⟨k, h⟩ else 0

/-- **The honest cells on the instance**: `Kc5Circuit.cells5` at each cell's number. -/
noncomputable def honestCells5 (w : Secret) (pad : Fin V5zCore.padRows → K × K × K) : Cell R5 → K :=
  fun i => cells5 w (padAt pad) (idx i)

theorem ofK_injective : Function.Injective (ofK : K → E) := (algebraMap K E).injective

/-- **The honest cells satisfy the deployed v5z instance**, for the statement the secret proves and every
padding. -/
theorem sat_honest_deployed5 {s : Statement} {w : Secret} (h : Relation s w)
    (pad : Fin V5zCore.padRows → K × K × K) : deployedParams5.Sat (stmtOf s) (honestCells5 w pad) := by
  obtain ⟨hg, hc, hp⟩ := sat_honest5 h (padAt pad)
  refine ⟨fun y => ?_, fun i => ?_, fun k => ?_⟩
  · apply ofK_injective
    rw [ofK_zero, ← kc3_gate_ofK]
    have e : ∀ j : Fin 4, ofK (honestCells5 w pad (y, j)) = wH5 w (padAt pad) (4 * rowIdx y + j) := fun j => by
      unfold honestCells5 wH5; rw [idx_eq]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 : ofK (honestCells5 w pad (y, 3)) = wH5 w (padAt pad) (4 * rowIdx y + 3) := e 3
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
    have := hg (rowIdx y) (rowIdx_lt y)
    rw [← e0, ← e1, ← e2, ← e3] at this
    exact this
  · apply ofK_injective
    have := hc (idx i) (idx_lt i)
    unfold wH5 at this
    exact (congrArg (fun c => ofK (cells5 w (padAt pad) c)) (idx_sigma5 i)).trans this
  · apply ofK_injective
    have := hp k k.isLt
    unfold wH5 at this
    exact (congrArg (fun c => ofK (cells5 w (padAt pad) c)) (idx_pinCell k)).trans this

end Membership.F0.Kc5Deployed

end
