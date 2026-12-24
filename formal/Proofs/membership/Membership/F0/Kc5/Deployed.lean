-- Ported from b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Deployed.lean: leanVM module style, on `Spec.Membership` (the
-- rows and cells by number from `Membership.F0.Basis`), namespaces under `Membership.F0`; the honest cells are
-- left to `sat_honest`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc5.Relation
public import Membership.F0.Basis

@[expose] public section

/-!
# The deployed circuit's wiring on the half domain

The cells `R' × Fin 4` numbered `4 r + role` (`Membership.F0.idx`), the wiring `σ` the padded wiring
(`Kc5Circuit.sigP`, the wiring of the padded rows) on those numbers (`sigma5`), the pins the `V` cells of anchor
rows `0 … 10` (`pins5`): `wiring5`.

**`relation_of_sat_deployed5`**: cells holding the gates of every row, the copies of `wiring5` and the pins at the
statement's pinned values spell a secret of the statement (the input rows' `V` cells, read `= 1`), by
`Kc5Circuit.relation_of_sat5`.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc5Deployed

open Base.Ntt

open Spec.Membership Kc3Closed Kc3Wiring Kc5Circuit LeanVM.Parameters Finset Membership.F1 Base.Ntt

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT

/-- The rows' points. -/
noncomputable abbrev R5 : Finset K := R'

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

/-- **The deployed instance on the half domain**: `F1.Params.ofCantor5` on the statement's basis, `2^22` rows, the
padded wiring. -/
noncomputable def deployedParams5 : Params K := Membership.F1.Params.ofCantor5 cB 22 (by decide) wiring5

/-! ## The relation -/

/-- The values of the cells' numbers, in `E`. -/
noncomputable def wIdx (w : Cell R5 → K) (c : ℕ) : E :=
  if hc : c < 4 * 2 ^ 22 then ofK (w (cellE.symm ⟨c, by norm_num at hc ⊢; omega⟩)) else 0

theorem wIdx_idx (w : Cell R5 → K) (i : Cell R5) : wIdx w (idx i) = ofK (w i) := by
  unfold wIdx
  rw [dite_eq_left (idx_lt i)]
  congr 2
  apply cellE.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem kc3_gate_ofK (x y c v : K) : Kc3.gate (ofK x) (ofK y) (ofK c) (ofK v) = ofK (gate x y c v) := by
  simp only [Kc3.gate, gate, LeanVM.Parameters.ofK_add, LeanVM.Parameters.ofK_mul]

/-- **Cells satisfying the deployed instance spell a secret of the statement**: the secret the input rows' `V`
cells spell, read `= 1`, hashes to `y` and the root. -/
theorem relation_of_sat_deployed5 {s : Statement} (hy : s.y.length = 32) (hr : s.root.length = 32)
    (w : Cell R5 → K) (h : deployedParams5.Sat (fun k => anchorValues s.words k.val) w) :
    (secretOfW (wIdx w)).y = s.y ∧ (secretOfW (wIdx w)).root = s.root := by
  obtain ⟨hg, hc, hp⟩ := h
  refine relation_of_sat5 hy hr (fun r hr => ?_) (fun c hcl => ?_) (fun k hk => ?_)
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

end Membership.F0.Kc5Deployed

end
