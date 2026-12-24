-- Ported from b928045d:formal/legacy/Kc5/Kc5/Instance.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J3): the index of any half domain, by interpolation on `T'`.
module

public import Membership.F1.Identity

@[expose] public section

/-!
# The index, by interpolation

On any `Params`, the positions `y_r + j` are distinct (`pos_injective`), so `σ_u` and `σ_v` are the interpolants on
`T'` of the successors' labels (`Index.ofLagrange`): an `Index` exists for every wiring, of degree `< n'`. (The
committed index is a polynomial of degree `< n'` with these values on `T'`, hence this one.)
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

open Membership.F1 (Cell Params)

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

/-- **The positions are distinct**: `y_r + j` determines `r` and `j`. -/
theorem pos_injective (P : Params K) {r r' : P.R'} {j j' : Fin 2} (h : pos P r j = pos P r' j') :
    r = r' ∧ j = j' := by
  rw [← label_uCell, ← label_uCell] at h
  have h' := P.hLabel h
  simp only [uCell, Prod.mk.injEq] at h'
  refine ⟨h'.1, ?_⟩
  have h2 := h'.2
  fin_cases j <;> fin_cases j' <;> simp_all

/-- A function of the positions, as a function on `K` (zero off `T'`). -/
noncomputable def posVal (P : Params K) (f : P.R' → Fin 2 → K) (y : K) : K :=
  if h : ∃ rj : P.R' × Fin 2, pos P rj.1 rj.2 = y then f h.choose.1 h.choose.2 else 0

theorem posVal_pos (P : Params K) (f : P.R' → Fin 2 → K) (r : P.R') (j : Fin 2) :
    posVal P f (pos P r j) = f r j := by
  have hex : ∃ rj : P.R' × Fin 2, pos P rj.1 rj.2 = pos P r j := ⟨(r, j), rfl⟩
  unfold posVal
  split
  · rename_i hh
    obtain ⟨h1, h2⟩ := pos_injective P hh.choose_spec
    rw [h1, h2]
  · exact absurd hex ‹_›

theorem natDegree_interpolate_T'_lt (P : Params K) (f : K → K) :
    (Lagrange.interpolate P.T' id f).natDegree < P.T'.card := by
  have hpos : 0 < P.T'.card := by rw [card_T']; have := eleven_le_card_R' P; omega
  by_cases h0 : Lagrange.interpolate P.T' id f = 0
  · rw [h0, natDegree_zero]; exact hpos
  · exact (natDegree_lt_iff_degree_lt h0).mpr (Lagrange.degree_interpolate_lt _ (Set.injOn_id _))

theorem eval_interpolate_T'_pos (P : Params K) (f : P.R' → Fin 2 → K) (r : P.R') (j : Fin 2) :
    (Lagrange.interpolate P.T' id (posVal P f)).eval (pos P r j) = f r j :=
  (Lagrange.eval_interpolate_at_node (posVal P f) (Set.injOn_id _) (pos_mem P r j)).trans (posVal_pos P f r j)

/-- **The index of a half domain**: `σ_u`, `σ_v` the interpolants on `T'` of the successors' labels. -/
noncomputable def Index.ofLagrange (P : Params K) : Index P where
  sigmaU := Lagrange.interpolate P.T' id (posVal P fun r j => P.ℓ (P.wiring.σ (uCell P r j)))
  sigmaV := Lagrange.interpolate P.T' id (posVal P fun r j => P.ℓ (P.wiring.σ (vCell P r j)))
  hu r j := eval_interpolate_T'_pos P _ r j
  hv r j := eval_interpolate_T'_pos P _ r j
  hdu := natDegree_interpolate_T'_lt P _
  hdv := natDegree_interpolate_T'_lt P _

end Membership.F1

end
