-- Ported from b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Pole.lean: leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc5.Deployed

@[expose] public section

/-!
# (P5z) of the deployed v5c wiring, by the structure (`docs/membership/V5Z_POLES.md` §3–4, `docs/night/mgas.md`
§2.1)

The peeling of `Membership.F1.Wiring.Peeled` on `Kc5Deployed.wiring5` reaches every term, proved from the circuit's
structure (nothing evaluated). v5c's owners: a gate term owns the edges of its `X` and `C` cells, pin `k` the edge of
its `V` cell. A cell is **good** (`Good`) when the term owning its edge, if any, is peeled.

* `good_sigma`: a good cell's successor is good (at `σ c` the only other term with a pole owns `c`'s edge, peeled);
  so **a cycle with one good cell is good throughout** (`good_of_slot`);
* `good_fixed`: a fixed point is good (its edge is its in-edge and its out-edge: a double pole, resolved at once);
* the seeds: a non-anchor row's output (`V`) cell is unowned, and an anchor's is a fixed point (`sigP_anchor_out`:
  nothing reads an anchor), so **every output cycle is good** (`good_out`); the `Y` cells are unowned, anchor `0`'s `Y`
  cell reads zero, so **the zero cycle is good** (`good_zero`); anchors `9` and `10` read zero at `X`, so their terms
  are peeled and **the one and three cycles**, which hold their `C` cells, **are good** (`good_anchor_c`); the other
  cells (padding rows' `X`, `Y`, `C`) are fixed points;
* **`p5z_deployed`**: every term owns a good cell's edge, so every term is peeled.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc5Deployed

open Spec.Membership Spec.Membership Kc3Closed Kc3Wiring Kc5Circuit LeanVM.Parameters Finset Membership.F1

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT

/-! ## Anchor `0` -/

theorem closedRow_zero : closedRow 0 = ⟨.zero, .zero, .row (qr.2.rows.size + 62)⟩ := by
  rw [closedRow_anchor (by norm_num)]
  have hc := anchorRow_c 0 (by norm_num)
  simp only [Nat.mul_zero, Nat.add_zero] at hc
  unfold anchorRow at hc ⊢
  simp only at hc ⊢
  rw [hc]
  simp

/-! ## Ownership -/

theorem owns_unique {t t' : Term R5} {c : Cell R5} (h : wiring5.Owns t c) (h' : wiring5.Owns t' c) :
    t = t' := by
  cases t with
  | inl r =>
    cases t' with
    | inl r' =>
      rcases h with rfl | rfl <;> rcases h' with h' | h' <;> simp_all
    | inr k' =>
      change c = wiring5.pinCell k' at h'
      unfold Wiring.pinCell at h'
      rcases h with rfl | rfl <;> simp_all
  | inr k =>
    change c = wiring5.pinCell k at h
    cases t' with
    | inl r' =>
      unfold Wiring.pinCell at h
      rcases h' with rfl | rfl <;> simp_all
    | inr k' =>
      change c = wiring5.pinCell k' at h'
      unfold Wiring.pinCell at h h'
      rw [h] at h'
      exact congrArg Sum.inr (pins5.injective (Prod.mk.inj h').1)

/-- **`Y` cells are unowned** (v5c: the owners are `X`, `C` and the pins' `V`). -/
theorem not_owns_y (t : Term R5) (y : R5) : ¬ wiring5.Owns t (y, 1) := by
  cases t with
  | inl r => rintro (h | h) <;> simp_all
  | inr k => intro h; change (y, (1 : Fin 4)) = wiring5.pinCell k at h; unfold Wiring.pinCell at h; simp_all

/-- The `V` cell of a row from `11` on is unowned. -/
theorem not_owns_out_ge (t : Term R5) (r : ℕ) (hr : r < 2 ^ 22) (h11 : 11 ≤ r) :
    ¬ wiring5.Owns t (rowE ⟨r, hr⟩, 3) := by
  cases t with
  | inl r' => rintro (h | h) <;> simp_all
  | inr k =>
    intro h
    change (rowE ⟨r, hr⟩, (3 : Fin 4)) = wiring5.pinCell k at h
    unfold Wiring.pinCell at h
    have h2 : rowE ⟨r, hr⟩ = rowE ⟨k.val, by have := k.isLt; unfold pinCount at this; omega⟩ := (Prod.mk.inj h).1
    have := congrArg Fin.val (rowE.injective h2)
    simp only at this
    have := k.isLt
    unfold pinCount at this
    omega

/-- A cell whose edge's owner, if any, is peeled. -/
def Good (c : Cell R5) : Prop := ∀ t, wiring5.Owns t c → wiring5.Peeled t

/-- **A good cell's successor is good.** -/
theorem good_sigma {c : Cell R5} (h : Good c) : Good (wiring5.σ c) := by
  intro t ht
  refine Wiring.Peeled.step t (wiring5.σ c) (Or.inr ht) fun t' hp hne => ?_
  rcases hp with hp | hp
  · rw [Equiv.symm_apply_apply] at hp
    exact h t' hp
  · exact absurd (owns_unique hp ht) hne

theorem good_pow {c : Cell R5} (h : Good c) : ∀ k : ℕ, Good ((wiring5.σ ^ k) c) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact good_sigma ih

/-- **A fixed point is good.** -/
theorem good_fixed {c : Cell R5} (h : wiring5.σ c = c) : Good c := by
  intro t ht
  refine Wiring.Peeled.step t c (Or.inr ht) fun t' hp hne => ?_
  have hs : wiring5.σ.symm c = c := by rw [Equiv.symm_apply_eq]; exact h.symm
  rcases hp with hp | hp
  · rw [hs] at hp; exact absurd (owns_unique hp ht) hne
  · exact absurd (owns_unique hp ht) hne

/-! ## Cycles -/

theorem iter_succ'' (f : ℕ → ℕ) (k x : ℕ) : PcsCircuit.iter f (k + 1) x = PcsCircuit.iter f k (f x) := rfl

theorem idx_sigma5_pow (i : Cell R5) :
    ∀ k : ℕ, idx ((sigma5 ^ k) i) = PcsCircuit.iter sigP k (idx i) := by
  intro k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, iter_succ'', idx_sigma5]

/-- **One good cell makes its padded slot good.** -/
theorem good_of_slot {a : ℕ} {j : Cell R5} (hj : slotOfCell PR (idx j) = some a) (hg : Good j)
    (i : Cell R5) (hi : slotOfCell PR (idx i) = some a) : Good i := by
  have hsz := prows_size
  obtain ⟨k, hk⟩ := slot_reach _ _ pcell_slots_lt (by rw [hsz]; exact idx_lt j) (by rw [hsz]; exact idx_lt i) hj hi
  rw [← sigP_eq, ← idx_sigma5_pow] at hk
  have := good_pow hg k
  change Good ((sigma5 ^ k) j) at this
  rwa [show (sigma5 ^ k) j = i from idx_injective hk] at this

/-- The cell of row `r`, role `j`. -/
noncomputable def cellAt (r : ℕ) (hr : r < 2 ^ 22) (j : Fin 4) : Cell R5 := (rowE ⟨r, hr⟩, j)

theorem idx_cellAt (r : ℕ) (hr : r < 2 ^ 22) (j : Fin 4) : idx (cellAt r hr j) = 4 * r + j := idx_row _ _

/-- **The zero cycle is good**: anchor `0`'s `Y` cell reads zero and is unowned. -/
theorem good_zero (i : Cell R5) (hi : slotOfCell PR (idx i) = some 0) : Good i := by
  have hg : Good (cellAt 0 (by norm_num) 1) := fun t ht => absurd ht (not_owns_y t _)
  refine good_of_slot (j := cellAt 0 (by norm_num) 1) ?_ hg i hi
  rw [idx_cellAt]
  exact pslot_y_anchor (k := 0) (by norm_num)

/-- Anchor `k`'s term (`k = 9, 10`: `X` reads zero) is peeled, and its `C` cell, on the slot `k − 8`, is good. -/
theorem good_anchor_c (k : ℕ) (h9 : 9 ≤ k) (h11 : k < 11) :
    Good (cellAt k (by omega) 2) ∧ slotOfCell PR (idx (cellAt k (by omega) 2)) = some (k - 8) := by
  have hu := usedR_ge
  have hX : slotOfCell PR (idx (cellAt k (by omega) 0)) = some 0 := by
    rw [idx_cellAt (j := 0)]
    exact pslot_x_anchor h11
  have hp := good_zero _ hX (Sum.inl (rowE ⟨k, by omega⟩)) (Or.inl rfl)
  refine ⟨fun t ht => by rw [← owns_unique (t := Sum.inl (rowE ⟨k, by omega⟩)) (Or.inr rfl) ht]; exact hp, ?_⟩
  have e : idx (cellAt k (by omega) 2) = 4 * k + 2 := (idx_cellAt k (by omega) 2).trans rfl
  rw [e, pslot_used (by omega) (by omega) (by omega)]
  exact anchor_c k (by omega) h11

/-- **Every output cycle is good**: a non-anchor row's `V` cell is unowned, an anchor's is a fixed point. -/
theorem good_out (r : ℕ) (hr : r < 2 ^ 22) : Good (cellAt r hr 3) := by
  by_cases h11 : 11 ≤ r
  · exact fun t ht => absurd ht (not_owns_out_ge t r hr h11)
  · apply good_fixed
    apply idx_injective
    show idx (sigma5 _) = _
    rw [idx_sigma5, idx_cellAt]
    exact sigP_anchor_out (by omega)

/-- **Every cell is good.** -/
theorem good_all (i : Cell R5) : Good i := by
  have hl := idx_lt i
  rcases hs : slotOfCell PR (idx i) with _ | a
  · apply good_fixed
    apply idx_injective
    show idx (sigma5 i) = idx i
    rw [idx_sigma5, sigP_free hl hs]
  · have ha := pcell_slots_lt (idx i) (by rw [prows_size]; exact hl) a hs
    rw [prows_size] at ha
    by_cases a0 : a = 0
    · subst a0; exact good_zero i hs
    by_cases a1 : a = 1
    · subst a1
      obtain ⟨hg, hsl⟩ := good_anchor_c 9 (by norm_num) (by norm_num)
      exact good_of_slot hsl hg i hs
    by_cases a2 : a = 2
    · subst a2
      obtain ⟨hg, hsl⟩ := good_anchor_c 10 (by norm_num) (by norm_num)
      exact good_of_slot hsl hg i hs
    · obtain ⟨r, rfl⟩ : ∃ r, a = 3 + r := ⟨a - 3, by omega⟩
      have hr : r < 2 ^ 22 := by omega
      refine good_of_slot (j := cellAt r hr 3) ?_ (good_out r hr) i hs
      rw [idx_cellAt]
      exact pslot_out r

/-- **(P5z) of the deployed wiring**: the peeling reaches every gate and every pin. -/
theorem p5z_wiring5 : wiring5.P5z := by
  intro t
  cases t with
  | inl r => exact good_all (r, 0) (Sum.inl r) (Or.inl rfl)
  | inr k => exact good_all (wiring5.pinCell k) (Sum.inr k) rfl

/-- **(P5z) of the deployed instance** (`V5Z_POLES.md` §4, by the structure). -/
theorem p5z_deployed : deployedParams5.P5z := p5z_wiring5

end Membership.F0.Kc5Deployed

end
