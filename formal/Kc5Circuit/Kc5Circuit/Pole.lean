-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Deployed

/-!
# (P5z) of the deployed wiring, by the structure (WP-K2; `docs/membership/V5Z_POLES.md` §3–4)

The peeling of `V5zCore.Kc5.Wiring.Peeled` on `Kc5Deployed.wiring5` reaches every term, proved from the circuit's
structure (nothing evaluated). A cell is **good** (`Good`) when the term owning its edge, if any, is peeled.

* `good_sigma`: a good cell's successor is good (at `σ c` the only other term with a pole owns `c`'s edge, peeled);
  so **a cycle with one good cell is good throughout** (`good_of_slot`);
* `good_fixed`: a fixed point is good (its edge is its in-edge and its out-edge: a double pole, resolved at once);
* the seeds: a row's output cell is unowned, so **every output cycle is good**; anchor `0`'s `X` and `Y` cells read
  zero and follow each other on the zero cycle (`sigP_zero`), a double pole of anchor `0`'s term, so **the zero cycle
  is good**; anchors `9` and `10` read zero at `X`, so their terms are peeled and **the one and three cycles**, which
  hold their `Y` cells, **are good**; the other cells (padding rows' `X`, `Y`, `C`) are fixed points;
* **`p5z_deployed`**: every term owns a good cell's edge, so every term is peeled.
-/

set_option linter.unusedSectionVars false

namespace Kc5Deployed

open PcsQuotient PcsQuotient.Domain Kc3Closed Kc3Wiring Kc5Circuit LeanVM.Parameters Finset V5zCore.Kc5

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

/-! ## `σ(0) = 1`: anchor `0`'s `X` and `Y` cells follow each other on the zero cycle -/

theorem closedRow_zero : closedRow 0 = ⟨.zero, .zero, .row (qr.2.rows.size + 62)⟩ := by
  rw [closedRow_anchor (by norm_num)]
  have hc := anchorRow_c 0 (by norm_num)
  simp only [Nat.mul_zero, Nat.add_zero] at hc
  unfold anchorRow at hc ⊢
  simp only at hc ⊢
  rw [hc]
  simp

theorem pRow_zero : pRow 0 = ⟨.zero, .zero, .row (qr.2.rows.size + 62)⟩ := by
  unfold pRow
  rw [if_pos (lt_of_lt_of_le (by norm_num) usedR_ge), closedRow_zero]

/-- Rows whose row `0` reads zero at `X` and `Y` (and not zero at `C`) put its `X` and `Y` cells first on the zero
slot. -/
theorem cellsOf_zero_gen (rows : Array Row) (n : ℕ) (hn : 0 < n) (c : Src) (hc : kSlot c ≠ some 0)
    (h0 : rows.getD 0 idle = ⟨.zero, .zero, c⟩) :
    ∃ L, PcsCircuit.cellsOf (joins rows n) 0 = 0 :: 1 :: L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold joins PcsCircuit.cellsOf
  rw [List.filter_append, List.map_append]
  have h1 : (outJoins (m + 1)).filter (fun p => p.1 == 0) = [] := by
    unfold outJoins
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨r, _, rfl⟩ := hp
    simp
  rw [h1, List.map_nil, List.nil_append]
  unfold readJoins
  rw [List.range_succ_eq_map, List.flatMap_cons, List.filter_append, List.map_append, h0]
  have hf : List.map Prod.snd (List.filter (fun p => p.1 == 0) (rowJoins ⟨.zero, .zero, c⟩ 0)) = [0, 1] := by
    unfold rowJoins
    rcases hk : kSlot c with _ | a
    · simp [kSlot, hk]
    · have : a ≠ 0 := fun h => hc (by rw [hk, h])
      simp [kSlot, hk, this]
  rw [hf]
  exact ⟨_, rfl⟩

theorem cellsOf_zero : ∃ L, PcsCircuit.cellsOf (joins PR PR.size) 0 = 0 :: 1 :: L := by
  refine cellsOf_zero_gen PR PR.size (by rw [prows_size]; norm_num) (.row (qr.2.rows.size + 62))
    (by simp [kSlot]) ?_
  rw [prows_getD 0 (by norm_num), pRow_zero]

/-- **The padded σ sends anchor `0`'s `X` cell to its `Y` cell.** -/
theorem sigP_zero : sigP 0 = 1 := by
  obtain ⟨L, hL⟩ := cellsOf_zero
  have hc := (joins_inv PR PR.size pcell_slots_lt).cyc 0 (by rw [prows_size]; norm_num)
  rw [hL] at hc
  have h := hc 0 (by simp only [List.length_cons]; omega)
  have e : (0 + 1) % (0 :: 1 :: L).length = 1 := by
    simp only [List.length_cons]; exact Nat.mod_eq_of_lt (by omega)
  rw [e] at h
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h
  -- by terms only: a definitional check of `sig _ 0` against `h` would evaluate the wiring
  exact (congrFun sigP_eq 0).trans ((Kc3Wiring.sig.eq_1 _ _).trans h)

/-! ## Ownership -/

theorem owns_unique {t t' : Term halfR} {c : Cell halfR} (h : wiring5.Owns t c) (h' : wiring5.Owns t' c) :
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

theorem not_owns_out (t : Term halfR) (y : halfR) : ¬ wiring5.Owns t (y, 3) := by
  cases t with
  | inl r => rintro (h | h) <;> simp_all
  | inr k => intro h; change (y, (3 : Fin 4)) = wiring5.pinCell k at h; unfold Wiring.pinCell at h; simp_all

/-- A cell whose edge's owner, if any, is peeled. -/
def Good (c : Cell halfR) : Prop := ∀ t, wiring5.Owns t c → wiring5.Peeled t

/-- **A good cell's successor is good.** -/
theorem good_sigma {c : Cell halfR} (h : Good c) : Good (wiring5.σ c) := by
  intro t ht
  refine Wiring.Peeled.step t (wiring5.σ c) (Or.inr ht) fun t' hp hne => ?_
  rcases hp with hp | hp
  · rw [Equiv.symm_apply_apply] at hp
    exact h t' hp
  · exact absurd (owns_unique hp ht) hne

theorem good_pow {c : Cell halfR} (h : Good c) : ∀ k : ℕ, Good ((wiring5.σ ^ k) c) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact good_sigma ih

/-- **A fixed point is good.** -/
theorem good_fixed {c : Cell halfR} (h : wiring5.σ c = c) : Good c := by
  intro t ht
  refine Wiring.Peeled.step t c (Or.inr ht) fun t' hp hne => ?_
  have hs : wiring5.σ.symm c = c := by rw [Equiv.symm_apply_eq]; exact h.symm
  rcases hp with hp | hp
  · rw [hs] at hp; exact absurd (owns_unique hp ht) hne
  · exact absurd (owns_unique hp ht) hne

/-- **Two cells, one after the other, of one term's edges**: a double pole, the term is peeled. -/
theorem peeled_double {c : Cell halfR} {t : Term halfR} (hc : wiring5.Owns t c)
    (hd : wiring5.Owns t (wiring5.σ c)) : wiring5.Peeled t := by
  refine Wiring.Peeled.step t (wiring5.σ c) (Or.inr hd) fun t' hp hne => ?_
  rcases hp with hp | hp
  · rw [Equiv.symm_apply_apply] at hp; exact absurd (owns_unique hp hc) hne
  · exact absurd (owns_unique hp hd) hne

/-! ## Cycles -/

theorem iter_succ'' (f : ℕ → ℕ) (k x : ℕ) : PcsCircuit.iter f (k + 1) x = PcsCircuit.iter f k (f x) := rfl

theorem idx_sigma5_pow (i : Cell halfR) :
    ∀ k : ℕ, idx ((sigma5 ^ k) i) = PcsCircuit.iter sigP k (idx i) := by
  intro k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, iter_succ'', idx_sigma5]

/-- **One good cell makes its padded slot good.** -/
theorem good_of_slot {a : ℕ} {j : Cell halfR} (hj : slotOfCell PR (idx j) = some a) (hg : Good j)
    (i : Cell halfR) (hi : slotOfCell PR (idx i) = some a) : Good i := by
  have hsz := prows_size
  obtain ⟨k, hk⟩ := slot_reach _ _ pcell_slots_lt (by rw [hsz]; exact idx_lt j) (by rw [hsz]; exact idx_lt i) hj hi
  rw [← sigP_eq, ← idx_sigma5_pow] at hk
  have := good_pow hg k
  change Good ((sigma5 ^ k) j) at this
  rwa [show (sigma5 ^ k) j = i from idx_injective hk] at this

/-- The cell of row `r`, role `j`. -/
noncomputable def cellAt (r : ℕ) (hr : r < 2 ^ 22) (j : Fin 4) : Cell halfR := (rowE ⟨r, hr⟩, j)

theorem idx_cellAt (r : ℕ) (hr : r < 2 ^ 22) (j : Fin 4) : idx (cellAt r hr j) = 4 * r + j := idx_row _ _

/-- **The zero cycle is good**: anchor `0`'s term is peeled at its `Y` cell, a double pole. -/
theorem good_zero (i : Cell halfR) (hi : slotOfCell PR (idx i) = some 0) : Good i := by
  have hX : wiring5.σ (cellAt 0 (by norm_num) 0) = cellAt 0 (by norm_num) 1 := by
    apply idx_injective
    show idx (sigma5 _) = _
    rw [idx_sigma5, idx_cellAt, idx_cellAt]
    exact sigP_zero
  have hp : wiring5.Peeled (Sum.inl (rowE ⟨0, by norm_num⟩)) :=
    peeled_double (c := cellAt 0 (by norm_num) 0) (Or.inl rfl) (by rw [hX]; exact Or.inr rfl)
  have hg : Good (cellAt 0 (by norm_num) 0) := fun t ht => by
    rw [← owns_unique (t := Sum.inl (rowE ⟨0, by norm_num⟩)) (Or.inl rfl) ht]; exact hp
  refine good_of_slot (j := cellAt 0 (by norm_num) 0) ?_ hg i hi
  rw [idx_cellAt, pslot_used (by have := usedR_ge; omega)]
  have := slot_x 0 (by norm_num)
  simp only [Nat.mul_zero] at this
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
  rw [this, closedRow_zero]
  rfl

/-- Anchor `k`'s term (`k = 9, 10`: `X` reads zero) is peeled, and its `Y` cell, on the slot `k − 8`, is good. -/
theorem good_anchor_y (k : ℕ) (h9 : 9 ≤ k) (h11 : k < 11) :
    Good (cellAt k (by omega) 1) ∧ slotOfCell PR (idx (cellAt k (by omega) 1)) = some (k - 8) := by
  have hu := usedR_ge
  have hX : slotOfCell PR (idx (cellAt k (by omega) 0)) = some 0 := by
    rw [idx_cellAt, pslot_used (by simp; omega)]
    have := slot_x k (by omega)
    simp only [Fin.val_zero, Nat.add_zero]
    rw [this, closedRow_anchor h11]
    rfl
  have hp := good_zero _ hX (Sum.inl (rowE ⟨k, by omega⟩)) (Or.inl rfl)
  refine ⟨fun t ht => by rw [← owns_unique (t := Sum.inl (rowE ⟨k, by omega⟩)) (Or.inr rfl) ht]; exact hp, ?_⟩
  rw [idx_cellAt, pslot_used (by simp; omega)]
  exact anchor_y k (by omega) h11

/-- **Every cell is good.** -/
theorem good_all (i : Cell halfR) : Good i := by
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
      obtain ⟨hg, hsl⟩ := good_anchor_y 9 (by norm_num) (by norm_num)
      exact good_of_slot hsl hg i hs
    by_cases a2 : a = 2
    · subst a2
      obtain ⟨hg, hsl⟩ := good_anchor_y 10 (by norm_num) (by norm_num)
      exact good_of_slot hsl hg i hs
    · obtain ⟨r, rfl⟩ : ∃ r, a = 3 + r := ⟨a - 3, by omega⟩
      have hr : r < 2 ^ 22 := by omega
      refine good_of_slot (j := cellAt r hr 3) ?_ (fun t ht => absurd ht (not_owns_out t _)) i hs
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

end Kc5Deployed
