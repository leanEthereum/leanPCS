module

public import Pi2.Circuit.D8t
public import Pi2.Circuit.Rows

/-!
# D8t's Keccak-f instances in the compiled circuit

A D8t Keccak-f instance (`D8Inst`): its Θ rows (`24 · 320`, round `j`'s `(x, z)` at `320j + 64x + z`) and Χ rows (round
`j`'s `(y, z)` at `320j + 64y + z`, the last round's planes `y < planes` only), as final row numbers. `d8InstOk`, an
evaluable check against the circuit and a flow, asks that the rows have D8t's regions and that every cell they read
holds the value `keccak8.rs` places there, named by its producer: Θ cells 0–4 the previous round's Χ pushes, Θ cell 7 a
D slot's push (a `c_s + c_(s+1)` slot whose cells hold the column sums of Θ rows `(x − 1, z)`, `(x + 1, z − 1)`), Χ
cells 0–4 Θ's `b` pushes at the lanes ρπ sends there, Χ cell 7 a constant slot's push (ι). Then on any satisfying
witness (`d8_inst_keccakF`), the Χ rows of the last round push `keccakF1600` of the state the first Θ rows hold.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile Lay

/-- **A D8t Keccak-f instance**: its Θ and Χ rows (final row numbers) and the last round's planes made. -/
structure D8Inst where
  theta : Array Nat
  chi : Array Nat
  planes : Nat
  deriving Inhabited

namespace D8Inst

/-- Θ row `(x, z)` of round `j`'s first position. -/
def th (I : D8Inst) (j x z : Nat) : Nat := I.theta.getD (320 * j + 64 * x + z) 0 * 8

/-- Χ row `(y, z)` of round `j`'s first position. -/
def ch (I : D8Inst) (j y z : Nat) : Nat := I.chi.getD (320 * j + 64 * y + z) 0 * 8

/-- Round `j`'s Χ rows of plane `y` are made. -/
def made (I : D8Inst) (j y : Nat) : Bool := decide (j < 23) || decide (y < I.planes)

end D8Inst

/-- D8t's Θ roles (`D8::new`'s `keccak8/theta`): `b_y = c_y + c_7`, the column sum twice, a spare. -/
def d8ThetaList : List Layout.Formula :=
  [expr ((PolyBuilder.mk []).linear 0 1 |>.linear 7 1), expr ((PolyBuilder.mk []).linear 1 1 |>.linear 7 1),
    expr ((PolyBuilder.mk []).linear 2 1 |>.linear 7 1), expr ((PolyBuilder.mk []).linear 3 1 |>.linear 7 1),
    expr ((PolyBuilder.mk []).linear 4 1 |>.linear 7 1),
    expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])),
    expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])), spare]

/-- D8t's Χ roles (`keccak8/chi`): `χ_0 + c_7`, `χ_1 .. χ_4`, a D slot `c_5 + c_6`, a spare, a forward. -/
def d8ChiList : List Layout.Formula :=
  [expr ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1),
    expr (chi8 1), expr (chi8 2), expr (chi8 3), expr (chi8 4), dUnit 5, spare, .forward]

/-- A D slot's formula: `c_s + c_(s+1)`. -/
def dPoly (s : Nat) : Layout.Poly := ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build

/-- A constant slot's formula. -/
def constPoly (k : K) : Layout.Poly := ⟨[], [], k⟩

/-- The lane ρπ brings to cell `x'` of a plane-`y` row, and its slice offset. -/
def srcLane (x' y : Nat) : Nat := piInv (x' + 5 * y)
def srcSlice (x' y z : Nat) : Nat := (z + 64 - rho (srcLane x' y)) % 64

section Checks

variable (c : Layout.Circuit) (F : Flow) (I : D8Inst)

/-- **Θ row `(x, z)` of round `j`**: D8t's Θ region; cells 0–4 and 7 placed; for `j ≥ 1` cell `y` holds round `j − 1`'s
Χ push of lane `(x, y)`; cell 7 a D slot's push, whose cells hold the column sums. -/
def d8ThetaOk (j x z : Nat) : Bool :=
  let q := I.th j x z
  decide (q + 8 ≤ size c) && rowRoles c q == d8ThetaList &&
    [0, 1, 2, 3, 4, 7].all (fun r ↦ F.cellAt (q + r) != noneV) &&
    (j == 0 || (List.range 5).all fun y ↦ F.producerOf (F.cellAt (q + y)) == I.ch (j - 1) y z + x) &&
    (let p := F.producerOf (F.cellAt (q + 7))
     decide (p + 1 < size c) && decide (p % 8 + 1 < 8) && formulaAt c p == .expr (dPoly (p % 8)) &&
      F.cellAt p != noneV && F.cellAt (p + 1) != noneV &&
      F.producerOf (F.cellAt p) == I.th j ((x + 4) % 5) z + 5 &&
      F.producerOf (F.cellAt (p + 1)) == I.th j ((x + 1) % 5) ((z + 63) % 64) + 6)

/-- **Χ row `(y, z)` of round `j`**: D8t's Χ region; cell `x'` holds Θ's `b` push of the lane ρπ brings; cell 7 a
constant slot's push, ι's bit at plane 0, else `0`. -/
def d8ChiOk (j y z : Nat) : Bool :=
  let q := I.ch j y z
  decide (q + 8 ≤ size c) && rowRoles c q == d8ChiList &&
    (List.range 5).all (fun x' ↦ F.cellAt (q + x') != noneV &&
      F.producerOf (F.cellAt (q + x')) ==
        I.th j (srcLane x' y % 5) (srcSlice x' y z) + srcLane x' y / 5) &&
    F.cellAt (q + 7) != noneV &&
    (let p := F.producerOf (F.cellAt (q + 7))
     decide (p < size c) && formulaAt c p == .expr (constPoly (if y = 0 then rcBit j z else 0)))

/-- **The instance check**: rows of 8, a constant-free circuit, every Θ row and every Χ row made. -/
def d8InstOk : Bool :=
  c.logWidth == 3 && c.kappa.isEmpty && decide (1 ≤ I.planes) && decide (I.planes ≤ 5) &&
    allFrom (fun j ↦ allFrom (fun x ↦ allFrom (fun z ↦ d8ThetaOk c F I j x z) 0 64) 0 5) 0 24 &&
    allFrom (fun j ↦ allFrom (fun y ↦ !(I.made j y) || allFrom (fun z ↦ d8ChiOk c F I j y z) 0 64) 0 5) 0 24

end Checks

/-! ## The roles' formulas -/

theorem d8Theta_b (y : Nat) (hy : y < 5) :
    d8ThetaList.getD y .forward = .expr ((PolyBuilder.mk []).linear y 1 |>.linear 7 1).build := by
  match y, hy with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem d8Theta_c (r : Nat) (hr : r = 5 ∨ r = 6) :
    d8ThetaList.getD r .forward = .expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])).build := by
  rcases hr with rfl | rfl <;> rfl

theorem d8Chi_0 : d8ChiList.getD 0 .forward =
    .expr ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1).build := rfl

theorem d8Chi_x (x : Nat) (h1 : 1 ≤ x) (h5 : x < 5) : d8ChiList.getD x .forward = .expr (chi8 x).build := by
  match x, h1, h5 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl

theorem d8ThetaList_ne : d8ThetaList ≠ [] := by simp [d8ThetaList]
theorem d8ChiList_ne : d8ChiList ≠ [] := by simp [d8ChiList]

theorem dPoly_eval (s : Nat) (f : Nat → K) : (dPoly s).eval f = f s + f (s + 1) := dUnit_poly_eval s f

/-- A constant polynomial evaluates to its constant. -/
theorem constPoly_eval (k : K) (f : Nat → K) : (constPoly k).eval f = k := by
  simp [constPoly, Layout.Poly.eval]

/-! ## Soundness -/

section Sound

variable {c : Layout.Circuit} {F : Flow} {I : D8Inst} {w : Nat → K}

theorem d8ThetaOk_spec {j x z : Nat} (h : d8ThetaOk c F I j x z = true) :
    I.th j x z + 8 ≤ size c ∧ rowRoles c (I.th j x z) = d8ThetaList ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 7], F.cellAt (I.th j x z + r) ≠ noneV) ∧
      (j = 0 ∨ ∀ y < 5, F.producerOf (F.cellAt (I.th j x z + y)) = I.ch (j - 1) y z + x) ∧
      (F.producerOf (F.cellAt (I.th j x z + 7)) + 1 < size c ∧ F.producerOf (F.cellAt (I.th j x z + 7)) % 8 + 1 < 8 ∧
        formulaAt c (F.producerOf (F.cellAt (I.th j x z + 7))) =
          .expr (dPoly (F.producerOf (F.cellAt (I.th j x z + 7)) % 8)) ∧
        F.cellAt (F.producerOf (F.cellAt (I.th j x z + 7))) ≠ noneV ∧
        F.cellAt (F.producerOf (F.cellAt (I.th j x z + 7)) + 1) ≠ noneV ∧
        F.producerOf (F.cellAt (F.producerOf (F.cellAt (I.th j x z + 7)))) = I.th j ((x + 4) % 5) z + 5 ∧
        F.producerOf (F.cellAt (F.producerOf (F.cellAt (I.th j x z + 7)) + 1)) =
          I.th j ((x + 1) % 5) ((z + 63) % 64) + 6) := by
  unfold d8ThetaOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, fun r hr ↦ h3 r hr, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem d8ChiOk_spec {j y z : Nat} (h : d8ChiOk c F I j y z = true) :
    I.ch j y z + 8 ≤ size c ∧ rowRoles c (I.ch j y z) = d8ChiList ∧
      (∀ x' < 5, F.cellAt (I.ch j y z + x') ≠ noneV ∧
        F.producerOf (F.cellAt (I.ch j y z + x')) = I.th j (srcLane x' y % 5) (srcSlice x' y z) + srcLane x' y / 5) ∧
      F.cellAt (I.ch j y z + 7) ≠ noneV ∧ F.producerOf (F.cellAt (I.ch j y z + 7)) < size c ∧
      formulaAt c (F.producerOf (F.cellAt (I.ch j y z + 7))) = .expr (constPoly (if y = 0 then rcBit j z else 0)) := by
  unfold d8ChiOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, fun x' hx' ↦ ⟨(h3 x' hx').1, (h3 x' hx').2⟩, h4, h5, h6⟩

theorem d8InstOk_spec (h : d8InstOk c F I = true) :
    c.logWidth = 3 ∧ c.kappa = [] ∧ 1 ≤ I.planes ∧ I.planes ≤ 5 ∧
      (∀ j < 24, ∀ x < 5, ∀ z < 64, d8ThetaOk c F I j x z = true) ∧
      (∀ j < 24, ∀ y < 5, (j < 23 ∨ y < I.planes) → ∀ z < 64, d8ChiOk c F I j y z = true) := by
  unfold d8InstOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨hw, hk, h1, h5, hth, hch⟩ := h
  refine ⟨hw, hk, h1, h5, fun j hj x hx z hz ↦ ?_, fun j hj y hy hm z hz ↦ ?_⟩
  · exact (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp hth j (Nat.zero_le _) hj)
      x (Nat.zero_le _) hx) z (Nat.zero_le _) hz
  · have := (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp hch j (Nat.zero_le _) hj) y (Nat.zero_le _) hy
    have hm' : I.made j y = true := by unfold D8Inst.made; simpa using hm
    rw [hm', Bool.not_true, Bool.false_or] at this
    exact (allFrom_iff _ _ _).mp this z (Nat.zero_le _) hz

theorem width_eq (h : c.logWidth = 3) : width c = 8 := by unfold width; rw [h]; rfl

theorem th_mod (h : c.logWidth = 3) (j x z : Nat) : I.th j x z % width c = 0 := by
  rw [width_eq h]; unfold D8Inst.th; exact Nat.mul_mod_left _ _

theorem ch_mod (h : c.logWidth = 3) (j y z : Nat) : I.ch j y z % width c = 0 := by
  rw [width_eq h]; unfold D8Inst.ch; exact Nat.mul_mod_left _ _

/-- The push of role `r` of a row with known roles, in a constant-free circuit of rows of 8. -/
theorem push_role {q r : Nat} {roles : List Layout.Formula} {P : Layout.Poly} (hW : c.logWidth = 3)
    (hk : c.kappa = []) (hq : q % width c = 0) (hr : r < 8) (hroles : rowRoles c q = roles) (hne : roles ≠ [])
    (hP : roles.getD r .forward = .expr P) : push c w (q + r) = P.eval (fun i ↦ w (q + i)) := by
  have hr' : r < width c := by rw [width_eq hW]; exact hr
  rw [push_expr (by rw [formulaAt_row hq hr' hroles hne, hP]) hk, rowCells_row hq hr']

/-- The state the instance's rows hold before round `j`: the first Θ rows' cells, then the Χ pushes. -/
def d8A (c : Layout.Circuit) (I : D8Inst) (w : Nat → K) (j l z : Nat) : K :=
  if j = 0 then w (I.th 0 (l % 5) z + l / 5) else push c w (I.ch (j - 1) (l / 5) z + l % 5)

/-- The D slot of Θ row `(x, z)` of round `j`: the producer of the value its cell 7 holds. -/
def d8Slot (F : Flow) (I : D8Inst) (j x z : Nat) : Nat := F.producerOf (F.cellAt (I.th j x z + 7))

/-- **A checked D8t instance's rows satisfy `D8Rel`** on a satisfying witness. -/
theorem d8Inst_rel (hok : F.ok c = true) (hw : Satisfied c w) (hI : d8InstOk c F I = true) :
    D8Rel I.planes (d8A c I w) (fun j x z r ↦ w (I.th j x z + r)) (fun j y z r ↦ w (I.ch j y z + r))
      (fun j x z i ↦ w (d8Slot F I j x z + i)) := by
  obtain ⟨hW, hk, _, _, hth, hch⟩ := d8InstOk_spec hI
  have hsize := ((F.ok_iff c).mp hok).1
  -- A placement whose value a position below `size c` produces carries that position's push.
  have cp : ∀ {q p : Nat}, q < size c → F.cellAt q ≠ noneV → F.producerOf (F.cellAt q) = p → p < size c →
      w q = push c w p := by
    intro q p hq hu hp hps
    rw [F.cell_push c hok hw hq hu (by rw [hp]; omega), hp]
  have hθ := fun {j x z} (hj : j < 24) (hx : x < 5) (hz : z < 64) ↦ d8ThetaOk_spec (hth j hj x hx z hz)
  have hχ := fun {j y z} (hj : j < 24) (hy : y < 5) (hm : j < 23 ∨ y < I.planes) (hz : z < 64) ↦
    d8ChiOk_spec (hch j hj y hy hm z hz)
  have m4 : ∀ x, (x + 4) % 5 < 5 := fun x ↦ Nat.mod_lt _ (by decide)
  have m1 : ∀ x, (x + 1) % 5 < 5 := fun x ↦ Nat.mod_lt _ (by decide)
  have m63 : ∀ z, (z + 63) % 64 < 64 := fun z ↦ Nat.mod_lt _ (by decide)
  -- Θ pushes: `b_y` and the column sums.
  have thB_push : ∀ {j x z y}, j < 24 → x < 5 → z < 64 → y < 5 →
      push c w (I.th j x z + y) = thB (fun r ↦ w (I.th j x z + r)) y := by
    intro j x z y hj hx hz hy
    rw [push_role hW hk (th_mod hW j x z) (by omega) (hθ hj hx hz).2.1 d8ThetaList_ne (d8Theta_b y hy), theta_b_eval]
  have thC_push : ∀ {j x z r}, j < 24 → x < 5 → z < 64 → (r = 5 ∨ r = 6) →
      push c w (I.th j x z + r) = thC (fun r ↦ w (I.th j x z + r)) := by
    intro j x z r hj hx hz hr
    rw [push_role hW hk (th_mod hW j x z) (by omega) (hθ hj hx hz).2.1 d8ThetaList_ne (d8Theta_c r hr), theta_c_eval]
  refine ⟨?pull, ?slot0, ?slot1, ?role7, ?bIn, ?iota7, ?chi⟩
  · intro j hj x hx y hy z hz
    unfold d8A
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]
    · rw [ite_eq_right h0, show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]
      obtain ⟨h1, _, h3, h4, _⟩ := hθ hj hx hz
      have hp := (h4.resolve_left h0) y hy
      exact cp (by omega) (h3 y (by simp; omega)) hp
        (by have := (hχ (j := j - 1) (by omega) hy (Or.inl (by omega)) hz).1; omega)
  · intro j hj x hx z hz
    obtain ⟨_, _, _, _, hp1, _, _, hc0, _, hpr0, _⟩ := hθ hj hx hz
    simp only [Nat.add_zero, d8Slot]
    rw [cp (by omega) hc0 hpr0 (by have := (hθ hj (m4 x) hz).1; omega), thC_push hj (m4 x) hz (Or.inl rfl)]
  · intro j hj x hx z hz
    obtain ⟨_, _, _, _, hp1, _, _, _, hc1, _, hpr1⟩ := hθ hj hx hz
    simp only [d8Slot]
    rw [cp hp1 hc1 hpr1 (by have := (hθ hj (m1 x) (m63 z)).1; omega), thC_push hj (m1 x) (m63 z) (Or.inr rfl)]
  · intro j hj x hx z hz
    obtain ⟨h1, _, h3, _, hp1, hp8, hform, _, _, _, _⟩ := hθ hj hx hz
    simp only [d8Slot]
    rw [cp (by omega) (h3 7 (by simp)) rfl (by omega), push_expr hform hk, rowCells_eq, dPoly_eval, width_eq hW]
    have e : F.producerOf (F.cellAt (I.th j x z + 7)) - F.producerOf (F.cellAt (I.th j x z + 7)) % 8 +
        F.producerOf (F.cellAt (I.th j x z + 7)) % 8 = F.producerOf (F.cellAt (I.th j x z + 7)) :=
      Nat.sub_add_cancel (Nat.mod_le _ _)
    unfold dSlot
    rw [e, ← Nat.add_assoc, e]
    simp only [Nat.add_zero]
  · intro j hj y' hy' hm x' hx' z' hz'
    obtain ⟨h1, _, h3, _⟩ := hχ hj hy' hm hz'
    have hl : srcLane x' y' < 25 := piInv_lt
    have hs : srcSlice x' y' z' < 64 := Nat.mod_lt _ (by decide)
    rw [cp (by omega) (h3 x' hx').1 (h3 x' hx').2
      (by have := (hθ hj (Nat.mod_lt (srcLane x' y') (by decide)) hs).1; omega),
      thB_push hj (Nat.mod_lt _ (by decide)) hs (by omega)]
    rfl
  · intro j hj y hy hm z hz
    obtain ⟨h1, _, _, h4, h5, h6⟩ := hχ hj hy hm hz
    rw [cp (by omega) h4 rfl h5, push_expr h6 hk, constPoly_eval]
  · intro j hj y hy hm x hx z hz
    obtain ⟨h1, h2, _⟩ := hχ hj hy hm hz
    unfold d8A
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, show (x + 5 * y) / 5 = y by omega,
      show (x + 5 * y) % 5 = x by omega]
    by_cases h0 : x = 0
    · subst h0
      rw [push_role hW hk (ch_mod hW j y z) (by omega) h2 d8ChiList_ne d8Chi_0, chi_iota_eval, ite_eq_left rfl]
    · rw [push_role hW hk (ch_mod hW j y z) (by omega) h2 d8ChiList_ne (d8Chi_x x (by omega) hx), chi8_eval,
        ite_eq_right h0, add_zero]

/-- **A checked D8t instance computes Keccak-f[1600]**: on a satisfying witness whose first Θ rows hold the bits of a
state `s`, the last round's Χ rows push `keccakF1600 s`, on the planes made. -/
theorem d8_inst_keccakF (hok : F.ok c = true) (hw : Satisfied c w) (hI : d8InstOk c F I = true)
    (s : KeccakState) (hs : ∀ l < 25, ∀ z < 64, w (I.th 0 (l % 5) z + l / 5) = wordsOf s l z) :
    ∀ x < 5, ∀ y < 5, y < I.planes → ∀ z < 64,
      push c w (I.ch 23 y z + x) = wordsOf (keccakF1600 s) (x + 5 * y) z := by
  intro x hx y hy hyp z hz
  have := d8_keccakF (d8Inst_rel hok hw hI) s (fun l hl z hz ↦ by unfold d8A; rw [ite_eq_left rfl]; exact hs l hl z hz)
    (x + 5 * y) (by omega) (by omega) z hz
  unfold d8A at this
  rwa [ite_eq_right (by omega), show (x + 5 * y) / 5 = y by omega, show (x + 5 * y) % 5 = x by omega] at this

end Sound

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.d8_inst_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.d8_inst_keccakF
