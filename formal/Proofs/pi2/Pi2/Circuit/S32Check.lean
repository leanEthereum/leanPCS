module

public import Pi2.Circuit.S32Roles
public import Pi2.Circuit.D8Check

/-!
# S32's Keccak-f instances in the compiled circuit

An S32 Keccak-f instance (`S32Inst`): its round rows (`24 · 64`: round `j`'s slice `z` at `64j + z`, the θ row for
`j = 0`, a slice row after) and its χ rows, as final row numbers. A row's table cell `i` is at `at32 i` in it
(`Spec.Pi2.Compile.at32`). `s32InstOk`, an evaluable check against the circuit and a flow, asks that the rows have S32's
regions and that every cell they read holds the value `keccak32.rs` places there, named by its producer: cell
`25 + x` the previous slice's column push, cell 30 (slice rows) a constant slot's push (ι), the lanes round `j − 1`'s
pushes at the lanes ρπ sends there; the χ rows' cells round 23's pushes and ι. Then on any satisfying witness
(`s32_inst_keccakF`), the χ rows push `keccakF1600` of the state the θ rows hold.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile Lay

/-- **An S32 Keccak-f instance**: its round rows and χ rows (final row numbers) and the last round's planes made. -/
structure S32Inst where
  rows : Array Nat
  chi : Array Nat
  planes : Nat
  deriving Inhabited

namespace S32Inst

/-- Round `j`'s row of slice `z`'s first position. -/
def rw (I : S32Inst) (j z : Nat) : Nat := I.rows.getD (64 * j + z) 0 * 32

/-- The χ row holding (plane `y`, slice `z`)'s first position. -/
def cq (I : S32Inst) (y z : Nat) : Nat := I.chi.getD (planeRow y z).1 0 * 32

end S32Inst

section Checks

variable (c : Layout.Circuit) (F : Flow) (I : S32Inst)

/-- **Round `j`'s row of slice `z`**: S32's θ (`j = 0`) or slice region; the table cells `0 .. 30` it reads placed;
cell `25 + x` the previous slice's push at `25 + x`; for `j ≥ 1` cell 30 ι's constant and lane `x' + 5y'` round
`j − 1`'s push of the lane ρπ brings. -/
def s32RowOk (j z : Nat) : Bool :=
  let q := I.rw j z
  decide (q + 32 ≤ size c) && rowRoles c q == s32RowList (j == 0) &&
    (List.range 30).all (fun r ↦ F.cellAt (q + at32 r) != noneV) &&
    (List.range 5).all (fun x ↦
      F.producerOf (F.cellAt (q + at32 (25 + x))) == I.rw j ((z + 63) % 64) + at32 (25 + x)) &&
    (j == 0 ||
      (F.cellAt (q + at32 30) != noneV &&
        (let p := F.producerOf (F.cellAt (q + at32 30))
         decide (p < size c) && formulaAt c p == .expr (constPoly (rcBit (j - 1) z))) &&
        (List.range 25).all fun l ↦
          F.producerOf (F.cellAt (q + at32 l)) ==
            I.rw (j - 1) (srcSlice (l % 5) (l / 5) z) + at32 (srcLane (l % 5) (l / 5))))

/-- **The χ row of (plane `y`, slice `z`)**: S32's χ region; its plane-row `k`'s cells round 23's pushes of the lanes
ρπ brings, cell `25 + k` ι's constant. -/
def s32ChiOk (y z : Nat) : Bool :=
  let q := I.cq y z
  let k := (planeRow y z).2
  decide (q + 32 ≤ size c) && rowRoles c q == s32ChiList &&
    (List.range 5).all (fun x' ↦ F.cellAt (q + at32 (5 * k + x')) != noneV &&
      F.producerOf (F.cellAt (q + at32 (5 * k + x'))) == I.rw 23 (srcSlice x' y z) + at32 (srcLane x' y)) &&
    F.cellAt (q + at32 (25 + k)) != noneV &&
    (let p := F.producerOf (F.cellAt (q + at32 (25 + k)))
     decide (p < size c) && formulaAt c p == .expr (constPoly (if y = 0 then rcBit 23 z else 0)))

/-- **The instance check**: rows of 32, a constant-free circuit, every round row and every χ row made. -/
def s32InstOk : Bool :=
  c.logWidth == 5 && c.kappa.isEmpty && decide (1 ≤ I.planes) && decide (I.planes ≤ 5) &&
    allFrom (fun j ↦ allFrom (fun z ↦ s32RowOk c F I j z) 0 64) 0 24 &&
    allFrom (fun y ↦ allFrom (fun z ↦ s32ChiOk c F I y z) 0 64) 0 I.planes

end Checks

/-! ## Soundness -/

section Sound

variable {c : Layout.Circuit} {F : Flow} {I : S32Inst} {w : Nat → K}

theorem s32RowOk_spec {j z : Nat} (h : s32RowOk c F I j z = true) :
    I.rw j z + 32 ≤ size c ∧ rowRoles c (I.rw j z) = s32RowList (j == 0) ∧
      (∀ r < 30, F.cellAt (I.rw j z + at32 r) ≠ noneV) ∧
      (∀ x < 5, F.producerOf (F.cellAt (I.rw j z + at32 (25 + x))) = I.rw j ((z + 63) % 64) + at32 (25 + x)) ∧
      (j = 0 ∨ (F.cellAt (I.rw j z + at32 30) ≠ noneV ∧ F.producerOf (F.cellAt (I.rw j z + at32 30)) < size c ∧
        formulaAt c (F.producerOf (F.cellAt (I.rw j z + at32 30))) = .expr (constPoly (rcBit (j - 1) z)) ∧
        ∀ l < 25, F.producerOf (F.cellAt (I.rw j z + at32 l)) =
          I.rw (j - 1) (srcSlice (l % 5) (l / 5) z) + at32 (srcLane (l % 5) (l / 5)))) := by
  unfold s32RowOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem s32ChiOk_spec {y z : Nat} (h : s32ChiOk c F I y z = true) :
    I.cq y z + 32 ≤ size c ∧ rowRoles c (I.cq y z) = s32ChiList ∧
      (∀ x' < 5, F.cellAt (I.cq y z + at32 (5 * (planeRow y z).2 + x')) ≠ noneV ∧
        F.producerOf (F.cellAt (I.cq y z + at32 (5 * (planeRow y z).2 + x'))) =
          I.rw 23 (srcSlice x' y z) + at32 (srcLane x' y)) ∧
      F.cellAt (I.cq y z + at32 (25 + (planeRow y z).2)) ≠ noneV ∧
      F.producerOf (F.cellAt (I.cq y z + at32 (25 + (planeRow y z).2))) < size c ∧
      formulaAt c (F.producerOf (F.cellAt (I.cq y z + at32 (25 + (planeRow y z).2)))) =
        .expr (constPoly (if y = 0 then rcBit 23 z else 0)) := by
  unfold s32ChiOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, fun x' hx' ↦ ⟨(h3 x' hx').1, (h3 x' hx').2⟩, h4, h5, h6⟩

theorem s32InstOk_spec (h : s32InstOk c F I = true) :
    c.logWidth = 5 ∧ c.kappa = [] ∧ 1 ≤ I.planes ∧ I.planes ≤ 5 ∧
      (∀ j < 24, ∀ z < 64, s32RowOk c F I j z = true) ∧ (∀ y < I.planes, ∀ z < 64, s32ChiOk c F I y z = true) := by
  unfold s32InstOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨hw, hk, h1, h5, hr, hc⟩ := h
  refine ⟨hw, hk, h1, h5, fun j hj z hz ↦ ?_, fun y hy z hz ↦ ?_⟩
  · exact (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp hr j (Nat.zero_le _) hj) z (Nat.zero_le _) hz
  · exact (allFrom_iff _ _ _).mp ((allFrom_iff _ _ _).mp hc y (Nat.zero_le _) hy) z (Nat.zero_le _) hz

/-- The push of role `r` of a row with known roles, in a constant-free circuit. -/
theorem push_role' {q r : Nat} {roles : List Layout.Formula} {P : Layout.Poly} (hk : c.kappa = [])
    (hq : q % width c = 0) (hr : r < width c) (hroles : rowRoles c q = roles) (hne : roles ≠ [])
    (hP : roles.getD r .forward = .expr P) : push c w (q + r) = P.eval (fun i ↦ w (q + i)) := by
  rw [push_expr (by rw [formulaAt_row hq hr hroles hne, hP]) hk, rowCells_row hq hr]

theorem width_eq32 (h : c.logWidth = 5) : width c = 32 := by unfold width; rw [h]; rfl

theorem lin_iff (j : Nat) : (j == 0) = true ↔ j = 0 := by simp

/-- The output of an S32 instance at lane `l`, slice `z`: the χ push. -/
def s32Out (c : Layout.Circuit) (I : S32Inst) (w : Nat → K) (l z : Nat) : K :=
  push c w (I.cq (l / 5) z + at32 (5 * (planeRow (l / 5) z).2 + l % 5))

/-- **A checked S32 instance's rows satisfy `S32Rel`** on a satisfying witness, a row's cells read in the table's
order. -/
theorem s32Inst_rel (hok : F.ok c = true) (hw : Satisfied c w) (hI : s32InstOk c F I = true) :
    S32Rel I.planes (fun l z ↦ w (I.rw 0 z + at32 l)) (s32Out c I w) (fun j z r ↦ w (I.rw j z + at32 r))
      (fun n r ↦ w (I.chi.getD n 0 * 32 + at32 r)) := by
  obtain ⟨hW, hk, _, _, hrow, hchi⟩ := s32InstOk_spec hI
  have hsize := ((F.ok_iff c).mp hok).1
  have cp : ∀ {q p : Nat}, q < size c → F.cellAt q ≠ noneV → F.producerOf (F.cellAt q) = p → p < size c →
      w q = push c w p := by
    intro q p hq hu hp hps
    rw [F.cell_push c hok hw hq hu (by rw [hp]; omega), hp]
  have hR := fun {j z} (hj : j < 24) (hz : z < 64) ↦ s32RowOk_spec (hrow j hj z hz)
  have hC := fun {y z} (hy : y < I.planes) (hz : z < 64) ↦ s32ChiOk_spec (hchi y hy z hz)
  have rw_mod : ∀ j z, I.rw j z % width c = 0 := fun j z ↦ by
    rw [width_eq32 hW]; unfold S32Inst.rw; exact Nat.mul_mod_left _ _
  have cq_mod : ∀ y z, I.cq y z % width c = 0 := fun y z ↦ by
    rw [width_eq32 hW]; unfold S32Inst.cq; exact Nat.mul_mod_left _ _
  have w32 := width_eq32 hW
  -- A round row's lane push is `thetaPush`.
  have lane_push : ∀ {j z l}, j < 24 → z < 64 → l < 25 →
      push c w (I.rw j z + at32 l) = thetaPush j (fun r ↦ w (I.rw j z + at32 r)) l := by
    intro j z l hj hz hl
    have := at32_le l
    rw [push_role' (P := (((stateB (j == 0) (l % 5) (l / 5)).add (column32 (l % 5 + 4) (j == 0))).linear
        (at32 (25 + (l % 5 + 1) % 5)) 1).build) hk (rw_mod j z) (by omega) (hR hj hz).2.1 (s32RowList_ne _)
        (by rw [s32Row_lane _ hl]; rfl), s32_lane_eval _ (lin_iff j)]
  have m63 : ∀ z, (z + 63) % 64 < 64 := fun z ↦ Nat.mod_lt _ (by decide)
  have hsl : ∀ x y z, srcSlice x y z < 64 := fun _ _ _ ↦ Nat.mod_lt _ (by decide)
  have hla : ∀ x y, srcLane x y < 25 := fun _ _ ↦ piInv_lt
  refine ⟨fun _ _ _ _ ↦ rfl, ?sums, ?iota, ?bIn, ?bLast, ?iotaLast, ?out⟩
  · intro j hj z hz x hx
    obtain ⟨h1, _, h3, h4, _⟩ := hR hj hz
    have := at32_le (25 + x)
    rw [cp (by omega) (h3 (25 + x) (by omega)) (h4 x hx) (by have := (hR hj (m63 z)).1; omega),
      push_role' hk (rw_mod j _) (by omega) (hR hj (m63 z)).2.1 (s32RowList_ne _) (s32Row_col _ hx),
      s32_col_eval _ (lin_iff j)]
  · intro j hj1 hj z hz
    obtain ⟨h1, _, _, _, h5⟩ := hR hj hz
    obtain ⟨hc, hp, hf, _⟩ := h5.resolve_left (by omega)
    have := at32_le 30
    rw [cp (by omega) hc rfl hp, push_expr hf hk, constPoly_eval]
  · intro j hj y' hy' x' hx' z' hz'
    obtain ⟨h1, _, h3, _, h5⟩ := hR (j := j + 1) (by omega) hz'
    obtain ⟨_, _, _, hl⟩ := h5.resolve_left (by omega)
    have hl' := hl (x' + 5 * y') (by omega)
    rw [show (x' + 5 * y') % 5 = x' by omega, show (x' + 5 * y') / 5 = y' by omega, Nat.add_sub_cancel] at hl'
    have := at32_le (x' + 5 * y'); have := at32_le (srcLane x' y')
    rw [cp (by omega) (h3 _ (by omega)) hl' (by have := (hR (j := j) (by omega) (hsl x' y' z')).1; omega),
      lane_push (by omega) (hsl x' y' z') (hla x' y')]
    rfl
  · intro y' hy' hL x' hx' z' hz'
    obtain ⟨h1, _, h3, _⟩ := hC hL hz'
    have := at32_le (5 * (planeRow y' z').2 + x'); have := at32_le (srcLane x' y')
    show w (I.cq y' z' + at32 (5 * (planeRow y' z').2 + x')) = _
    rw [cp (by omega) (h3 x' hx').1 (h3 x' hx').2
      (by have := (hR (j := 23) (by omega) (hsl x' y' z')).1; omega),
      lane_push (by omega) (hsl x' y' z') (hla x' y')]
    rfl
  · intro y hy hL z hz
    obtain ⟨h1, _, _, h4, h5, h6⟩ := hC hL hz
    have := at32_le (25 + (planeRow y z).2)
    show w (I.cq y z + at32 (25 + (planeRow y z).2)) = _
    rw [cp (by omega) h4 rfl h5, push_expr h6 hk, constPoly_eval]
  · intro y hy hL x hx z hz
    obtain ⟨h1, h2, _⟩ := hC hL hz
    have hk5 : (planeRow y z).2 < 5 := Nat.mod_lt _ (by decide)
    have := at32_le (5 * (planeRow y z).2 + x)
    unfold s32Out
    rw [show (x + 5 * y) / 5 = y by omega, show (x + 5 * y) % 5 = x by omega,
      push_role' hk (cq_mod y z) (by omega) h2 s32ChiList_ne (s32Chi_role hk5 hx), s32_chi_eval]
    rfl

/-- **A checked S32 instance computes Keccak-f[1600]**: on a satisfying witness whose θ rows hold the bits of a state
`s` (lane `l` of slice `z` at table cell `l`, placed at `at32 l`), the χ rows push `keccakF1600 s`, on the planes made. -/
theorem s32_inst_keccakF (hok : F.ok c = true) (hw : Satisfied c w) (hI : s32InstOk c F I = true)
    (s : KeccakState) (hs : ∀ l < 25, ∀ z < 64, w (I.rw 0 z + at32 l) = wordsOf s l z) :
    ∀ l < 25, l / 5 < I.planes → ∀ z < 64, s32Out c I w l z = wordsOf (keccakF1600 s) l z :=
  s32_keccakF (s32Inst_rel hok hw hI) s hs

end Sound

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.s32_inst_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.s32_inst_keccakF
