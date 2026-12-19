-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.Gates
import RecCircuit.D8t

/-!
# The checker for D8t's Keccak-f, and its soundness

`keccakOk8` is the analogue of `keccakOk` (`Check.lean`) for a `Keccak8T` instance recorded by `Builder.permute8`: every
recorded value is pushed by a slot of the expected formula (`D8.thetaC` at a Θ row's roles 5 and 6, a D unit
`D8.dUnit r`, `D8.thetaB y` at role `y`, `D8.chiX x`, with ι's `κ`) whose row holds the recorded values at the cells the
formula reads: the Θ row `(x, z)` the state's column `A_j[x + 5y][z]` at cell `y` (and the D value at cell 7), the D
slot the two column sums, the Χ row of `(y', z')` the `b`s `ρπ` brings.

`keccak_rel8`: on a witness satisfying the circuit, a checked instance satisfies `D8Rel`, the rows' constraints of
`D8t.lean`, with every field derived from the gates (the wiring `pull`, `slot0`, `slot1`, `role7`, `bIn`, `chi` from
the cells the checker reads in the final view, through the copy argument: `Ctx.gate_val`). `keccak_out8`: so on bits its
output is Keccak-f of its input.
-/

namespace RecCircuit

open Primitives PcsCircuit PcsCircuit.Builder LeanVM.Parameters

namespace Ctx

variable (X : Ctx)

end Ctx

/-! ## The values of a recorded instance -/

namespace Keccak8T

def A (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j l z : ℕ) : K := X.val w ((t.a.getD j #[]).getD (64 * l + z) NONE)
def Cf (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j x z : ℕ) : K := X.val w ((t.c.getD j #[]).getD (64 * x + z) NONE)
def C2f (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j x z : ℕ) : K := X.val w ((t.c2.getD j #[]).getD (64 * x + z) NONE)
def Df (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j x z : ℕ) : K := X.val w ((t.d.getD j #[]).getD (64 * x + z) NONE)
def Bf (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j l z : ℕ) : K := X.val w ((t.b.getD j #[]).getD (64 * l + z) NONE)

/-- The rows' cells as `D8Rel` has them: Θ cell `r` of row `(x, z)` (`A` at `r < 5`, `D` at 7), Χ cell `x'` of row
`(y', z')` (the `b` brought there), the D slot's cells (the two column sums). -/
def Tc (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j x z r : ℕ) : K :=
  if r < 5 then A X w t j (x + 5 * r) z else if r = 7 then Df X w t j x z else 0

def IOf (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j y z : ℕ) : K := X.val w ((t.io.getD j #[]).getD (64 * y + z) NONE)

def Xc (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j y z x' : ℕ) : K :=
  if x' < 5 then Bf X w t j (piInv (x' + 5 * y)) ((z + 64 - rho (piInv (x' + 5 * y))) % 64)
  else if x' = 7 then IOf X w t j y z else 0

def Sc (X : Ctx) (w : ℕ → K) (t : Keccak8T) (j x z s : ℕ) : K :=
  if s = 0 then Cf X w t j ((x + 4) % 5) z else C2f X w t j ((x + 1) % 5) ((z + 63) % 64)

end Keccak8T

namespace Ctx

variable {X : Ctx} {w : ℕ → K}

theorem lookup5 (f : ℕ → ℕ) (c : ℕ) (hc : c < 5) :
    ((List.range 5).map fun y => (y, f y)).lookup c = some (f c) := by
  interval_cases c <;> simp [List.range_succ, List.lookup_cons]

theorem cellVal5 (f : ℕ → ℕ) (c : ℕ) (hc : c < 5) :
    X.cellVal w ((List.range 5).map fun y => (y, f y)) c = X.val w (f c) := by
  rw [cellVal, lookup5 f c hc, Option.getD_some]

theorem cellVal5_lt (f : ℕ → ℕ) (v c : ℕ) (hc : c < 5) :
    X.cellVal w (((List.range 5).map fun y => (y, f y)) ++ [(7, v)]) c = X.val w (f c) := by
  simp only [cellVal, List.lookup_append, lookup5 f c hc, Option.some_or, Option.getD_some]

theorem cellVal5_seven (f : ℕ → ℕ) (v : ℕ) :
    X.cellVal w (((List.range 5).map fun y => (y, f y)) ++ [(7, v)]) 7 = X.val w v := by
  have h : ((List.range 5).map fun y => (y, f y)).lookup 7 = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp; omega
  simp only [cellVal, List.lookup_append, h, Option.none_or, List.lookup_cons_self, Option.getD_some]

/-- A column sum's gate: the five values at its cells. -/
theorem colsum_val (G : X.Good w) {v : ℕ} {f : ℕ → ℕ}
    (h : X.gate v D8.thetaC 0 ((List.range 5).map fun y => (y, f y)) = true) :
    X.val w v = X.val w (f 0) + X.val w (f 1) + X.val w (f 2) + X.val w (f 3) + X.val w (f 4) := by
  rw [G.gate h, D8.eval_thetaC, add_zero, cellVal5 f 0 (by norm_num), cellVal5 f 1 (by norm_num),
    cellVal5 f 2 (by norm_num), cellVal5 f 3 (by norm_num), cellVal5 f 4 (by norm_num)]

/-- **A checked D8t Keccak-f instance satisfies the rows' constraints** (`D8Rel`), every field from a gate. -/
theorem keccak_rel8 (G : X.Good w) {t : Keccak8T} (h : X.keccakOk8 t = true) :
    D8Rel t.lastPlanes (Keccak8T.A X w t) (Keccak8T.Tc X w t) (Keccak8T.Xc X w t) (Keccak8T.Sc X w t) := by
  unfold keccakOk8 at h
  beta_reduce at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hL, hC⟩, hD⟩, hB⟩, hX⟩, hIO⟩ := h
  -- The column sums.
  have hCs : ∀ j < 24, ∀ x < 5, ∀ z < 64,
      Keccak8T.Cf X w t j x z = Keccak8T.A X w t j (x + 5 * 0) z + Keccak8T.A X w t j (x + 5 * 1) z +
        Keccak8T.A X w t j (x + 5 * 2) z + Keccak8T.A X w t j (x + 5 * 3) z + Keccak8T.A X w t j (x + 5 * 4) z ∧
      Keccak8T.C2f X w t j x z = Keccak8T.A X w t j (x + 5 * 0) z + Keccak8T.A X w t j (x + 5 * 1) z +
        Keccak8T.A X w t j (x + 5 * 2) z + Keccak8T.A X w t j (x + 5 * 3) z + Keccak8T.A X w t j (x + 5 * 4) z := by
    intro j hj x hx z hz
    have hu : 64 * x + z < 320 := by omega
    have g := allBelow_spec (allBelow_spec hC j hj) (64 * x + z) hu
    simp only [Bool.and_eq_true] at g
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    rw [e1, e2] at g
    have hf := fun (v : ℕ) (hv : X.gate v D8.thetaC 0
        ((List.range 5).map fun y => (y, (t.a.getD j #[]).getD (64 * (x + 5 * y) + z) NONE)) = true) =>
      colsum_val (f := fun y => (t.a.getD j #[]).getD (64 * (x + 5 * y) + z) NONE) G hv
    exact ⟨hf _ g.1, hf _ g.2⟩
  -- The D values.
  have hDs : ∀ j < 24, ∀ x < 5, ∀ z < 64, Keccak8T.Df X w t j x z =
      Keccak8T.Cf X w t j ((x + 4) % 5) z + Keccak8T.C2f X w t j ((x + 1) % 5) ((z + 63) % 64) := by
    intro j hj x hx z hz
    have hu : 64 * x + z < 320 := by omega
    have hg := allBelow_spec (allBelow_spec hD j hj) (64 * x + z) hu
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    rw [e1, e2] at hg
    rw [Keccak8T.Df, G.gate hg, D8.eval_dUnit, add_zero, cellVal_cons_self, cellVal_cons_ne _ _ (by omega),
      cellVal_cons_self]
    rfl
  -- The Θ rows' `b = A + D`.
  have hBs : ∀ j < 24, ∀ l < 25, (j < 23 ∨ Builder.PI l / 5 < t.lastPlanes) → ∀ z < 64,
      Keccak8T.Bf X w t j l z = Keccak8T.A X w t j l z + Keccak8T.Df X w t j (l % 5) z := by
    intro j hj l hl hmade z hz
    have g := allBelow_spec (allBelow_spec (allBelow_spec hB j hj) l hl) z hz
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq] at g
    have g := g.resolve_left (not_not.mpr hmade)
    have hl5 : l / 5 < 5 := by omega
    rw [Keccak8T.Bf, G.gate g, D8.eval_thetaB, add_zero, cellVal_cons_self, cellVal_cons_ne _ _ (by omega),
      cellVal_cons_self]
    rfl
  -- ι's cell 7: a one at plane 0 where `RC_j[z]` is set, else the row's own spare zero.
  have hI7 : ∀ j < 24, ∀ y < 5, (j < 23 ∨ y < t.lastPlanes) → ∀ z < 64,
      Keccak8T.IOf X w t j y z = if y = 0 then rcBit j z else 0 := by
    intro j hj y hy hjy z hz
    have hyp : y < planesAt8 t j := by
      unfold planesAt8
      by_cases h23 : j = 23
      · subst h23; simp only [beq_self_eq_true, ite_true]; omega
      · have : (j == 23) = false := by simpa using h23
        simp only [this, Bool.false_eq_true, ite_false]; exact hy
    have g := allBelow_spec (allBelow_spec (allBelow_spec hIO j hj) y hyp) z hz
    rw [Keccak8T.IOf, G.gate g, add_zero]
    by_cases h0 : y = 0
    · by_cases hb : (LeanVM.Parameters.keccakRC.getD j 0).toNat.testBit z = true
      · rw [if_pos (And.intro (by simpa using h0) hb), eval_onePoly, if_pos h0, rcBit, ofBool, if_pos hb]
      · rw [if_neg (fun hh => hb hh.2), eval_spare, if_pos h0, rcBit, ofBool, if_neg hb]
    · rw [if_neg (fun hh => h0 (by simpa using hh.1)), eval_spare, if_neg h0]
  -- The Χ rows' outputs.
  have hChi : ∀ j < 24, ∀ x < 5, ∀ y < 5, (j < 23 ∨ y < t.lastPlanes) → ∀ z < 64,
      Keccak8T.A X w t (j + 1) (x + 5 * y) z =
        chiRow (Keccak8T.Xc X w t j y z) x + (if x = 0 then Keccak8T.Xc X w t j y z 7 else 0) := by
    intro j hj x hx y hy hjy z hz
    have hu : 64 * x + z < 320 := by omega
    have hyp : y < planesAt8 t j := by
      unfold planesAt8
      by_cases h23 : j = 23
      · subst h23; simp only [beq_self_eq_true, ite_true]; omega
      · have : (j == 23) = false := by simpa using h23
        simp only [this, Bool.false_eq_true, ite_false]; exact hy
    have g := allBelow_spec (allBelow_spec (allBelow_spec hX j hj) y hyp) (64 * x + z) hu
    have e1 : (64 * x + z) / 64 = x := by omega
    have e2 : (64 * x + z) % 64 = z := by omega
    rw [e1, e2] at g
    have m1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have m2 : (x + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    by_cases h0 : x = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true] at g
      rw [Keccak8T.A, G.gate g, D8.eval_chiIota, add_zero, cellVal5_lt _ _ 0 (by norm_num),
        cellVal5_lt _ _ 2 (by norm_num), cellVal5_lt _ _ 1 (by norm_num), cellVal5_seven]
      have e : ∀ c : ℕ → F64, chiRow c 0 = c 0 + c 2 + c 1 * c 2 := fun c => rfl
      rw [e]
      simp only [Keccak8T.Xc, Keccak8T.Bf, Keccak8T.IOf, show (0 : ℕ) < 5 by norm_num, show (1 : ℕ) < 5 by norm_num,
        show (2 : ℕ) < 5 by norm_num, show ¬ ((7 : ℕ) < 5) by norm_num, ite_true, ite_false, if_true]
    · have hb : (x == 0) = false := by simpa using h0
      simp only [hb, Bool.false_eq_true, ite_false] at g
      rw [Keccak8T.A, G.gate g, D8.eval_chiX, add_zero, cellVal5 _ x hx, cellVal5 _ _ m1, cellVal5 _ _ m2]
      simp only [chiRow, Keccak8T.Xc, Keccak8T.Bf, hx, m1, m2, ite_true, h0, ite_false, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj y hy hL z hz => by simpa [Keccak8T.Xc] using hI7 j hj y hy hL z hz,
    fun j hj y hy hL x hx z hz => hChi j hj x hx y hy hL z hz⟩
  · intro j hj x hx y hy z hz
    simp [Keccak8T.Tc, hy]
  · intro j hj x hx z hz
    have := (hCs j hj ((x + 4) % 5) (Nat.mod_lt _ (by norm_num)) z hz).1
    simp [Keccak8T.Sc, thC, Keccak8T.Tc, this]
  · intro j hj x hx z hz
    have := (hCs j hj ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)) ((z + 63) % 64) (Nat.mod_lt _ (by norm_num))).2
    simp [Keccak8T.Sc, thC, Keccak8T.Tc, this]
  · intro j hj x hx z hz
    have := hDs j hj x hx z hz
    simp [Keccak8T.Tc, dSlot, Keccak8T.Sc, this]
  · intro j hj y' hy' hL x' hx' z' hz'
    have hl : piInv (x' + 5 * y') < 25 := piInv_lt _ (by omega)
    have hpi : Builder.PI (piInv (x' + 5 * y')) = x' + 5 * y' := keccakPi_piInv _ (by omega)
    have hz0 : (z' + 64 - rho (piInv (x' + 5 * y'))) % 64 < 64 := Nat.mod_lt _ (by decide)
    have hmade : j < 23 ∨ Builder.PI (piInv (x' + 5 * y')) / 5 < t.lastPlanes := by
      rw [hpi]
      have : (x' + 5 * y') / 5 = y' := by omega
      rw [this]; exact hL
    have := hBs j hj _ hl hmade _ hz0
    rw [Keccak8T.Xc, if_pos hx', this, thB]
    have hl5 : piInv (x' + 5 * y') / 5 < 5 := by omega
    simp only [Keccak8T.Tc, hl5, if_true, d8_lane_eq]
    simp

/-- **A checked D8t Keccak-f instance computes Keccak-f[1600] on bits**, on the lanes of its last round's planes made
(every lane when `lastPlanes = 5`). -/
theorem keccak_out8 (G : X.Good w) {t : Keccak8T} (h : X.keccakOk8 t = true) (s : PcsCircuit.Bits)
    (hs : ∀ l < 25, ∀ z < 64, Keccak8T.A X w t 0 l z = ofBool (s l z)) :
    ∀ l < 25, l / 5 < t.lastPlanes → ∀ z < 64,
      Keccak8T.A X w t 24 l z = ofBool (PcsCircuit.KeccakBits.keccakF s l z) :=
  d8_keccakF (keccak_rel8 G h) s hs

end Ctx

end RecCircuit

/-- info: 'RecCircuit.Ctx.keccak_rel8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.Ctx.keccak_rel8

/-- info: 'RecCircuit.Ctx.keccak_out8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCircuit.Ctx.keccak_out8
