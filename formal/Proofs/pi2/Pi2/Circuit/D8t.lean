module

public import Pi2.Circuit.Rounds
public import Pi2.Circuit.Poly
public import Spec.Pi2.Compile.Keccak

/-!
# D8t's Keccak-f[1600]: the rows' constraints hold iff the outputs are Keccak-f of the inputs

D8t (`crates/leanvm/rec/src/circuit/keccak8.rs`, `Spec.Pi2.Compile.permute8`): rows of 8 positions, two row arrays a
round. This file states the **formulas** (`Spec.Pi2.Compile.initD8`'s regions, evaluated: `theta_eval`, `chi_eval`,
`d_eval`) and the **wiring** the copy argument gives (every cell holds the push its value's producer makes), and
proves:

* `d8_keccakF` (soundness): any assignment of the cells satisfying them, on the bits of a state, has outputs
  `keccakF1600` of it, on the lanes of the last round's planes made;
* `d8_complete`: the honest assignment of a state satisfies them, outputs `keccakF1600`;
* `d8t_correct`: outputs `o` are carried by some satisfying assignment iff `o = keccakF1600 s`.

**Model.** Round `j < 24`. Θ row `(x, z)` (`T j x z`, cells `r < 8`): roles 0–4 hold `A_j[x + 5y, z]` (the state:
the permutation's input for `j = 0`, round `j − 1`'s χ outputs after) and push `b = c_y + c_7`; roles 5 and 6 push
the column sum `Σ_(y<5) c_y`; cell 7 holds `D_j[x][z]`. Χ row `(y', z')` (`X j y' z'`): cells 0–4 hold the `b` that
`ρπ` sends and roles 0–4 push `χ_x = c_x + c_(x+2) + c_(x+1)·c_(x+2)`, role 0 plus cell 7 (ι: a one at plane 0 where
`RC_j[z']` is set, else the row's role-6 spare, 0). The D slot of `(x, z)` (`S j x z`: roles 5 and 6 of a Χ row, or
two cells of a `d` row's unit; the same formula `c_s + c_(s+1)` at either place) holds the column sums of Θ rows
`(x − 1, z)` and `(x + 1, z − 1)` and pushes `D`. The last round's Χ rows are those of planes `y' < L` only.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile

/-! ## The formulas of D8t's rows -/

/-- Θ roles 0–4: `b_y = c_y + c_7`. -/
def thB (c : ℕ → K) (y : ℕ) : K := c y + c 7

/-- Θ roles 5 and 6: the column sum `C = Σ_(y<5) c_y`. -/
def thC (c : ℕ → K) : K := c 0 + c 1 + c 2 + c 3 + c 4

/-- The D slot: `D = c_s + c_(s+1)`, on its two cells `e`. -/
def dSlot (e : ℕ → K) : K := e 0 + e 1

/-- Χ roles 0–4 (without ι): `χ_x = c_x + c_(x+2) + c_(x+1)·c_(x+2)`. -/
def chiRow (c : ℕ → K) (x : ℕ) : K := c x + c ((x + 2) % 5) + c ((x + 1) % 5) * c ((x + 2) % 5)

/-- The roles of `keccak8/theta`, `keccak8/chi` and `keccak8/d` (`D8::new`). -/
def d8ThetaRoles : Array Layout.Formula :=
  ((Array.range 5).map fun y ↦ expr ((PolyBuilder.mk []).linear y 1 |>.linear 7 1)) ++
    #[expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])),
      expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])), spare]

def d8ChiRoles : Array Layout.Formula :=
  #[expr ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1),
    expr (chi8 1), expr (chi8 2), expr (chi8 3), expr (chi8 4), dUnit 5, spare, .forward]

def d8DRoles : Array Layout.Formula := (Array.range 8).map fun c ↦ if c % 2 == 0 then dUnit c else spare

/-! ### What the formulas evaluate to -/

theorem ofLane_one : K.ofLane 1 = 1 := rfl

theorem theta_b_eval (y : ℕ) (c : ℕ → K) :
    ((PolyBuilder.mk []).linear y 1 |>.linear 7 1).build.eval c = thB c y := by
  rw [build_eval, sem_linear, sem_linear, sem_empty, ofLane_one, thB]; ring

theorem theta_c_eval (c : ℕ → K) :
    ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])).build.eval c = thC c := by
  rw [build_eval]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    sem_linear, sem_empty, ofLane_one, thC]
  ring

theorem chi_iota_eval (c : ℕ → K) :
    ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1).build.eval c =
      chiRow c 0 + c 7 := by
  rw [build_eval, sem_linear, sem_quadratic _ _ _ _ _ (by decide), sem_linear, sem_linear, sem_empty, ofLane_one,
    chiRow]
  ring

theorem chi8_eval (x : ℕ) (c : ℕ → K) : (chi8 x).build.eval c = chiRow c x := by
  have h2 : max ((x + 1) % 5) ((x + 2) % 5) ≠ linearKey := by unfold linearKey; omega
  rw [build_eval, chi8, sem_quadratic _ _ _ _ _ h2, sem_linear, sem_linear, sem_empty, ofLane_one, chiRow]
  ring

theorem dUnit_eq (s : ℕ) : dUnit s = .expr ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build := rfl

theorem dUnit_poly_eval (s : ℕ) (c : ℕ → K) :
    ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build.eval c = c s + c (s + 1) := by
  rw [build_eval, sem_linear, sem_linear, sem_empty, ofLane_one]
  ring

/-! ## The constraints of D8t's Keccak-f on rows -/

/-- **The constraints of D8t's Keccak-f on rows.** `A j l z`: the state's cell `l`, bit `z` before round `j` (`A 0`
the input, `A 24` the output on the planes made); `T j x z r`: Θ row `(x, z)`'s cell `r`; `X j y' z' r`: Χ row
`(y', z')`'s cell `r`; `S j x z s`: the D slot of `(x, z)`'s cell `s ∈ {0, 1}`. -/
structure D8Rel (L : ℕ) (A : ℕ → ℕ → ℕ → K) (T X S : ℕ → ℕ → ℕ → ℕ → K) : Prop where
  /-- Θ roles 0–4 hold the state. -/
  pull : ∀ j < 24, ∀ x < 5, ∀ y < 5, ∀ z < 64, T j x z y = A j (x + 5 * y) z
  /-- The D slot's cells hold the column sums (roles 5 and 6 of Θ rows `(x − 1, z)` and `(x + 1, z − 1)`). -/
  slot0 : ∀ j < 24, ∀ x < 5, ∀ z < 64, S j x z 0 = thC (T j ((x + 4) % 5) z)
  slot1 : ∀ j < 24, ∀ x < 5, ∀ z < 64, S j x z 1 = thC (T j ((x + 1) % 5) ((z + 63) % 64))
  /-- Θ cell 7 holds the D slot's push. -/
  role7 : ∀ j < 24, ∀ x < 5, ∀ z < 64, T j x z 7 = dSlot (S j x z)
  /-- Χ cells 0–4 hold Θ's `b` at the lane `ρπ` sends there: cell `x'` of row `(y', z')` is `b_y` of Θ row
  `(l mod 5, z₀)` for `l = π⁻¹(x' + 5y')`, `y = l / 5`, `z₀ = z' − ρ_l`. -/
  bIn : ∀ j < 24, ∀ y' < 5, (j < 23 ∨ y' < L) → ∀ x' < 5, ∀ z' < 64,
    X j y' z' x' = thB (T j (piInv (x' + 5 * y') % 5) ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64))
      (piInv (x' + 5 * y') / 5)
  /-- ι: Χ cell 7 holds a one at plane 0 where `RC_j[z]` is set, else `0`. -/
  iota7 : ∀ j < 24, ∀ y < 5, (j < 23 ∨ y < L) → ∀ z < 64, X j y z 7 = if y = 0 then rcBit j z else 0
  /-- Χ roles 0–4 push the next state; role 0 also adds cell 7 (ι). -/
  chi : ∀ j < 24, ∀ y < 5, (j < 23 ∨ y < L) → ∀ x < 5, ∀ z < 64,
    A (j + 1) (x + 5 * y) z = chiRow (X j y z) x + (if x = 0 then X j y z 7 else 0)

/-- `thC` of a Θ row holding the state's column is `colSum`. -/
theorem thC_pull {A : ℕ → ℕ → K} {c : ℕ → K} {x z : ℕ} (h : ∀ y < 5, c y = A (x + 5 * y) z) :
    thC c = colSum A x z := by
  simp only [thC, colSum, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  simp

theorem lane_split (l : ℕ) : l % 5 + 5 * (l / 5) = l := by omega

/-- **A satisfied D8t instance satisfies the round relations** (`C` the columns' sums, `D` the slots' pushes). -/
theorem d8_toRound {L : ℕ} {A : ℕ → ℕ → ℕ → K} {T X S : ℕ → ℕ → ℕ → ℕ → K} (h : D8Rel L A T X S) :
    RoundRel L A (fun j x z ↦ colSum (A j) x z) (fun j x z ↦ dSlot (S j x z)) where
  col _ _ _ _ _ _ := rfl
  d := by
    intro j hj x hx z hz
    have e0 := h.slot0 j hj x hx z hz
    have e1 := h.slot1 j hj x hx z hz
    rw [thC_pull (fun y hy ↦ h.pull j hj _ (Nat.mod_lt _ (by decide)) y hy z hz)] at e0
    rw [thC_pull (fun y hy ↦ h.pull j hj _ (Nat.mod_lt _ (by decide)) y hy _ (Nat.mod_lt _ (by decide)))] at e1
    simp only [dSlot, e0, e1]
  chi := by
    intro j hj x hx y hy hL z hz
    have hX : ∀ x' < 5, X j y z x' = chiIn (A j) (fun x z ↦ dSlot (S j x z)) x' y z := by
      intro x' hx'
      have hl : piInv (x' + 5 * y) < 25 := piInv_lt
      rw [h.bIn j hj y hy hL x' hx' z hz, thB, chiIn,
        h.pull j hj _ (Nat.mod_lt _ (by decide)) _ (by omega) _ (Nat.mod_lt _ (by decide)),
        h.role7 j hj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), lane_split]
    rw [h.chi j hj y hy hL x hx z hz]
    have hi : (if x = 0 then X j y z 7 else 0) = if x = 0 ∧ y = 0 then rcBit j z else 0 := by
      have hio := h.iota7 j hj y hy hL z hz
      by_cases h0 : x = 0
      · by_cases h1 : y = 0
        · rw [ite_eq_left h0, ite_eq_left ⟨h0, h1⟩, hio, ite_eq_left h1]
        · rw [ite_eq_left h0, ite_eq_right (fun hh ↦ h1 hh.2), hio, ite_eq_right h1]
      · simp [h0]
    simp only [chiRow, chiOut]
    rw [hi, hX x hx, hX ((x + 2) % 5) (Nat.mod_lt _ (by decide)), hX ((x + 1) % 5) (Nat.mod_lt _ (by decide))]

/-- **D8t's Keccak-f is Keccak-f[1600]** (soundness): on the bits of a state of lanes, a satisfied instance's outputs
are `keccakF1600` of it, on the lanes of the last round's planes made (every lane for `L = 5`). -/
theorem d8_keccakF {L : ℕ} {A : ℕ → ℕ → ℕ → K} {T X S : ℕ → ℕ → ℕ → ℕ → K} (h : D8Rel L A T X S)
    (s : KeccakState) (hs : ∀ l < 25, ∀ z < 64, A 0 l z = wordsOf s l z) :
    ∀ l < 25, l / 5 < L → ∀ z < 64, A 24 l z = wordsOf (keccakF1600 s) l z :=
  roundRel_keccakF (d8_toRound h) s hs

/-! ## Completeness: the honest assignment -/

/-- The canonical D8t cells of round relations `A, C, D`: Θ cells `A` and `D`, the D slot's cells the two column
sums, Χ cells the `b`s and ι. -/
def d8Cells (A C D : ℕ → ℕ → ℕ → K) :
    (ℕ → ℕ → ℕ → ℕ → K) × (ℕ → ℕ → ℕ → ℕ → K) × (ℕ → ℕ → ℕ → ℕ → K) :=
  (fun j x z r ↦ if r < 5 then A j (x + 5 * r) z else if r = 7 then D j x z else 0,
   fun j y z x' ↦ if x' < 5 then chiIn (A j) (D j) x' y z else if x' = 7 then (if y = 0 then rcBit j z else 0) else 0,
   fun j x z s ↦ if s = 0 then C j ((x + 4) % 5) z else C j ((x + 1) % 5) ((z + 63) % 64))

/-- Round relations are a satisfied D8t instance on their canonical cells. -/
theorem round_toD8 {L : ℕ} {A C D : ℕ → ℕ → ℕ → K} (h : RoundRel L A C D) :
    D8Rel L A (d8Cells A C D).1 (d8Cells A C D).2.1 (d8Cells A C D).2.2 where
  pull := by intro j hj x hx y hy z hz; simp [d8Cells, hy]
  slot0 := by
    intro j hj x hx z hz
    rw [thC_pull (A := A j) (x := (x + 4) % 5) (z := z) (fun y hy ↦ by simp [d8Cells, hy])]
    simpa [d8Cells] using h.col j hj _ (Nat.mod_lt _ (by decide)) z hz
  slot1 := by
    intro j hj x hx z hz
    rw [thC_pull (A := A j) (x := (x + 1) % 5) (z := (z + 63) % 64) (fun y hy ↦ by simp [d8Cells, hy])]
    simpa [d8Cells] using h.col j hj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  role7 := by
    intro j hj x hx z hz
    have := h.d j hj x hx z hz
    simp [d8Cells, dSlot, this]
  bIn := by
    intro j hj y' hy' _ x' hx' z' hz'
    have hl : piInv (x' + 5 * y') < 25 := piInv_lt
    simp only [d8Cells, thB, chiIn, hx', ite_true]
    rw [ite_eq_left (by omega : piInv (x' + 5 * y') / 5 < 5)]
    simp [lane_split]
  iota7 := by
    intro j hj y hy _ z hz
    simp [d8Cells]
  chi := by
    intro j hj y hy hL x hx z hz
    rw [h.chi j hj x hx y hy hL z hz]
    have m1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have m2 : (x + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    simp only [chiRow, chiOut, d8Cells, hx, m1, m2, ite_true, show ¬ ((7 : ℕ) < 5) by decide, ite_false]
    by_cases h0 : x = 0 <;> by_cases h1 : y = 0 <;> simp [h0, h1]

/-- **Completeness**: the honest cells of a state satisfy D8t's rows' constraints, outputs `keccakF1600`. -/
theorem d8_complete (s : KeccakState) :
    ∃ (A : ℕ → ℕ → ℕ → K) (T X S : ℕ → ℕ → ℕ → ℕ → K), D8Rel 5 A T X S ∧
      (∀ l < 25, ∀ z < 64, A 0 l z = wordsOf s l z) ∧
      (∀ l < 25, ∀ z < 64, A 24 l z = wordsOf (keccakF1600 s) l z) := by
  refine ⟨_, _, _, _, round_toD8 (roundRel_honest s), fun _ _ _ _ ↦ rfl, fun l _ z _ ↦ ?_⟩
  rw [keccakF1600_eq]

/-- **D8t's Keccak-f, exactly**: for a state `s` of lanes, outputs `o` are those of a satisfying assignment iff
`o = keccakF1600 s`. -/
theorem d8t_correct (s o : KeccakState) :
    (∃ (A : ℕ → ℕ → ℕ → K) (T X S : ℕ → ℕ → ℕ → ℕ → K), D8Rel 5 A T X S ∧
      (∀ l < 25, ∀ z < 64, A 0 l z = wordsOf s l z) ∧ (∀ l < 25, ∀ z < 64, A 24 l z = wordsOf o l z)) ↔
    o = keccakF1600 s := by
  constructor
  · rintro ⟨A, T, X, S, h, h0, h24⟩
    apply Vector.ext
    intro l hl
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    have h1 := d8_keccakF h s h0 l hl (by omega) z hz
    rw [h24 l hl z hz] at h1
    have := ofBool_injective h1
    rwa [sbit_lane _ _ hz, sbit_lane _ _ hz, lane_eq _ hl, lane_eq _ hl] at this
  · rintro rfl
    exact d8_complete s

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.d8_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.d8_keccakF

/-- info: 'Pi2.Circuit.d8t_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.d8t_correct
