module

public import Pi2.Circuit.Rounds
public import Pi2.Circuit.Poly
public import Spec.Pi2.Compile.Keccak

/-!
# D8t's Keccak-f[1600]: the rows' constraints give Keccak-f of the inputs

D8t (`crates/leanvm/rec/src/circuit/keccak8.rs`, `Spec.Pi2.Compile.permute8`): rows of 8 positions, two row arrays a
round. This file states the **formulas** (`Spec.Pi2.Compile.initD8`'s regions, evaluated: `theta_b_eval`, `theta_c_eval`,
`chi8_eval`, `dUnit_poly_eval`) and the **wiring** the copy argument gives (every cell holds the push its value's producer makes), and
proves `d8_keccakF`: any assignment of the cells satisfying them, on the bits of a state, has outputs `keccakF1600` of
it, on the lanes of the last round's planes made.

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

/-! ### What the formulas evaluate to -/

/-- Θ's `b` formula at lane `y` evaluates to `thB c y`. -/
theorem theta_b_eval (y : ℕ) (c : ℕ → K) :
    ((PolyBuilder.mk []).linear y 1 |>.linear 7 1).build.eval c = thB c y := by
  rw [build_eval, sem_linear, sem_linear, sem_empty, ofLane_one, thB]; ring

/-- Θ's column formula evaluates to the column sum `thC c`. -/
theorem theta_c_eval (c : ℕ → K) :
    ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])).build.eval c = thC c := by
  rw [build_eval]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    sem_linear, sem_empty, ofLane_one, thC]
  ring

/-- The χ formula with the `ι` cell evaluates to `chiRow c 0 + c 7`. -/
theorem chi_iota_eval (c : ℕ → K) :
    ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1).build.eval c =
      chiRow c 0 + c 7 := by
  rw [build_eval, sem_linear, sem_quadratic _ _ _ _ _ (by decide), sem_linear, sem_linear, sem_empty, ofLane_one,
    chiRow]
  ring

/-- `chi8 x` evaluates to `chiRow c x`. -/
theorem chi8_eval (x : ℕ) (c : ℕ → K) : (chi8 x).build.eval c = chiRow c x := by
  have h2 : max ((x + 1) % 5) ((x + 2) % 5) ≠ linearKey := by unfold linearKey; omega
  rw [build_eval, chi8, sem_quadratic _ _ _ _ _ h2, sem_linear, sem_linear, sem_empty, ofLane_one, chiRow]
  ring

/-- The D unit's formula evaluates to `c s + c (s + 1)`. -/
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

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.d8_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.d8_keccakF
