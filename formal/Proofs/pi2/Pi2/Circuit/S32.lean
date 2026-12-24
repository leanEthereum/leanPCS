module

public import Pi2.Circuit.Rounds
public import Pi2.Circuit.Poly
public import Spec.Pi2.Compile.Keccak

/-!
# S32's Keccak-f[1600]: slice rows of 32, χ fused with the next θ

S32 (`crates/leanvm/rec/src/circuit/keccak32.rs`, `Spec.Pi2.Compile.permute32`): a row is one slice `z` of the state,
table cell `x + 5y` its lane `(x, y)`. Cells and roles are numbered here in the table's order; the row holds table cell
`i` at `at32 i` (`Spec.Pi2.Compile.at32`, the block fold's layout), which `Pi2.Circuit.S32Check` reads through.

* The **θ row** of slice `z` (`keccak32/theta`, round 0) holds the input's lanes at `z` and pushes, at role `x + 5y`,
  θ's output `a[x, y] + C[x − 1, z] + C[x + 1, z − 1]`: the column sum `C[x − 1, z]` from its own cells, `C[x + 1, z − 1]`
  from cell `25 + (x + 1)`, which holds the previous slice's push at role `25 + x` (`Σ_y a[x, y]`).
* A **slice row** (`keccak32/slice`, rounds `1 .. 23`) holds round `j − 1`'s χ inputs `b` (ρπ of the θ pushes) and
  computes the state `a = χ(b) + ι` in its formulas (ι from cell 30: a one where `RC_(j−1)[z]` is set, else its own
  spare push, 0); it pushes round `j`'s θ of that state, and its column sums, as the θ row does.
* The **χ rows** (`keccak32/chi`, round 23's χ) hold five (plane, slice) rows of `b` each, `k = (64y + z) mod 5`, and
  push `χ` at `5k + x`, plus cell `25 + k` at `x = 0` (ι, or the spare's 0).

`s32_toRound`: a satisfied instance satisfies the round relations (`RoundRel`), the state of round `j ∈ 1 .. 23` being
the slice rows' `χ + ι`, never a push; so `s32_keccakF`: on the bits of a state, the outputs are `keccakF1600` of it.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile

/-! ## The formulas of S32's rows -/

/-- `χ[x, y]` on a slice row's cells, ι from cell 30 at `(0, 0)` (`chi32`). -/
def chi32v (c : ℕ → K) (x y : ℕ) : K :=
  c (x % 5 + 5 * y) + c ((x + 2) % 5 + 5 * y) + c ((x + 1) % 5 + 5 * y) * c ((x + 2) % 5 + 5 * y) +
    (if x % 5 = 0 ∧ y = 0 then c 30 else 0)

/-- The state a row of round `j` computes at `(x, y)`: the θ row's cell (`j = 0`), a slice row's `χ + ι`. -/
def stateOf (j : ℕ) (c : ℕ → K) (x y : ℕ) : K := if j = 0 then c (x % 5 + 5 * y) else chi32v c x y

/-- Its column sum `Σ_y a[x, y]` (`column32`). -/
def colOf (j : ℕ) (c : ℕ → K) (x : ℕ) : K :=
  stateOf j c x 0 + stateOf j c x 1 + stateOf j c x 2 + stateOf j c x 3 + stateOf j c x 4

/-- The push at lane `l = x + 5y` of a row of round `j`: θ's output, `C[x + 1, z − 1]` from cell `25 + (x + 1)`. -/
def thetaPush (j : ℕ) (c : ℕ → K) (l : ℕ) : K :=
  stateOf j c (l % 5) (l / 5) + colOf j c (l % 5 + 4) + c (25 + (l % 5 + 1) % 5)

/-- A χ row's push at `5k + x` (`chiRows32`): χ of plane-row `k`, plus cell `25 + k` at `x = 0`. -/
def chiQ (c : ℕ → K) (k x : ℕ) : K :=
  c (5 * k + x) + c (5 * k + (x + 2) % 5) + c (5 * k + (x + 1) % 5) * c (5 * k + (x + 2) % 5) +
    (if x = 0 then c (25 + k) else 0)

/-- θ's output at lane `l`, slice `z`: `A l z + D (l mod 5) z`; `chiIn` reads it at the lane ρπ brings. -/
def thetaOut (A D : ℕ → ℕ → K) (l z : ℕ) : K := A l z + D (l % 5) z

theorem chiIn_eq (A D : ℕ → ℕ → K) (x y z : ℕ) :
    chiIn A D x y z = thetaOut A D (piInv (x + 5 * y)) ((z + 64 - rho (piInv (x + 5 * y))) % 64) := rfl

/-- Where the last round puts the (plane `y`, slice `z`) row: a χ row and its `k` (`planeRow`). -/
def planeRow (y z : ℕ) : ℕ × ℕ := ((64 * y + z) / 5, (64 * y + z) % 5)

/-! ## The constraints of S32's Keccak-f on rows -/

/-- **The constraints of S32's Keccak-f on rows.** `A0 l z`, `A24 l z`: the input and the output (on the planes made);
`R j z r`: cell `r` of round `j`'s row of slice `z` (the θ row for `j = 0`, the slice row after); `Q n r`: cell `r` of
χ row `n`. -/
structure S32Rel (L : ℕ) (A0 A24 : ℕ → ℕ → K) (R : ℕ → ℕ → ℕ → K) (Q : ℕ → ℕ → K) : Prop where
  /-- The θ row holds the input. -/
  input : ∀ l < 25, ∀ z < 64, R 0 z l = A0 l z
  /-- Cell `25 + x` holds the previous slice's column sum (its push at role `25 + x`). -/
  sums : ∀ j < 24, ∀ z < 64, ∀ x < 5, R j z (25 + x) = colOf j (R j ((z + 63) % 64)) x
  /-- ι: cell 30 of round `j ≥ 1`'s row holds a one where `RC_(j−1)[z]` is set, else `0`. -/
  iota : ∀ j, 1 ≤ j → j < 24 → ∀ z < 64, R j z 30 = rcBit (j - 1) z
  /-- Round `j + 1`'s row holds round `j`'s pushes at the lanes ρπ sends there. -/
  bIn : ∀ j < 23, ∀ y' < 5, ∀ x' < 5, ∀ z' < 64,
    R (j + 1) z' (x' + 5 * y') =
      thetaPush j (R j ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64)) (piInv (x' + 5 * y'))
  /-- The χ rows hold round 23's pushes at the lanes ρπ sends there. -/
  bLast : ∀ y' < 5, y' < L → ∀ x' < 5, ∀ z' < 64,
    Q (planeRow y' z').1 (5 * (planeRow y' z').2 + x') =
      thetaPush 23 (R 23 ((z' + 64 - rho (piInv (x' + 5 * y'))) % 64)) (piInv (x' + 5 * y'))
  /-- ι of the last round: cell `25 + k` holds a one at plane 0 where `RC_23[z]` is set, else `0`. -/
  iotaLast : ∀ y < 5, y < L → ∀ z < 64, Q (planeRow y z).1 (25 + (planeRow y z).2) = if y = 0 then rcBit 23 z else 0
  /-- The outputs: the χ rows' pushes. -/
  out : ∀ y < 5, y < L → ∀ x < 5, ∀ z < 64, A24 (x + 5 * y) z = chiQ (Q (planeRow y z).1) (planeRow y z).2 x

/-- The state before round `j` of an S32 instance: the input, the slice rows' `χ + ι`, the output. -/
def s32State (A0 A24 : ℕ → ℕ → K) (R : ℕ → ℕ → ℕ → K) (j l z : ℕ) : K :=
  if j = 0 then A0 l z else if j = 24 then A24 l z else stateOf j (R j z) (l % 5) (l / 5)

/-- θ's `D` of the state before round `j`. -/
def s32D (A0 A24 : ℕ → ℕ → K) (R : ℕ → ℕ → ℕ → K) (j x z : ℕ) : K :=
  colSum (s32State A0 A24 R j) ((x + 4) % 5) z + colSum (s32State A0 A24 R j) ((x + 1) % 5) ((z + 63) % 64)

section
variable {L : ℕ} {A0 A24 : ℕ → ℕ → K} {R : ℕ → ℕ → ℕ → K} {Q : ℕ → ℕ → K}

theorem s32_state (h : S32Rel L A0 A24 R Q) {j : ℕ} (hj : j < 24) {x y z : ℕ} (hx : x < 5) (hy : y < 5)
    (hz : z < 64) : stateOf j (R j z) x y = s32State A0 A24 R j (x + 5 * y) z := by
  unfold s32State stateOf
  have e1 : (x + 5 * y) % 5 = x := by omega
  have e2 : (x + 5 * y) / 5 = y := by omega
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.mod_eq_of_lt hx, h.input _ (by omega) z hz]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h0, e1, e2]

theorem s32_col (h : S32Rel L A0 A24 R Q) {j : ℕ} (hj : j < 24) {x z : ℕ} (hz : z < 64) :
    colOf j (R j z) x = colSum (s32State A0 A24 R j) (x % 5) z := by
  have hx : x % 5 < 5 := Nat.mod_lt _ (by decide)
  have hs : ∀ y < 5, stateOf j (R j z) x y = s32State A0 A24 R j (x % 5 + 5 * y) z := by
    intro y hy
    rw [← s32_state h hj hx hy hz]
    unfold stateOf chi32v
    simp only [Nat.mod_mod, Nat.mod_add_mod]
  unfold colOf colSum
  rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide)]
  rfl

/-- **A row's θ push is θ's output** of the state before its round. -/
theorem s32_thetaPush (h : S32Rel L A0 A24 R Q) {j : ℕ} (hj : j < 24) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    thetaPush j (R j z) l = thetaOut (s32State A0 A24 R j) (s32D A0 A24 R j) l z := by
  unfold thetaPush thetaOut s32D
  rw [s32_state h hj (Nat.mod_lt _ (by decide)) (by omega) hz, Nat.mod_add_div, s32_col h hj hz,
    h.sums j hj z hz _ (Nat.mod_lt _ (by decide)), s32_col h hj (Nat.mod_lt _ (by decide)), Nat.mod_mod, add_assoc]

/-- **A satisfied S32 instance satisfies the round relations**: the state of round `j` the input, the slice rows'
`χ + ι`, the output; `C` its column sums, `D` θ's. -/
theorem s32_toRound (h : S32Rel L A0 A24 R Q) :
    RoundRel L (s32State A0 A24 R) (fun j x z ↦ colSum (s32State A0 A24 R j) x z) (s32D A0 A24 R) where
  col _ _ _ _ _ _ := rfl
  d _ _ _ _ _ _ := rfl
  chi := by
    intro j hj x hx y hy hL z hz
    -- The χ inputs: round `j`'s θ pushes at the lanes ρπ brings.
    have hb : ∀ x' < 5, ∀ y' < 5, (j < 23 ∨ y' < L) →
        thetaPush j (R j ((z + 64 - rho (piInv (x' + 5 * y'))) % 64)) (piInv (x' + 5 * y')) =
          chiIn (s32State A0 A24 R j) (s32D A0 A24 R j) x' y' z := by
      intro x' _ y' _ _
      rw [chiIn_eq, s32_thetaPush h hj piInv_lt (Nat.mod_lt _ (by decide))]
    have m1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
    have m2 : (x + 2) % 5 < 5 := Nat.mod_lt _ (by decide)
    by_cases hj23 : j < 23
    · -- A slice row: its `χ + ι`.
      have e : s32State A0 A24 R (j + 1) (x + 5 * y) z = stateOf (j + 1) (R (j + 1) z) x y :=
        (s32_state h (by omega) hx hy hz).symm
      rw [e]
      unfold stateOf chiOut
      rw [ite_eq_right (by omega)]
      unfold chi32v
      rw [Nat.mod_eq_of_lt hx, h.bIn j hj23 y hy x hx z hz, h.bIn j hj23 y hy _ m1 z hz, h.bIn j hj23 y hy _ m2 z hz,
        hb x hx y hy (Or.inl hj23), hb _ m1 y hy (Or.inl hj23), hb _ m2 y hy (Or.inl hj23)]
      congr 1
      by_cases hxy : x = 0 ∧ y = 0
      · rw [ite_eq_left hxy, ite_eq_left hxy, h.iota (j + 1) (by omega) (by omega) z hz, Nat.add_sub_cancel]
      · rw [ite_eq_right hxy, ite_eq_right hxy]
    · -- The last round: the χ rows.
      have hj' : j = 23 := by omega
      subst hj'
      have hyL : y < L := by omega
      have e : s32State A0 A24 R (23 + 1) (x + 5 * y) z = A24 (x + 5 * y) z := by
        unfold s32State; rw [ite_eq_right (by omega), ite_eq_left rfl]
      rw [e, h.out y hy hyL x hx z hz]
      unfold chiQ chiOut
      rw [h.bLast y hy hyL x hx z hz, h.bLast y hy hyL _ m1 z hz, h.bLast y hy hyL _ m2 z hz,
        hb x hx y hy (Or.inr hyL), hb _ m1 y hy (Or.inr hyL), hb _ m2 y hy (Or.inr hyL)]
      congr 1
      by_cases h0 : x = 0
      · rw [ite_eq_left h0, h.iotaLast y hy hyL z hz]
        by_cases h1 : y = 0
        · rw [ite_eq_left h1, ite_eq_left ⟨h0, h1⟩]
        · rw [ite_eq_right h1, ite_eq_right (fun hh ↦ h1 hh.2)]
      · rw [ite_eq_right h0, ite_eq_right (fun hh ↦ h0 hh.1)]

/-- **S32's Keccak-f is Keccak-f[1600]** (soundness): on the bits of a state of lanes, a satisfied instance's outputs
are `keccakF1600` of it, on the lanes of the last round's planes made (every lane for `L = 5`). -/
theorem s32_keccakF (h : S32Rel L A0 A24 R Q) (s : KeccakState) (hs : ∀ l < 25, ∀ z < 64, A0 l z = wordsOf s l z) :
    ∀ l < 25, l / 5 < L → ∀ z < 64, A24 l z = wordsOf (keccakF1600 s) l z := by
  intro l hl hL z hz
  have := roundRel_keccakF (s32_toRound h) s (fun l hl z hz ↦ by unfold s32State; rw [ite_eq_left rfl]; exact hs l hl z hz)
    l hl hL z hz
  unfold s32State at this
  rwa [ite_eq_right (by omega), ite_eq_left rfl] at this

end

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.s32_toRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.s32_toRound

/-- info: 'Pi2.Circuit.s32_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.s32_keccakF
