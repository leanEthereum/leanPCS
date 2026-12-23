module

public import Pi2.Circuit.Bits
public import LeanVM.Protocol.Keccak.Bits

/-!
# Keccak-f[1600] as words of `K`, round by round

The value-level relations both of π2's Keccak-f gadgets give (D8t's rows of 8, `keccak8.rs`; S32's rows of 32,
`keccak32.rs`): words of `K` that the rows' expression slots push, read through the copy argument. `RoundRel L A C D`:

* `C j` is the column parity of the state `A j` (θ's `C`);
* `D j x z = C j (x − 1) z + C j (x + 1) (z − 1)` (θ's `D`);
* `A (j + 1)` is round `j`'s χ and ι of the inputs ρ and π bring to the row: `b_x` of lane `x + 5y` at slice `z` is
  `A j l z₀ + D j (l mod 5) z₀` for `l = π⁻¹(x + 5y)`, `z₀ = z − ρ_l` (`chiIn`); the last round's planes `y < L`
  alone (a permutation whose caller reads lanes `0 .. lanes` makes round 23's planes `0 .. ⌈lanes/5⌉`).

`roundRel_keccakF`: on bits, `A 24` is `keccakF1600` of `A 0` (Spec's `LeanVM.Semantics.keccakF1600`, read bit by bit
through leanVM's `KeccakGkr.sbit_round`), on the lanes of the last round's planes made. `roundRel_honest`: the bits of
the rounds of Keccak-f satisfy the relations.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Verifier

/-- `ρ_l`. -/
def rho (l : ℕ) : ℕ := keccakRho.getD l 0

/-- Bit `z` of round `j`'s constant, as a word. -/
def rcBit (j z : ℕ) : K := ofBool ((keccakRC.getD j 0).toBitVec.getLsbD z)

/-- θ's column parity of a state of words (`A l z`: lane `l`, slice `z`). -/
def colSum (A : ℕ → ℕ → K) (x z : ℕ) : K := A x z + A (x + 5) z + A (x + 10) z + A (x + 15) z + A (x + 20) z

/-- The χ input `b_x` of lane `x + 5y` at slice `z`: θ's output at the lane ρ and π bring there. -/
def chiIn (A D : ℕ → ℕ → K) (x y z : ℕ) : K :=
  A (piInv (x + 5 * y)) ((z + 64 - rho (piInv (x + 5 * y))) % 64)
    + D (piInv (x + 5 * y) % 5) ((z + 64 - rho (piInv (x + 5 * y))) % 64)

/-- χ's output at `x` on a row of inputs `b`: `b_x + b_(x+2) + b_(x+1)·b_(x+2)`. -/
def chiOut (b : ℕ → K) (x : ℕ) : K := b x + b ((x + 2) % 5) + b ((x + 1) % 5) * b ((x + 2) % 5)

/-- **The relations of a Keccak-f instance on words**, round `j < 24` taking `A j` to `A (j + 1)`, the last round's
planes `y < L` only. -/
structure RoundRel (L : ℕ) (A C D : ℕ → ℕ → ℕ → K) : Prop where
  col : ∀ j < 24, ∀ x < 5, ∀ z < 64, C j x z = colSum (A j) x z
  d : ∀ j < 24, ∀ x < 5, ∀ z < 64, D j x z = C j ((x + 4) % 5) z + C j ((x + 1) % 5) ((z + 63) % 64)
  chi : ∀ j < 24, ∀ x < 5, ∀ y < 5, (j < 23 ∨ y < L) → ∀ z < 64,
    A (j + 1) (x + 5 * y) z = chiOut (fun x' ↦ chiIn (A j) (D j) x' y z) x + (if x = 0 ∧ y = 0 then rcBit j z else 0)

/-- The state of words of a state of lanes: lane `l`'s bit `z`. -/
def wordsOf (s : KeccakState) (l z : ℕ) : K := ofBool (sbit s (64 * l + z))

theorem keccakRC_length : keccakRC.length = 24 := rfl

/-- `keccakF1600` is its 24 rounds. -/
theorem keccakF1600_eq (s : KeccakState) : keccakF1600 s = roundsFrom 0 24 s := by
  unfold keccakF1600 roundsFrom
  rw [List.drop_zero, List.take_of_length_le (by rw [keccakRC_length])]

theorem colSum_words (s : KeccakState) (x z : ℕ) :
    colSum (wordsOf s) x z = ofBool (colB (sbit s) x z) := by
  simp only [colSum, wordsOf, colB, ofBool_xor]

/-- **One round on words**: bit `p = 64(x + 5y) + z` of a round, as the relations write it. -/
theorem round_words (a : KeccakState) (rc : UInt64) {x y z : ℕ} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    wordsOf (Keccak.round a rc) (x + 5 * y) z =
      chiOut (fun x' ↦ chiIn (wordsOf a)
        (fun x z ↦ colSum (wordsOf a) ((x + 4) % 5) z + colSum (wordsOf a) ((x + 1) % 5) ((z + 63) % 64)) x' y z) x
        + (if x = 0 ∧ y = 0 then ofBool (rc.toBitVec.getLsbD z) else 0) := by
  unfold wordsOf
  rw [sbit_round a rc (by omega)]
  unfold roundB chiB iotaB
  -- The three χ inputs: `Lb` at lane `x' + 5y`.
  have hL : ∀ x' < 5, ofBool (Lb (sbit a) (64 * (x' + 5 * y) + z)) =
      chiIn (fun l z ↦ ofBool (sbit a (64 * l + z)))
        (fun x z ↦ colSum (fun l z ↦ ofBool (sbit a (64 * l + z))) ((x + 4) % 5) z +
          colSum (fun l z ↦ ofBool (sbit a (64 * l + z))) ((x + 1) % 5) ((z + 63) % 64)) x' y z := by
    intro x' hx'
    have hl : x' + 5 * y < 25 := by omega
    have hp := @piInv_lt (x' + 5 * y)
    have hr := keccakRho_lt (piInv (x' + 5 * y))
    unfold Lb thetaB chiIn rho
    have e1 : rhoPiSrc (64 * (x' + 5 * y) + z) =
        64 * piInv (x' + 5 * y) + (z + 64 - keccakRho.getD (piInv (x' + 5 * y)) 0) % 64 := by
      unfold rhoPiSrc
      have : (64 * (x' + 5 * y) + z) / 64 = x' + 5 * y := by omega
      have h2 : (64 * (x' + 5 * y) + z) % 64 = z := by omega
      rw [this, h2]
    rw [e1]
    have e2 : (64 * piInv (x' + 5 * y) + (z + 64 - keccakRho.getD (piInv (x' + 5 * y)) 0) % 64) / 64 =
        piInv (x' + 5 * y) := by omega
    have e3 : (64 * piInv (x' + 5 * y) + (z + 64 - keccakRho.getD (piInv (x' + 5 * y)) 0) % 64) % 64 =
        (z + 64 - keccakRho.getD (piInv (x' + 5 * y)) 0) % 64 := by omega
    rw [e2, e3, ofBool_xor, ofBool_xor, ← colSum_words, ← colSum_words, add_assoc]
    rfl
  have a1 : keccakAlong (64 * (x + 5 * y) + z) 1 = 64 * ((x + 1) % 5 + 5 * y) + z := by
    rw [keccakAlong_def]; omega
  have a2 : keccakAlong (64 * (x + 5 * y) + z) 2 = 64 * ((x + 2) % 5 + 5 * y) + z := by
    rw [keccakAlong_def]; omega
  rw [a1, a2, ofBool_xor, ofBool_chi, hL x hx, hL ((x + 2) % 5) (Nat.mod_lt _ (by decide)),
    hL ((x + 1) % 5) (Nat.mod_lt _ (by decide))]
  unfold chiOut
  congr 1
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have : 64 * (0 + 5 * 0) + z = z := by omega
    rw [this, ite_eq_left ⟨rfl, rfl⟩, decide_eq_true hz, Bool.true_and]
  · have : ¬ 64 * (x + 5 * y) + z < 64 := by omega
    rw [ite_eq_right hxy, decide_eq_false this, Bool.false_and, ofBool_false]

/-- **The relations compute the rounds**: `A j` is the state after `j` rounds (after the last, on the planes made). -/
theorem roundRel_state {L : ℕ} {A C D : ℕ → ℕ → ℕ → K} (h : RoundRel L A C D) (s : KeccakState)
    (hs : ∀ l < 25, ∀ z < 64, A 0 l z = wordsOf s l z) :
    ∀ j ≤ 24, ∀ l < 25, (j < 24 ∨ l / 5 < L) → ∀ z < 64, A j l z = wordsOf (roundsFrom 0 j s) l z := by
  intro j
  induction j with
  | zero => intro _ l hl _ z hz; exact hs l hl z hz
  | succ j ih =>
    intro hj l hl hL z hz
    have hA : ∀ l < 25, ∀ z < 64, A j l z = wordsOf (roundsFrom 0 j s) l z :=
      fun l hl z hz ↦ ih (by omega) l hl (Or.inl (by omega)) z hz
    set a := roundsFrom 0 j s
    have hC : ∀ x < 5, ∀ z < 64, C j x z = colSum (wordsOf a) x z := by
      intro x hx z hz
      rw [h.col j (by omega) x hx z hz, colSum, colSum, hA x (by omega) z hz, hA (x + 5) (by omega) z hz,
        hA (x + 10) (by omega) z hz, hA (x + 15) (by omega) z hz, hA (x + 20) (by omega) z hz]
    have hD : ∀ x < 5, ∀ z < 64, D j x z =
        colSum (wordsOf a) ((x + 4) % 5) z + colSum (wordsOf a) ((x + 1) % 5) ((z + 63) % 64) := by
      intro x hx z hz
      rw [h.d j (by omega) x hx z hz, hC _ (Nat.mod_lt _ (by decide)) z hz,
        hC _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
    have hT : ∀ x < 5, ∀ y < 5, chiIn (A j) (D j) x y z = chiIn (wordsOf a)
        (fun x z ↦ colSum (wordsOf a) ((x + 4) % 5) z + colSum (wordsOf a) ((x + 1) % 5) ((z + 63) % 64)) x y z := by
      intro x hx y hy
      unfold chiIn
      rw [hA _ piInv_lt _ (Nat.mod_lt _ (by decide)), hD _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
    obtain ⟨x, y, hx, hy, rfl⟩ : ∃ x y, x < 5 ∧ y < 5 ∧ l = x + 5 * y :=
      ⟨l % 5, l / 5, Nat.mod_lt _ (by decide), by omega, by omega⟩
    have hy' : j < 23 ∨ y < L := by
      rcases hL with hL | hL
      · left; omega
      · by_cases hj23 : j < 23
        · exact Or.inl hj23
        · right; have : (x + 5 * y) / 5 = y := by omega
          omega
    rw [h.chi j (by omega) x hx y hy hy' z hz, roundsFrom_succ (by omega), round_words _ _ hx hy hz]
    simp only [chiOut]
    rw [hT x hx y hy, hT ((x + 2) % 5) (Nat.mod_lt _ (by decide)) y hy, hT ((x + 1) % 5) (Nat.mod_lt _ (by decide)) y hy,
      Nat.zero_add]
    rfl

/-- **The relations compute Keccak-f[1600]**: on the bits of a state of lanes, `A 24` is `keccakF1600` of it, on the
lanes of the last round's planes made (every lane for `L = 5`). -/
theorem roundRel_keccakF {L : ℕ} {A C D : ℕ → ℕ → ℕ → K} (h : RoundRel L A C D) (s : KeccakState)
    (hs : ∀ l < 25, ∀ z < 64, A 0 l z = wordsOf s l z) :
    ∀ l < 25, l / 5 < L → ∀ z < 64, A 24 l z = wordsOf (keccakF1600 s) l z := by
  intro l hl hL z hz
  rw [keccakF1600_eq]
  exact roundRel_state h s hs 24 le_rfl l hl (Or.inr hL) z hz

/-- **The honest relations**: the rounds of Keccak-f on a state of lanes, their column sums and `D`s. -/
theorem roundRel_honest (s : KeccakState) :
    RoundRel 5 (fun j ↦ wordsOf (roundsFrom 0 j s)) (fun j ↦ colSum (wordsOf (roundsFrom 0 j s)))
      (fun j x z ↦ colSum (wordsOf (roundsFrom 0 j s)) ((x + 4) % 5) z +
        colSum (wordsOf (roundsFrom 0 j s)) ((x + 1) % 5) ((z + 63) % 64)) where
  col _ _ _ _ _ _ := rfl
  d _ _ _ _ _ _ := rfl
  chi j hj x hx y hy _ z hz := by
    rw [roundsFrom_succ (by omega), round_words _ _ hx hy hz, Nat.zero_add]
    rfl

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.roundRel_keccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.roundRel_keccakF

/-- info: 'Pi2.Circuit.roundRel_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.roundRel_honest
