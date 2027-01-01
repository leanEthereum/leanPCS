module

public import Pi1.Proof.Rmfe
public import Base.Keccak.Bits
import Mathlib.Algebra.CharP.Two

/-!
# The packed equations are sixteen Keccak-f[1600]

By induction on the rounds (`B_eq`), every `B_j` word, whatever `K` word it was, is the embedding of the sixteen
instances' bits after `ρπθ` of the state after `j` rounds (`Base.Keccak.stAfter`). θ on words is θ on the embedded
bits (`thetaWord_embed`, `embed` additive), the transition is read at the bijection `(l, z) ↦ (π(l), z + ρ(l))`,
and χι on words is χι on the bits (`chiWord_embed`, by the packed AND identity). The output equation and the
embedding's injectivity give the output lanes (**`packedSound`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Base.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- **The packed equations of one pack**, where `B j l z` is round `j`'s word after `ρπθ`, any `K` word.
`B_0 = ρπθ(I)`, `B_(j+1) = ρπθ(χι(B_j))`, `O = χι(B_23)`, each `ρπ` read at `(π(l), z + ρ(l))`. -/
def PackedHolds (inputs outputs : ℕ → KeccakState) (B : ℕ → ℕ → ℕ → K) : Prop :=
  (∀ l < 25, ∀ z < 64, B 0 (keccakPi l) ((z + keccakRho.getD l 0) % 64) = thetaWord (laneWord inputs) l z) ∧
  (∀ j < 23, ∀ l < 25, ∀ z < 64, B (j + 1) (keccakPi l) ((z + keccakRho.getD l 0) % 64) =
    thetaWord (chiWord (B j) (keccakRC.getD j 0)) l z) ∧
  (∀ l < 25, ∀ z < 64, laneWord outputs l z = chiWord (B 23) (keccakRC.getD 23 0) l z)

/-- The word of sixteen bit states at lane `l`, bit `z`. -/
def wordOf (s : ℕ → Bits) (l z : ℕ) : K := embed fun i ↦ s i l z

theorem embed_false : embed (fun _ ↦ false) = 0 := by
  rw [embed_eq_sum]; simp

theorem columnWord_eq (a : ℕ → ℕ → K) (x z : ℕ) :
    columnWord a x z = a x z + a (x + 5) z + a (x + 10) z + a (x + 15) z + a (x + 20) z := by
  show 0 + a (x + 5 * 0) z + a (x + 5 * 1) z + a (x + 5 * 2) z + a (x + 5 * 3) z + a (x + 5 * 4) z = _
  simp only [zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]

theorem thetaWord_embed (s : ℕ → Bits) (l z : ℕ) :
    thetaWord (wordOf s) l z = wordOf (fun i ↦ KeccakBits.theta (s i)) l z := by
  simp only [thetaWord, columnWord_eq, wordOf, KeccakBits.theta, KeccakBits.thetaD, thetaC_eq, embed_xor]
  rw [add_assoc]

theorem thetaWord_congr {a a' : ℕ → ℕ → K} (h : ∀ l < 25, ∀ z < 64, a l z = a' l z) {l z : ℕ} (hl : l < 25)
    (hz : z < 64) : thetaWord a l z = thetaWord a' l z := by
  have hc : ∀ x < 5, ∀ z < 64, columnWord a x z = columnWord a' x z := by
    intro x hx z hz
    rw [columnWord_eq, columnWord_eq, h x (by omega) z hz, h (x + 5) (by omega) z hz, h (x + 10) (by omega) z hz,
      h (x + 15) (by omega) z hz, h (x + 20) (by omega) z hz]
  rw [thetaWord, thetaWord, h l hl z hz, hc _ (by omega) z hz, hc _ (by omega) _ (by omega)]

theorem chiWord_congr {b b' : ℕ → ℕ → K} (h : ∀ l < 25, ∀ z < 64, b l z = b' l z) (rc : UInt64) {l z : ℕ}
    (hl : l < 25) (hz : z < 64) : chiWord b rc l z = chiWord b' rc l z := by
  have h1 : along l 1 < 25 := by simp only [along]; omega
  have h2 : along l 2 < 25 := by simp only [along]; omega
  rw [chiWord, chiWord, h l hl z hz, h _ h1 z hz, h _ h2 z hz]

private theorem chi_bit (b0 b1 b2 : Bool) : (b0 ^^ (!b1 && b2)) = (b0 ^^ b2 ^^ (b1 && b2)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

theorem chiWord_embed (b : ℕ → Bits) (rc : UInt64) (l z : ℕ) :
    chiWord (wordOf b) rc l z = wordOf (fun i ↦ KeccakBits.iota rc (KeccakBits.chi (b i))) l z := by
  have hi : (if l = 0 ∧ rc.toNat.testBit z then embed (fun _ ↦ true) else 0) =
      embed fun _ ↦ decide (l = 0) && rc.toBitVec.getLsbD z := by
    rw [testBit_toNat64]
    by_cases hl : l = 0 <;> cases rc.toBitVec.getLsbD z <;> simp [hl, embed_false]
  rw [chiWord, wordOf, wordOf, wordOf, decode_embed_mul, hi, ← embed_xor, ← embed_xor, ← embed_xor, wordOf]
  congr 1; funext i
  simp only [KeccakBits.iota, KeccakBits.chi, along, chi_bit]

/-- `(l, z) ↦ (π(l), z + ρ(l))` reaches every bit `(l', z')` from its inverse image. -/
private theorem rhoPi_onto {l' z' : ℕ} (hl : l' < 25) (hz : z' < 64) :
    keccakPi (piInv l') = l' ∧ ((z' + 64 - rho (piInv l')) % 64 + keccakRho.getD (piInv l') 0) % 64 = z' ∧
      piInv l' < 25 ∧ (z' + 64 - rho (piInv l')) % 64 < 64 := by
  have hp := piInv_lt l' hl
  have hr : rho (piInv l') < 64 := by
    have : ∀ j < 25, rho j < 64 := by decide
    exact this _ hp
  refine ⟨keccakPi_piInv l' hl, ?_, hp, Nat.mod_lt _ (by omega)⟩
  rw [rho_eq _ hp]
  omega

/-- A transition read at `(π(l), z + ρ(l))` for every `(l, z)` fixes the word at every bit. -/
private theorem transition_word {w : ℕ → ℕ → K} {s : ℕ → Bits}
    (h : ∀ l < 25, ∀ z < 64, w (keccakPi l) ((z + keccakRho.getD l 0) % 64) = wordOf s l z) :
    ∀ l < 25, ∀ z < 64, w l z = wordOf (fun i ↦ KeccakBits.rhoPi (s i)) l z := by
  intro l hl z hz
  obtain ⟨h1, h2, h3, h4⟩ := rhoPi_onto hl hz
  have := h _ h3 _ h4
  rw [h1, h2] at this
  rw [this]
  rfl

/-- The bit states of the sixteen inputs. -/
def inputBits (inputs : ℕ → KeccakState) (i : ℕ) : Bits := laneBits (inputs i)

theorem laneWord_eq (states : ℕ → KeccakState) : laneWord states = wordOf fun i ↦ laneBits (states i) := by
  funext l z
  simp only [laneWord, wordOf, laneBits, testBit_toNat64]

/-- χι of the `B_j` words is the state after `j + 1` rounds. -/
theorem chiWord_after {B : ℕ → ℕ → K} {s : ℕ → Bits} {j : ℕ} (hj : j < 24)
    (hB : ∀ l < 25, ∀ z < 64, B l z = wordOf (fun i ↦ KeccakBits.rhoPi (KeccakBits.theta (stAfter (s i) j))) l z)
    {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    chiWord B (keccakRC.getD j 0) l z = wordOf (fun i ↦ stAfter (s i) (j + 1)) l z := by
  rw [chiWord_congr hB _ hl hz, chiWord_embed]
  simp only [wordOf, stAfter_succ _ j hj, KeccakBits.round]

/-- **The induction.** `B_j` is the embedding of `ρπθ` of the state after `j` rounds. -/
theorem B_eq {inputs outputs : ℕ → KeccakState} {B : ℕ → ℕ → ℕ → K} (h : PackedHolds inputs outputs B) :
    ∀ j < 24, ∀ l < 25, ∀ z < 64,
      B j l z = wordOf (fun i ↦ KeccakBits.rhoPi (KeccakBits.theta (stAfter (inputBits inputs i) j))) l z := by
  intro j
  induction j with
  | zero =>
    intro _
    refine transition_word fun l hl z hz ↦ ?_
    rw [h.1 l hl z hz, laneWord_eq, thetaWord_embed]
    rfl
  | succ j ih =>
    intro hj
    refine transition_word fun l hl z hz ↦ ?_
    rw [h.2.1 j (by omega) l hl z hz,
      thetaWord_congr (fun l hl z hz ↦ chiWord_after (by omega) (ih (by omega)) hl hz) hl hz, thetaWord_embed]

/-- **The packed equations are sixteen Keccak-f[1600]**, whatever the `B` words. -/
theorem packedSound (inputs outputs : ℕ → KeccakState) (B : ℕ → ℕ → ℕ → K) (h : PackedHolds inputs outputs B) :
    ∀ i < 16, outputs i = keccakF1600 (inputs i) := by
  intro i hi
  have hout : ∀ l < 25, ∀ z < 64, laneBits (outputs i) l z = laneBits (keccakF1600 (inputs i)) l z := by
    intro l hl z hz
    have hw := (h.2.2 l hl z hz).trans (chiWord_after (by omega) (B_eq h 23 (by omega)) hl hz)
    rw [laneWord_eq, wordOf, wordOf] at hw
    rw [embed_inj hw i hi, stAfter_24]
    exact (keccakF_bits (inputs i) l hl z hz).symm
  apply Vector.ext
  intro l hl
  have hlane : LeanVM.Semantics.Keccak.lane (outputs i) l = LeanVM.Semantics.Keccak.lane (keccakF1600 (inputs i)) l :=
      by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    exact hout l hl z hz
  simpa [LeanVM.Semantics.Keccak.lane, Array.getD, hl] using hlane

private theorem eq_of_add_eq_zero {a b : K} (h : a + b = 0) : a = b := by
  rwa [← CharTwo.sub_eq_add, sub_eq_zero] at h

/-- **The packed equations are sixteen Keccak-f[1600]** if every residual is zero, whatever the words `B`. -/
theorem packedSound_of_residual (inputs outputs : ℕ → KeccakState) (B : ℕ → ℕ → ℕ → K)
    (h : ∀ j < 25, ∀ l < 25, ∀ z < 64, residual inputs outputs B j l z = 0) :
    ∀ i < 16, outputs i = keccakF1600 (inputs i) := by
  refine packedSound inputs outputs B ⟨fun l hl z hz ↦ ?_, fun j hj l hl z hz ↦ ?_, fun l hl z hz ↦ ?_⟩
  · have := h 0 (by omega) l hl z hz
    simp only [residual, ↓reduceIte] at this
    exact eq_of_add_eq_zero this
  · have := h (j + 1) (by omega) l hl z hz
    simp only [residual, Nat.add_one_ne_zero, ↓reduceIte, show j + 1 < 24 by omega, Nat.add_sub_cancel] at this
    exact eq_of_add_eq_zero this
  · have := h 24 (by omega) l hl z hz
    simp only [residual, show (24 : ℕ) ≠ 0 by omega, ↓reduceIte, lt_irrefl] at this
    exact eq_of_add_eq_zero this

end Pi1.Proof

end
