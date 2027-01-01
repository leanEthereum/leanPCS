-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Keccak
public import Fast.Keccak
public import Mathlib.Tactic.IntervalCases

/-!
# Keccak-f[1600] bit by bit

`KeccakBits.round` is a round of Keccak-f[1600] on a state of bits (`Bits`: bit `z` of lane `i`), as the membership
circuit and the Keccak VM's Keccak-f block compute it: θ's column parities as chains of four XORs, its mixes, ρ and π
by the inverse lane map (`piInv`, `rho`), χ, ι. `round_bits`: it is `Spec.Keccak`'s `Keccak.round`, bit `z` of lane
`i`; `keccakF_bits`: the `24` rounds are `keccakF1600`. `stAfter s j`: the state after the first `j` rounds
(`stAfter_succ`, `stAfter_24`); `round_apply`: a round at lane `x + 5y`, written out.
-/

@[expose] public section

namespace Base.Keccak

open LeanVM.Protocol.KeccakHash
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)

/-- The lane π sends to lane `j` (`PI` inverted: `PI[piInv j] = j`). -/
def piInv : Nat → Nat
  | 0 => 0 | 1 => 6 | 2 => 12 | 3 => 18 | 4 => 24
  | 5 => 3 | 6 => 9 | 7 => 10 | 8 => 16 | 9 => 22
  | 10 => 1 | 11 => 7 | 12 => 13 | 13 => 19 | 14 => 20
  | 15 => 4 | 16 => 5 | 17 => 11 | 18 => 17 | 19 => 23
  | 20 => 2 | 21 => 8 | 22 => 14 | 23 => 15 | 24 => 21
  | _ => 0

/-- `RHO`: the left rotation of lane `i` (`keccakRho`, `rho_eq`). -/
def rho : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 62 | 3 => 28 | 4 => 27
  | 5 => 36 | 6 => 44 | 7 => 6 | 8 => 55 | 9 => 20
  | 10 => 3 | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39
  | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21 | 19 => 8
  | 20 => 18 | 21 => 2 | 22 => 61 | 23 => 56 | 24 => 14
  | _ => 0

/-- A Keccak state of bits: bit `z` of lane `i`. -/
abbrev Bits := Nat → Nat → Bool

namespace KeccakBits

/-- θ's column parity: lane `x`, then XOR lanes `x + 5`, `x + 10`, `x + 15`, `x + 20`. -/
def thetaC (s : Bits) (x z : Nat) : Bool := [1, 2, 3, 4].foldl (fun acc y => acc ^^ s (x + 5 * y) z) (s x z)

/-- θ's mix of column `x`: the parity of column `x - 1` and that of column `x + 1` rotated by one. -/
def thetaD (s : Bits) (x z : Nat) : Bool := thetaC s ((x + 4) % 5) z ^^ thetaC s ((x + 1) % 5) ((z + 63) % 64)

/-- θ. -/
def theta (s : Bits) : Bits := fun i z => s i z ^^ thetaD s (i % 5) z

/-- ρ and π: lane `j` bit `z` is lane `piInv j` bit `z - rho (piInv j)`. -/
def rhoPi (s : Bits) : Bits := fun j z => s (piInv j) ((z + 64 - rho (piInv j)) % 64)

/-- χ: `a[x] ⊕ (¬a[x + 1] ∧ a[x + 2])` along each row. -/
def chi (s : Bits) : Bits := fun i z =>
  s i z ^^ (!s ((i % 5 + 1) % 5 + 5 * (i / 5)) z && s ((i % 5 + 2) % 5 + 5 * (i / 5)) z)

/-- ι: the round constant XORed into lane `0`. -/
def iota (rc : UInt64) (s : Bits) : Bits := fun i z => s i z ^^ (decide (i = 0) && rc.toBitVec.getLsbD z)

/-- One round. -/
def round (s : Bits) (rc : UInt64) : Bits := iota rc (chi (rhoPi (theta s)))

/-- Keccak-f[1600]: the `24` rounds. -/
def keccakF (s : Bits) : Bits := keccakRC.foldl round s

end KeccakBits

/-- The bits of a state of lanes. -/
def laneBits (a : KeccakState) : Bits := fun i z => (LeanVM.Semantics.Keccak.lane a i).toBitVec.getLsbD z

/-- Two bit states agree on the `25 × 64` bits of a state. -/
def BitsEq (s s' : Bits) : Prop := ∀ i < 25, ∀ z < 64, s i z = s' i z

/-! ## Lemmas on bits -/

/-- `n % 64` is below `64`. -/
theorem mod64_lt (n : Nat) : n % 64 < 64 := Nat.mod_lt _ (by decide)

/-- Bit `z` of a lane rotated left by `n < 64`. -/
theorem getLsbD_rot (x : UInt64) (n z : Nat) (hn : n < 64) :
    (LeanVM.Semantics.Keccak.rot x n).toBitVec.getLsbD z =
      (decide (z < 64) && x.toBitVec.getLsbD ((z + 64 - n) % 64)) := by
  unfold LeanVM.Semantics.Keccak.rot
  split
  · subst n
    by_cases hz : z < 64
    · simp [hz, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    · simp only [hz, decide_false, tsub_zero, Nat.add_mod_right, Bool.false_and]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  · rename_i hn0
    have h1 : (n.toUInt64.toBitVec % 64).toNat = n := by
      simp [UInt64.toNat_toBitVec]; omega
    have h2 : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by
      simp; omega
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h1, h2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hz : z < 64
    · by_cases hzn : z < n
      · simp only [hz, decide_true, hzn, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]
        have : (z + 64 - n) % 64 = 64 - n + z := by omega
        rw [this]
      · simp only [hz, decide_true, hzn, decide_false, Bool.not_false, Bool.and_self, Bool.true_and]
        have : (z + 64 - n) % 64 = z - n := by omega
        rw [this, BitVec.getLsbD_of_ge x.toBitVec (64 - n + z) (by omega), Bool.or_false]
    · simp only [hz, decide_false, Bool.false_and, Bool.false_or]
      exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- `piInv` inverts `keccakPi`. -/
theorem piInv_keccakPi : ∀ i < 25, piInv (keccakPi i) = i := by decide
/-- `piInv` is a right inverse of `keccakPi` on the `25` lanes. -/
theorem keccakPi_piInv : ∀ j < 25, keccakPi (piInv j) = j := by decide
/-- `keccakRho`'s entries are `rho`. -/
theorem rho_eq : ∀ i < 25, keccakRho.getD i 0 = rho i := by decide

/-- **A round, bit by bit, is `Spec.Keccak`'s `Keccak.round`.** -/
theorem round_bits (a : KeccakState) (rc : UInt64) : ∀ i < 25, ∀ z < 64,
    laneBits (LeanVM.Semantics.Keccak.round a rc) i z = KeccakBits.round (laneBits a) rc i z := by
  intro i hi z hz
  rw [LeanVM.Fast.Keccak.round_eq_roundLanes]
  interval_cases i
  all_goals simp only [laneBits, LeanVM.Semantics.Keccak.lane, LeanVM.Fast.Keccak.roundLanes,
    Array.getD_eq_getD_getElem?, Vector.size_toArray,
    Nat.ofNat_pos, getElem?_pos, Vector.getElem_toArray, Option.getD_some, Nat.reduceLT,
    Nat.lt_add_one, Nat.one_lt_ofNat, List.size_toArray, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
    List.getElem_toArray, List.getElem_cons_zero, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_xor, getLsbD_rot, hz, decide_true, tsub_zero, Nat.add_mod_right, Bool.bne_assoc, mod64_lt,
    Nat.add_one_sub_one, Nat.mod_add_mod, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_not, Nat.reduceSubDiff,
    KeccakBits.round, KeccakBits.iota, KeccakBits.chi, KeccakBits.rhoPi, KeccakBits.theta, piInv, rho,
    KeccakBits.thetaD, KeccakBits.thetaC, Nat.zero_mod, Nat.mod_succ, Vector.getElem?_toArray, List.foldl_cons,
    mul_one, Nat.reduceMul, List.foldl_nil, Nat.one_mod, Nat.zero_div, mul_zero, add_zero, Nat.reduceMod, Nat.mod_self,
    List.getElem_cons_succ, Nat.reduceDiv, one_ne_zero, decide_false, Bool.false_and, Bool.bne_false,
    OfNat.ofNat_ne_zero, Nat.div_self]

/-! ## The rounds -/

/-- `BitsEq` is reflexive. -/
theorem BitsEq.refl (s : Bits) : BitsEq s s := fun _ _ _ _ => rfl

/-- `BitsEq` is transitive. -/
theorem BitsEq.trans {s s' s'' : Bits} (h : BitsEq s s') (h' : BitsEq s' s'') : BitsEq s s'' :=
  fun i hi z hz => (h i hi z hz).trans (h' i hi z hz)

/-- `piInv` maps lanes to lanes. -/
theorem piInv_lt : ∀ j < 25, piInv j < 25 := by decide

/-- A round reads only the state's `25 × 64` bits. -/
theorem round_congr {s s' : Bits} (rc : UInt64) (h : BitsEq s s') :
    BitsEq (KeccakBits.round s rc) (KeccakBits.round s' rc) := by
  have hC : ∀ x < 5, ∀ z < 64, KeccakBits.thetaC s x z = KeccakBits.thetaC s' x z := by
    intro x hx z hz
    simp only [KeccakBits.thetaC, List.foldl_cons, List.foldl_nil]
    rw [h x (by omega) z hz, h (x + 5 * 1) (by omega) z hz, h (x + 5 * 2) (by omega) z hz,
      h (x + 5 * 3) (by omega) z hz, h (x + 5 * 4) (by omega) z hz]
  have hT : BitsEq (KeccakBits.theta s) (KeccakBits.theta s') := by
    intro i hi z hz
    simp only [KeccakBits.theta, KeccakBits.thetaD]
    rw [h i hi z hz, hC _ (by omega) z hz, hC _ (by omega) _ (mod64_lt _)]
  have hR : BitsEq (KeccakBits.rhoPi (KeccakBits.theta s)) (KeccakBits.rhoPi (KeccakBits.theta s')) := by
    intro j hj z _
    exact hT _ (piInv_lt j hj) _ (mod64_lt _)
  intro i hi z hz
  simp only [KeccakBits.round, KeccakBits.iota, KeccakBits.chi]
  rw [hR i hi z hz, hR _ (by omega) z hz, hR _ (by omega) z hz]

/-- Folding rounds from equal states gives equal states. -/
theorem foldl_round_congr {s s' : Bits} (rcs : List UInt64) (h : BitsEq s s') :
    BitsEq (rcs.foldl KeccakBits.round s) (rcs.foldl KeccakBits.round s') := by
  induction rcs generalizing s s' with
  | nil => exact h
  | cons rc rcs ih => exact ih (round_congr rc h)

/-- **Keccak-f[1600], bit by bit, is `keccakF1600`.** -/
theorem keccakF_bits (a : KeccakState) : BitsEq (laneBits (keccakF1600 a)) (KeccakBits.keccakF (laneBits a)) := by
  suffices ∀ (rcs : List UInt64) (a : KeccakState),
      BitsEq (laneBits (rcs.foldl LeanVM.Semantics.Keccak.round a)) (rcs.foldl KeccakBits.round (laneBits a)) by
    unfold keccakF1600 KeccakBits.keccakF; exact this _ a
  intro rcs
  induction rcs with
  | nil => intro a; exact BitsEq.refl _
  | cons rc rcs ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons]
    exact (ih (LeanVM.Semantics.Keccak.round a rc)).trans (foldl_round_congr rcs (round_bits a rc))

/-! ## The rounds one at a time -/

/-- Bit `z` of a `UInt64` as a number is bit `z` of its bit vector. -/
theorem testBit_toNat64 (w : UInt64) (z : ℕ) : w.toNat.testBit z = w.toBitVec.getLsbD z := by
  rw [← UInt64.toNat_toBitVec, BitVec.testBit_toNat]

/-- The bit state after the first `j` rounds of Keccak-f. -/
def stAfter (s : Bits) (j : ℕ) : Bits := (keccakRC.take j).foldl KeccakBits.round s

/-- Keccak-f has 24 round constants. -/
theorem keccakRC_length : keccakRC.length = 24 := rfl

/-- The state after `j + 1` rounds is round `j` of the state after `j`. -/
theorem stAfter_succ (s : Bits) (j : ℕ) (hj : j < 24) :
    stAfter s (j + 1) = KeccakBits.round (stAfter s j) (keccakRC.getD j 0) := by
  have h1 : keccakRC[j]? = some (keccakRC.getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [keccakRC_length]; exact hj)]
    rfl
  unfold stAfter
  rw [List.take_add_one, List.foldl_append, h1]
  rfl

/-- The state after 24 rounds is `keccakF`. -/
theorem stAfter_24 (s : Bits) : stAfter s 24 = KeccakBits.keccakF s := by
  unfold stAfter KeccakBits.keccakF
  rw [List.take_of_length_le (by rw [keccakRC_length])]

/-- θ's column parity, its four XORs written out. -/
theorem thetaC_eq (s : Bits) (x z : ℕ) :
    KeccakBits.thetaC s x z = (s x z ^^ s (x + 5) z ^^ s (x + 10) z ^^ s (x + 15) z ^^ s (x + 20) z) := rfl

/-- A round at lane `x + 5y`, χ's neighbours in the row written out. -/
theorem round_apply (t : Bits) (rc : UInt64) (x y z : ℕ) (hx : x < 5) :
    KeccakBits.round t rc (x + 5 * y) z =
      ((KeccakBits.rhoPi (KeccakBits.theta t) (x + 5 * y) z ^^
        (!KeccakBits.rhoPi (KeccakBits.theta t) ((x + 1) % 5 + 5 * y) z &&
          KeccakBits.rhoPi (KeccakBits.theta t) ((x + 2) % 5 + 5 * y) z)) ^^
        (decide (x + 5 * y = 0) && rc.toBitVec.getLsbD z)) := by
  have e1 : (x + 5 * y) % 5 = x := by omega
  have e2 : (x + 5 * y) / 5 = y := by omega
  simp only [KeccakBits.round, KeccakBits.iota, KeccakBits.chi, e1, e2]

/-- `keccakF` takes bit states that agree to bit states that agree. -/
theorem keccakF_congr {s s' : Bits} (h : BitsEq s s') : BitsEq (KeccakBits.keccakF s) (KeccakBits.keccakF s') :=
  foldl_round_congr _ h

/-- Bit `t` of byte `k` of a lane's little-endian bytes is the lane's bit `8k + t`. -/
theorem wordBytes_bit (w : UInt64) {k t : Nat} (hk : k < 8) (ht : t < 8) :
    ((LeanVM.Protocol.KeccakHash.wordBytes w).getD k 0).toNat.testBit t = w.toBitVec.getLsbD (8 * k + t) := by
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, Nat.toUInt64_eq, UInt64.ofNat_mul, UInt64.reduceOfNat,
    List.getD_eq_getElem?_getD, List.length_map, List.length_range, hk, getElem?_pos, List.getElem_map,
    List.getElem_range, Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    UInt64.reduceToNat, UInt64.toNat_ofNat', Nat.reducePow, Nat.mul_mod_mod, Nat.reduceDvd, Nat.mod_mod_of_dvd]
  have h1 : 8 * k % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  rw [h1, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    ← UInt64.toNat_toBitVec, BitVec.testBit_toNat]
  simp [ht]

end Base.Keccak

end
