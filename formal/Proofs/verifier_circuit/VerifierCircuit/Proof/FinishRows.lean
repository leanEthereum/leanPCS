module

public import VerifierCircuit.Proof.FinishHeight
import LeanPcs.Field
import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The ordinary integer encoded by the first slots of the row-count gadget. -/
def rowPrefix (w : Word → UInt64) (ids : List Word) (n : Nat) : Nat :=
  (packedLimbs w ((ids.take n).map Val.ofWord) 0).lane.toNat

private theorem prefix_read {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {n : Nat} (hn : n ≤ ids.length) (fits : n ≤ 64) (j : Nat) :
    (rowPrefix w ids n).testBit j = if h : j < n then w (ids[j]'(Nat.lt_of_lt_of_le h hn)) == 1 else false := by
  rw [rowPrefix,packed_word_bit w base _ _ _ (by simp; omega) (fun i hi => ok _ (List.mem_of_mem_take hi))]
  by_cases h : j < n
  · simp [h,List.getD_eq_getElem?_getD,Nat.lt_of_lt_of_le h hn]
  · simp [h,List.getD_eq_getElem?_getD]

theorem rowPrefix_lt {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {n : Nat} (hn : n ≤ ids.length) (fits : n ≤ 64) : rowPrefix w ids n < 2^n := by
  by_contra! big
  obtain ⟨j,hj,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow big
  rw [prefix_read base ok hn fits, dite_eq_right (Nat.not_lt_of_ge hj)] at bit
  contradiction

theorem rowPrefix_succ {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {n : Nat} (hn : n < ids.length) (fits : n < 64) :
    rowPrefix w ids (n+1) = (if w ids[n] == 1 then 2^n else 0) + rowPrefix w ids n := by
  have small := rowPrefix_lt base ok hn.le fits.le
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix_read base ok hn fits j]
  by_cases lt : j < n
  · have h : j < n+1 := by omega
    simp only [dite_eq_left h]
    split <;> simp [Nat.testBit_two_pow_add_gt lt,prefix_read base ok hn.le fits.le,lt]
  by_cases eq : j = n
  · subst j
    simp only [Nat.lt_succ_self,dite_true]
    split <;> rename_i hb <;> simp_all [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow small]
  · have big : n+1 ≤ j := by omega
    have p : 2^n + rowPrefix w ids n < 2^j := lt_of_lt_of_le (by rw [Nat.pow_succ]; omega : _ < 2^(n+1))
      (Nat.pow_le_pow_right (by decide) big)
    have q : rowPrefix w ids n < 2^j := by omega
    rw [dite_eq_right (Nat.not_lt_of_ge big)]
    by_cases hb : w ids[n] = 1 <;> simp [hb,Nat.testBit_lt_two_pow p,Nat.testBit_lt_two_pow q]

private def digit (b : Bool) : E := if b then 1 else 0
private def number (n : Nat) := ofK (K.ofBits n)

private theorem number_ne_zero {n : Nat} (bound : n < 2^64) : number n ≠ 0 ↔ n ≠ 0 := by
  unfold number
  simp only [ne_eq]
  rw [← LeanVM.Parameters.ofK_zero,LeanVM.Parameters.ofK_injective.eq_iff,K.ofBits_eq_zero_iff bound]

private theorem append_digit (n h : Nat) (small : n < 2^h) (fits : h < 64) (bit : Bool) :
    number n + digit bit * number (2^h) = number ((if bit then 2^h else 0)+n) := by
  cases bit
  · simp [digit]
  · simp only [digit,ite_true,one_mul,number,← LeanVM.Parameters.ofK_add]
    apply congrArg ofK
    apply congrArg K.ofLane
    apply UInt64.toNat_inj.mp
    have hp : 2^h < UInt64.size := Nat.pow_lt_pow_right (by decide) fits
    have hn : n < UInt64.size := lt_trans small hp
    have sum : 2^h+n < UInt64.size := lt_of_lt_of_le (by rw [Nat.pow_succ]; omega : _ < 2^(h+1))
      (Nat.pow_le_pow_right (by decide) fits)
    change (UInt64.ofNat n ^^^ UInt64.ofNat (2^h)).toNat = (UInt64.ofNat (2^h+n)).toNat
    rw [UInt64.toNat_xor,UInt64.toNat_ofNat_of_lt' hp,UInt64.toNat_ofNat_of_lt' hn,UInt64.toNat_ofNat_of_lt' sum]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases lt : j < h
    · simp [Nat.ne_of_gt lt,Nat.testBit_two_pow_add_gt lt]
    by_cases eq : j = h
    · subst j; simp [Nat.testBit_two_pow_add_eq]
    · have top : 2^(h+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      have lim : 2^h+n < 2^j := by rw [Nat.pow_succ] at top; omega
      simp [Ne.symm eq,Nat.testBit_lt_two_pow lim,Nat.testBit_lt_two_pow (by omega : n < 2^j)]

/-- The executable field equations, including the inverse witness, select the stock height. -/
theorem rowCount_equations (count : E) (height floor low below : Nat) (top next : Bool)
    (admitted : floor ≤ height) (fits : height < 64) (small : low < 2^height)
    (splitLow : floor < height → low = (if next then 2^(height-1) else 0) + below)
    (smallBelow : floor < height → below < 2^(height-1)) :
    (count = ofK (K.ofBits low) + (if top then 1 else 0) * ofK (K.ofBits (2^height)) ∧
      (if top then 1 else 0) * ofK (K.ofBits low) = 0 ∧
      (floor < height → (if top then (1:E) else 0) + (if next then 1 else 0) = 1 ∧
        ∃ inv : E, ofK (K.ofBits below) * inv = (if next then 1 else 0))) ↔
    (count = ofK (K.ofBits ((if top then 2^height else 0) + low)) ∧
      max (log2Ceil ((if top then 2^height else 0) + low)) floor = height) := by
  rw [← rowCount_class_iff height floor low below top next admitted small splitLow smallBelow]
  change (count = number low + digit top * number (2^height) ∧ _ ) ↔ (count = number _ ∧ _)
  rw [append_digit low height small fits]
  apply and_congr_right
  intro _
  have ln : low < 2^64 := Nat.lt_trans small (Nat.pow_lt_pow_right (by decide) fits)
  have lowZero : number low = 0 ↔ low = 0 := not_iff_not.mp (number_ne_zero ln)
  have belowNonzero (h : floor < height) : number below ≠ 0 ↔ below ≠ 0 :=
    number_ne_zero (Nat.lt_of_lt_of_le (smallBelow h) (Nat.pow_le_pow_right (by decide) (by omega)))
  have inverse (x : E) : (∃ y, x*y = 1) ↔ x ≠ 0 := by
    constructor
    · rintro ⟨y,hy⟩ rfl
      simp at hy
    · exact fun h => ⟨x⁻¹,mul_inv_cancel₀ h⟩
  change (digit top * number low = 0 ∧ (floor < height → digit top + digit next = 1 ∧
    ∃ inv, number below * inv = digit next)) ↔ _
  cases top <;> cases next <;> by_cases h : floor < height <;>
    simp [digit,h,inverse,lowZero,belowNonzero,LeanPcs.Field.add_self_E]


theorem rowPrefix_value {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    (n : Nat) (assigned : ∀ j (hj : j < ids.length), (w ids[j] == 1) = n.testBit j)
    (width : Nat) (bound : width ≤ ids.length) (fits : width ≤ 64) :
    rowPrefix w ids width = n % 2^width := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix_read base ok bound fits,Nat.testBit_mod_two_pow]
  by_cases h : j < width <;> simp [h,assigned]

/-- The honest inverse in the lower row-count equation works at both endpoints. -/
theorem rowCount_honest (height floor low below : Nat) (top next : Bool)
    (admitted : floor ≤ height) (fits : height < 64) (small : low < 2^height)
    (splitLow : floor < height → low = (if next then 2^(height-1) else 0) + below)
    (smallBelow : floor < height → below < 2^(height-1))
    (valid : max (log2Ceil ((if top then 2^height else 0)+low)) floor = height)
    (above : floor < height) :
    ofK (K.ofBits below) * (ofK (K.ofBits below))⁻¹ = (if next then 1 else 0) := by
  obtain ⟨topLow,digits⟩ := (rowCount_class_iff height floor low below top next admitted small splitLow
      smallBelow).mpr valid
  obtain ⟨distinct,nz⟩ := digits above
  cases next with
  | true =>
    exact mul_inv_cancel₀ ((number_ne_zero (lt_of_lt_of_le (smallBelow above)
      (Nat.pow_le_pow_right (by decide) (by omega)))).mpr (nz rfl))
  | false =>
    have topOne : top = true := by cases top <;> first | rfl | exact (distinct rfl).elim
    have empty := topLow topOne
    have parts := splitLow above
    simp [empty] at parts
    rw [← parts,K.ofBits_zero,LeanVM.Parameters.ofK_zero,zero_mul]
    rfl

end VerifierCircuit.Proof
