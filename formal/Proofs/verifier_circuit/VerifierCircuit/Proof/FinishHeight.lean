module

public import Spec.VerifierCircuit.Shape
public import VerifierCircuit.Proof.FinishWindow

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Parameters
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem log2Ceil_le (n h : Nat) : log2Ceil n ≤ h ↔ n ≤ 2^h := by
  by_cases small : n-1 = 0
  · have p := Nat.two_pow_pos h
    simp only [log2Ceil,bitLength,small,ite_true,Nat.zero_le,true_iff]
    omega
  · simp only [log2Ceil,bitLength,ite_eq_right small,Nat.succ_le_iff,Nat.log2_lt small]
    omega

theorem height_class_iff (count height floor : Nat) :
    max (log2Ceil count) floor = height ↔
      floor ≤ height ∧ count ≤ 2^height ∧ (floor < height → 2^(height-1) < count) := by
  have upper := log2Ceil_le count height
  have lower := log2Ceil_le count (height-1)
  omega

/-- The two top-bit tests and the lower nonzero test pick the exact stock height class. -/
theorem rowCount_class_iff (height floor low below : Nat) (top next : Bool)
    (admitted : floor ≤ height) (fits : low < 2^height)
    (splitLow : floor < height → low = (if next then 2^(height-1) else 0) + below)
    (fitsBelow : floor < height → below < 2^(height-1)) :
    ((top = true → low = 0) ∧ (height > floor → top ≠ next ∧ (next = true → below ≠ 0))) ↔
      max (log2Ceil ((if top then 2^height else 0) + low)) floor = height := by
  rw [height_class_iff]
  by_cases above : floor < height
  · have hp : 2^height = 2^(height-1)*2 := by
      rw [← Nat.pow_succ,show (height-1).succ = height by omega]
    have s := splitLow above
    have f := fitsBelow above
    cases top <;> cases next <;> simp_all <;> omega
  · cases top <;> simp_all <;> omega

end VerifierCircuit.Proof
