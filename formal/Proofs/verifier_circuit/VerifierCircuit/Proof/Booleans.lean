module

public import Spec.VerifierCircuit.Builder
public import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def IsBit (x : K) : Prop := x = 0 ∨ x = 1

private theorem bit_iff (a : K) : a * a + a = 0 ↔ IsBit a := by
  change a * a + a = 0 ↔ a = 0 ∨ a = 1
  rw [← show a * (a + 1) = a * a + a by ring, mul_eq_zero]
  exact or_congr_right CharTwo.add_eq_zero

/-- The three Boolean checks in one extension-field gate. -/
theorem booleanTriple (a b c : K) :
    let v := E.ofLimbs a b c
    v * v + E.ofLimbs a c b = E.ofLimbs 0 0 c ↔ IsBit a ∧ IsBit b ∧ IsBit c := by
  dsimp only
  rw [E.ext_c_iff, E.add_def, E.mul_def]
  dsimp only
  have cancel (x : K) : x + x = 0 := by exact neg_add_cancel x
  simp only [show c * b = b * c by ring, show b * a = a * b by ring,
    show c * a = a * c by ring, cancel, add_zero, zero_add]
  rw [show a * c + b * b + a * c = b * b by
    calc _ = (a * c + a * c) + b * b := by ac_rfl
         _ = _ := by rw [cancel, zero_add]]
  rw [show b * b + c * c + b = b * b + b + (c * c) by ac_rfl]
  rw [← bit_iff, ← bit_iff, ← bit_iff]
  constructor
  · rintro ⟨ha, hc, hbc⟩
    refine ⟨ha, ?_, hc⟩
    rw [CharTwo.add_eq_zero.mp hc] at hbc
    exact add_right_cancel (hbc.trans (zero_add c).symm)
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hc, ?_⟩
    rw [hb, zero_add]
    exact CharTwo.add_eq_zero.mp hc

end VerifierCircuit.Proof
