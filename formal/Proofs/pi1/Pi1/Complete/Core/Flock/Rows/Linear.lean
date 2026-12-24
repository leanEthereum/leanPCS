-- New here: the block's linear part, bit by bit.
module

public import Pi1.Complete.Core.Trace.Copies.Keccak
public import KeccakVmProofs.KeccakFlock.Bits

/-!
# The block's linear part, bit by bit

Bit `z` of lane `i` of `Spec.Pi1.FlockBlock.piRhoTheta a` (`pi_rho_theta`) is `ρπθ` of `a`'s bits
(`KeccakFlock.KeccakBits.rhoPi (theta …)`): `piRhoTheta_bit`. And the round's products and output, lane by lane
(`round_t`, `round_out`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Pi1.Complete.Core.Trace.Copies

/-- The bits of an array of lanes (`0` past its end). -/
def bitsOf (a : Array UInt64) : KeccakFlock.Bits := fun l z ↦ (a[l]?.getD 0).toBitVec.getLsbD z

/-- **Bit `z` of the block's `ρπθ` lane `i`.** -/
theorem piRhoTheta_bit (a : Array UInt64) (i : ℕ) (hi : i < 25) (z : ℕ) (hz : z < 64) :
    ((piRhoTheta a)[i]?.getD 0).toBitVec.getLsbD z =
      KeccakFlock.KeccakBits.rhoPi (KeccakFlock.KeccakBits.theta (bitsOf a)) i z := by
  obtain ⟨s, hs, rfl⟩ := pi_onto i hi
  have hr := rho_lt s hs
  rw [piRhoTheta_pi a s hs, KeccakFlock.getLsbD_rot _ _ _ hr]
  simp only [hz, decide_true, Bool.true_and]
  unfold KeccakFlock.KeccakBits.rhoPi
  rw [KeccakFlock.piInv_keccakPi s hs, ← KeccakFlock.rho_eq s hs]
  generalize hzp : (z + 64 - keccakRho.getD s 0) % 64 = zp
  have hzp' : zp < 64 := by rw [← hzp]; exact Nat.mod_lt _ (by norm_num)
  unfold thetaS colF KeccakFlock.KeccakBits.theta KeccakFlock.KeccakBits.thetaD
  rw [KeccakFlock.thetaC_eq, KeccakFlock.thetaC_eq]
  simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, KeccakFlock.getLsbD_rot _ _ _ (show 1 < 64 by norm_num),
    hzp', decide_true, Bool.true_and, bitsOf]
  have e1 : (s + 4) % 5 = (s % 5 + 4) % 5 := by omega
  have e2 : (s + 1) % 5 = (s % 5 + 1) % 5 := by omega
  have e3 : (zp + 64 - 1) % 64 = (zp + 63) % 64 := by omega
  rw [e1, e2, e3]
  simp only [Bool.xor_assoc]

/-- **The round's products**, lane by lane: `¬b[x+1] ∧ b[x+2]`. -/
theorem round_t (a : Array UInt64) (j l : ℕ) (hl : l < 25) :
    (round a j).2.1[l]?.getD 0 =
      ~~~ (piRhoTheta a)[(l % 5 + 1) % 5 + 5 * (l / 5)]?.getD 0 &&& (piRhoTheta a)[(l % 5 + 2) % 5 + 5 * (l / 5)]?.getD 0 := by
  unfold round
  have hl' : l < Spec.Pi1.Keccak.lanes := hl
  simp [bang_eq, hl']

/-- **The round's output**, lane by lane: `b + t`, and `RC_j` on lane `0`. -/
theorem round_out (a : Array UInt64) (j l : ℕ) (hl : l < 25) :
    (round a j).2.2[l]?.getD 0 =
      ((piRhoTheta a)[l]?.getD 0 ^^^ (round a j).2.1[l]?.getD 0) ^^^ (if l = 0 then Spec.Pi1.Keccak.rc j else 0) := by
  rw [flock_lane a j l hl, round_t a j l hl]
  rfl

end Pi1.Complete.FlockCore.RowsProof

end

/-- info: 'Pi1.Complete.FlockCore.RowsProof.piRhoTheta_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.piRhoTheta_bit
