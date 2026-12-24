-- New here: the zerocheck's skip interpolates, on every block witness.
module

public import Pi1.Complete.Core.Flock.Skip.Node
public import Pi1.Complete.Core.Flock.Skip.Interp
public import Pi1.Complete.Core.Flock.End

/-!
# The zerocheck's skip on the honest `q_flock`

**`zcInitHolds_of`**: `ZcInitHolds` (the code's interpolation over `φ(0) … φ(15)` of eight zeros and the prover's
coset values is the zerocheck's sum, `ZcInit`) on every trace whose `q_flock` is a block witness (`BlockWitness`:
`A₀ z ∧ B₀ z = z` word by word, `abWords`).

The skip polynomial `skP` (`Skip/Poly.lean`, degree at most `14`) is the zerocheck's sum at the skip's challenge
(`eval_skP`), zero at the skip domain's nodes `φ(0) … φ(7)` on a block witness (`eval_skP_node_zero`), and the
prover's coset value `i` at `φ(8 + i)` (`cosetValues_getD`, `Skip/Node.lean`); so the interpolation of its values is
it at the challenge (`dot_eq_eval`, `Skip/Interp.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Prover Finset UniSound Polynomial Skip

/-- **`q_flock` is a block witness**: on every valid trace, `A₀ z ∧ B₀ z = z` word by word (`FlockBlock.abWords`). -/
def BlockWitness : Prop :=
  ∀ trace : Trace, trace.shape.validate = true → ∀ w : Nat,
    ((FlockBlock.abWords ((qflockOf trace).map (·.lane))).1[w]! &&&
      (FlockBlock.abWords ((qflockOf trace).map (·.lane))).2[w]!) = ((qflockOf trace).map (·.lane))[w]!

namespace Skip

/-- A byte of a conjunction of words, bit by bit. -/
theorem testBit_byteOf_and (x y : UInt64) (j : Nat) {s : Nat} (hs : s < 8) :
    (byteOf (x &&& y) j).testBit s = ((byteOf x j).testBit s && (byteOf y j).testBit s) := by
  have h255 : (255 : Nat).testBit s = true := by interval_cases s <;> rfl
  simp only [byteOf, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
  simp only [show (0xFF : UInt64).toNat = 255 from rfl, h255, Bool.and_true]

/-- **The skip polynomial vanishes on the skip domain** when `z = a ∧ b` word by word. -/
theorem eval_skP_node_zero (r : List E) (n : Nat) (a b z : Array UInt64) (hW : ∀ w : Nat, (a[w]! &&& b[w]!) = z[w]!)
    (q : Fin 8) : (skP r n a b z).eval (node8 q) = 0 := by
  rw [eval_skP_node]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hz : bitE z x q = bitE a x q * bitE b x q := by
    unfold bitE
    rw [← hW, testBit_byteOf_and _ _ _ q.isLt]
    cases (byteOf a[x / 8]! (x % 8)).testBit q <;> cases (byteOf b[x / 8]! (x % 8)).testBit q <;> simp
  rw [hz, CharTwo.add_self_eq_zero, mul_zero]

theorem zcR_length (n : Nat) (hn : 7 ≤ n) (c' : E) : (zcR n c').length = n := by
  simp [zcR, powSquares, fixedChallenges, nFixedChallenges]
  omega

theorem zcR_take (n : Nat) (c' : E) :
    (zcR n c').take 3 = [Spec.Pi1.phi 0xF7, Spec.Pi1.phi 0x53, Spec.Pi1.phi 0xB5] := by
  rw [zcR, List.take_append_of_le_length (by simp [fixedChallenges])]
  rfl

theorem zcR_inK (n : Nat) (c' : E) (k : Nat) : InK (((zcR n c').take 3).getD k 0) := by
  rw [zcR_take]
  rcases k with _ | _ | _ | k
  · exact inK_phi _
  · exact inK_phi _
  · exact inK_phi _
  · simp only [List.getD_cons_succ, List.getD_nil]
    exact Subfield.zero_mem _

end Skip

/-- **The skip's interpolation on a block witness.** -/
theorem zcInit_of (κ : Nat) (c' : E) (words : Array UInt64)
    (hW : ∀ w : Nat, ((FlockBlock.abWords words).1[w]! &&& (FlockBlock.abWords words).2[w]!) = words[w]!) :
    ZcInit κ c' words := by
  intro zSkip
  have hr : (zcR (14 + κ) c').length = 14 + κ := Skip.zcR_length (14 + κ) (by omega) c'
  have hP := eval_skP (zcR (14 + κ) c') (FlockBlock.abWords words).1 (FlockBlock.abWords words).2 words zSkip
  rw [hr] at hP
  rw [← hP]
  refine dot_eq_eval _ ((natDegree_skP _ _ _ _ _).trans (by omega)) _ (fun i hi ↦ ?_) zSkip
  by_cases h8 : i < 8
  · rw [List.getD_append _ _ _ _ (by simpa using h8)]
    rw [show (List.replicate 8 (0 : E)).getD i 0 = 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [h8]]
    exact (eval_skP_node_zero _ _ _ _ _ hW ⟨i, h8⟩).symm
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate,
      cosetValues_getD _ _ hr (by omega) (zcR_inK _ c') _ _ _ (by omega)]
    congr 2
    omega

/-- **`ZcInitHolds` from the block witness.** -/
theorem zcInitHolds_of (hW : BlockWitness) : ZcInitHolds :=
  fun trace c' hv ↦ zcInit_of _ c' _ (hW trace hv)

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.zcInitHolds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.zcInitHolds_of

/-- info: 'Pi1.Complete.FlockCore.zcInit_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.zcInit_of

/-- info: 'Pi1.Complete.FlockCore.Skip.cosetValues_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.Skip.cosetValues_getD
