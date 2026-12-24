-- New here: `q_flock`'s size.
module

public import Pi1.Complete.Core.Flock.Defs
public import Pi1.Complete.Core.Trace.Copies.Qflock

/-!
# `q_flock`'s size

`Spec.Pi1.Prover.qflockOf` is the first `2^h_SHA3` blocks (`Copies.blocksOf`), `2^11` words each: `2^(17 + h − 6)`
words (`qflockSize`).
-/

@[expose] public section

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

theorem qflockOf_eq_blocksOf (trace : Trace) : qflockOf trace = Core.Trace.Copies.blocksOf trace (2 ^ trace.shape.heights.getD Spec.KeccakVm.opSha3 0) :=
  rfl

/-- **`q_flock`'s size**: `2^11` words a block, `2^h_SHA3` blocks. -/
theorem qflockOf_size (trace : Trace) : (qflockOf trace).size = 2 ^ (keccakR1csLogSize + trace.shape.heights.getD Spec.KeccakVm.opSha3 0 - packing) := by
  rw [qflockOf_eq_blocksOf, Core.Trace.Copies.blocksOf_size,
    show keccakR1csLogSize + trace.shape.heights.getD Spec.KeccakVm.opSha3 0 - packing =
      11 + trace.shape.heights.getD Spec.KeccakVm.opSha3 0 from by
      simp only [keccakR1csLogSize, packing]; omega, pow_add]
  rfl

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.qflockOf_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.qflockOf_size
