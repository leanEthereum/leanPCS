/-
  LeanVM.Semantics.Lemmas

  The lemmas about the definitions of `Spec.LeanIsa`: addressing, fetching, the step, and the
  execution loop.
-/

module

public import Spec.LeanIsa
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Lemmas about leanISA

The load-bearing lemmas of `LeanVM.Semantics`, by section: the memory reader, the program's
fetch, the lanes of a `K` word, the step, and the execution loop (`run`), with the register
sequence of a trace (`Execution.regs`).
-/

namespace LeanVM.Semantics

open LeanVM.Parameters

@[expose] public section

/-! ## Addressing -/

/-! ## Readers and decision procedures -/

/-! ## Memory -/

/-! ### Load-bearing lemmas -/

/-! ## Instruction -/

/-! ### Proof helpers -/

/-! ### Load-bearing lemmas -/

/-! ## Lanes -/

/-- A `K` word is the word of its lane. -/
@[simp] theorem K.ofLane_lane (a : K) : K.ofLane a.lane = a := rfl

/-- A lane is the lane of its word. -/
@[simp] theorem K.lane_ofLane (w : UInt64) : (K.ofLane w).lane = w := rfl

/-! ## Step -/

/-! ### Load-bearing lemmas -/

/-! ## Execution -/

/-! ### The register sequence of a trace -/

/-! ### Load-bearing lemmas -/

section

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}

/-- Zero steps go nowhere. -/
@[simp] theorem run_zero (r : Registers K) : run prog L 0 r = some r := rfl

end

end
end LeanVM.Semantics
