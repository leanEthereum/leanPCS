/-
  LeanPcs.Semantics.Lemmas

  Lemmas about the definitions of `Spec.LeanIsa`: the lanes of a `K` word, and the execution loop
  at zero steps.
-/

module

public import LeanPCS.Spec.LeanIsa
import LeanPcs.Generator
import LeanPcs.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Lemmas about leanISA

`K.ofLane_lane`, `K.lane_ofLane`: a `K` word and its lane are each other's; `run_zero`: the
execution loop (`run`) at zero steps returns its registers.
-/

open LeanPCS


open Spec.LeanIsa

namespace LeanPcs.Semantics

open Spec.Field

@[expose] public section

/-! ## Lanes -/

/-- A `K` word is the word of its lane. -/
@[simp] theorem K.ofLane_lane (a : K) : K.ofLane a.lane = a := rfl

/-- A lane is the lane of its word. -/
@[simp] theorem K.lane_ofLane (w : UInt64) : (K.ofLane w).lane = w := rfl

/-! ## Execution -/

section

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}

/-- Zero steps go nowhere. -/
@[simp] theorem run_zero (r : Registers K) : run prog L 0 r = some r := rfl

end

end
end LeanPcs.Semantics
