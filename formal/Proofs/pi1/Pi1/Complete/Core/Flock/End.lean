-- New here: Flock's completeness in the glue's form.
module

public import Pi1.Complete.Core.Flock.Complete
public import Pi1.Complete.Core.Flock.Term
public import Pi1.Complete.Glue.Defs

/-!
# Flock's completeness in the glue's form

**`flockComplete_of`**: `Pi1.Complete.Glue.FlockComplete` (the honest Flock prover on a placed trace's `q_flock`,
from any written channel, writes bytes `B` that the verifier's `verifyWalked` reads back to the prover's point and
slices, one value required zero, which is zero) from `flock_complete` and `termEqL_holds`, given three facts about
`q_flock`'s words, stated here:

* `QflockSize`: `q_flock` has `2^11` words a block, one block a `SHA3` row;
* `ZcInitHolds`: the zerocheck's skip interpolates (`ZcInit`) on every trace's `q_flock`;
* `LinInitHolds`: the lincheck's first claim (`LinInit`) on every trace's `q_flock`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Prover Spec.KeccakVm

/-- The height of a trace's `SHA3` table. -/
abbrev sha3H (trace : Trace) : Nat := trace.shape.heights.getD opSha3 0

/-- **`q_flock`'s size**: `2^11` words a block, `2^h_SHA3` blocks. -/
def QflockSize : Prop :=
  ∀ trace : Trace, trace.shape.validate = true →
    (qflockOf trace).size = 2 ^ (keccakR1csLogSize + sha3H trace - packing)

/-- **The skip's interpolation on every trace's `q_flock`.** -/
def ZcInitHolds : Prop :=
  ∀ (trace : Trace) (c' : E), trace.shape.validate = true →
    ZcInit (sha3H trace) c' ((qflockOf trace).map (·.lane))

/-- **The lincheck's first claim on every trace's `q_flock`.** -/
def LinInitHolds : Prop :=
  ∀ trace : Trace, trace.shape.validate = true → LinInit (sha3H trace) ((qflockOf trace).map (·.lane))

theorem sha3H_ge (trace : Trace) (hv : trace.shape.validate = true) : 7 ≤ sha3H trace := by
  simp only [Shape.validate, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2

/-- **Flock's completeness in the glue's form**, given `QflockSize`, `ZcInitHolds` and `LinInitHolds`. -/
theorem flockComplete_of (hq : QflockSize) (hZ : ZcInitHolds) (hL : LinInitHolds) : Glue.FlockComplete := by
  intro g trace hv c hc eqFirst
  have hκ : 3 ≤ sha3H trace := by have := sha3H_ge trace hv; omega
  obtain ⟨point, slices, hrun, hw, hpre, -⟩ := flock_complete g (sha3H trace) hκ eqFirst (qflockOf trace)
    (hq trace hv) (hZ trace eqFirst hv) (hL trace hv) termEqL_holds hc
    (S := (wrun (flockProve (pg g) (keccakR1csLogSize + sha3H trace) eqFirst (qflockOf trace)) c).2.stream.toList)
    (List.prefix_refl _) #[]
  obtain ⟨B, hB⟩ := hpre
  refine ⟨point, slices, _, B, [0], ?_, hw, hB.symm, by simp, fun rest Z ↦ ?_⟩
  · show (pure (wrun (flockProve (pg g) (keccakR1csLogSize + sha3H trace) eqFirst (qflockOf trace)) c) : Id _) = _
    rw [← hrun]
  · obtain ⟨point', slices', hrun', -, -, hv'⟩ := flock_complete g (sha3H trace) hκ eqFirst (qflockOf trace)
      (hq trace hv) (hZ trace eqFirst hv) (hL trace hv) termEqL_holds hc
      (S := (wrun (flockProve (pg g) (keccakR1csLogSize + sha3H trace) eqFirst (qflockOf trace)) c).2.stream.toList
        ++ rest) (List.prefix_append _ _) Z
    rw [hrun] at hrun'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun')
    show vrun g (verifyWalked (keccakR1csLogSize + sha3H trace) skip eqFirst) (R c (B ++ rest) Z) =
      (.ok (point, slices), R (wrun (flockProve (pg g) (keccakR1csLogSize + sha3H trace) eqFirst (qflockOf trace))
        c).2 rest (Z ++ [(0 : E)].toArray))
    have hR : R c (B ++ rest) Z = c.on ((wrun (flockProve (pg g) (keccakR1csLogSize + sha3H trace) eqFirst
        (qflockOf trace)) c).2.stream.toList ++ rest) Z := by
      rw [R, ← hB, List.append_assoc]
    rw [hR, hv']
    rw [R, Array.push_eq_append]

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.flockComplete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.flockComplete_of
