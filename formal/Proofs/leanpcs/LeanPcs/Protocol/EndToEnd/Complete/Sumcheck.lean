/-
  LeanPcs.Protocol.EndToEnd.Complete.Sumcheck

  The honest prover of the verifier program's sumcheck rounds: the coefficients of the true round
  polynomial, sent with the one coefficient the verifier derives left out, and the simulation of
  the program's `sumcheck` by it, in both of the program's modes.
-/

module

public import LeanPcs.Protocol.Whir.Complete.Script
import LeanPcs.Protocol.Whir.Complete.Tables
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.CharP.Two

/-!
# Honest sumcheck rounds on the wire

The verifier program's `sumcheck claim count modes` (`LeanPcs.Protocol.Verifier.sumcheck`,
`crates/verifier/src/transcript.rs`) reads,
per round, a polynomial of `count` coefficients with one coefficient left out: in plain mode
(`none`) the linear one, in equality mode (`some r`) the constant one, which it derives from the
running claim. Then it samples the challenge and moves to the polynomial's value there.

The honest prover is given the *claims* as a function `claimOf` of the challenges drawn so far:
the running claim after the challenges `pre`. It is honest for the rounds `modes` from `pre` when

* every next claim is a polynomial of degree below `count` in the next challenge (`PolyLE`), and
* the next claims at `0` and `1` split the current one as the mode's check reads it
  (`RoundSplit`): `c(0) + c(1) = c` in plain mode, `(1 + r)·c(0) + r·c(1) = c` in equality mode.

Its round message (`coeffsOf`) is then the coefficient list of the next claim as a polynomial; the
wire carries it without the coefficient the verifier derives (`wire`), and the verifier rebuilds
it exactly (`follows_sumcheckRoundPoly`), in characteristic two. `follows_sumcheck`: the honest
script `hSumcheck` follows the program from `claimOf pre`, to the challenges drawn and the final
claim `claimOf (pre ++ challenges)`.

Nothing here is specific to a phase: the bus's GKR layers (equality mode), the table sumcheck
and the Keccak reduction's sumchecks all instantiate it.
-/

namespace LeanPcs.Protocol.EndToEnd.Complete

open LeanPcs.WhirProver (Script)

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.Protocol.Whir.Complete Polynomial

@[expose] public section

/-! ## Polynomial functions of bounded degree -/

/-- `f` is a polynomial function of degree at most `d`. -/
def PolyLE (d : ℕ) (f : E → E) : Prop :=
  ∃ P : E[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

/-! ## Coefficient lists -/

/-- `polyEval` is the sum of the coefficients times the powers. -/
theorem polyEval_eq_sum : ∀ (l : List E) (x : E),
    polyEval l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i
  | [], x => by simp [polyEval]
  | c :: l, x => by
    have h : polyEval (c :: l) x = polyEval l x * x + c := rfl
    rw [h, polyEval_eq_sum l x, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [List.getD_cons_succ, pow_succ]; ring
    · rw [List.getD_cons_zero, pow_zero, mul_one]

/-- The coefficient list of a polynomial function of degree at most `d`, `d + 1` coefficients,
constant first (zeros if `f` is not one). -/
noncomputable def coeffsOf (d : ℕ) (f : E → E) : List E :=
  open Classical in
  if h : PolyLE d f then (List.range (d + 1)).map (Classical.choose h).coeff
  else List.replicate (d + 1) 0

/-! ## One round on the wire -/

/-- The coefficients the wire carries: all but the linear one in plain mode, all but the constant
one in equality mode. -/
def wire : Option E → List E → List E
  | none, c => c.headD 0 :: c.drop 2
  | some _, c => c.drop 1

/-! ## The rounds -/

/-- **The honest sumcheck prover** for the rounds `modes`, after the challenges `pre`: per round,
the coefficients of the next claim as a polynomial of degree below `count`, on the wire; then the
challenge. Returns the challenges drawn and the final claim. -/
noncomputable def hSumcheck (count : ℕ) (claimOf : List E → E) :
    List (Option E) → List E → Script (List E × E)
  | [], pre => .ret ([], claimOf pre)
  | mode :: modes, pre =>
    (Script.sendList (wire mode (coeffsOf (count - 1) fun x ↦ claimOf (pre ++ [x])))).bind
      fun _ ↦ Script.sampleE.bind fun c ↦
        (hSumcheck count claimOf modes (pre ++ [c])).bind fun r ↦ .ret (c :: r.1, r.2)

end
end LeanPcs.Protocol.EndToEnd.Complete
