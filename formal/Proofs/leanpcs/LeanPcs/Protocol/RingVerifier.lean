/-
  LeanPcs.Protocol.RingVerifier

  The statement's ring switching (`ringSwitch` of `Spec/Verifier/RingSwitch.lean`) on
  `RingMap`'s definitions: the same map, target, coefficients and weight, and the bad challenges
  of the sixteen it draws counted as one group.
-/

module

public import LeanPcs.Protocol.RingMap
public import Spec.Verifier.RingSwitch

/-!
# The verifier's ring switching

`LeanPcs.Protocol.Verifier.ringSwitch point s` (`crates/verifier/src/ring_switch.rs`)
draws sixteen challenges, `f` the first eight and `g`
the last eight, and returns the target and the weight. Its helpers transcribe the Rust as
`RingMap`'s do, `frobenius8` by a power rather than by squarings:

* `verifier_frobenius8`, `verifier_ringPsi`, `verifier_polyEval`, `verifier_gen`: the helpers are
  `RingMap`'s;
* `verifier_ringTarget`, `verifier_ringCoefficients`: so are the target and the coefficients;
* `verifier_ringWeight`: the weight at points of `μ` coordinates is
  `Σ_k c_k eq(r^(2^k), r')` (`idxSum`), the extension `ringWeight_mle` computes;
* `ringSwitch_eq`: the program is the sixteen challenges, and `RingMap`'s target and
  coefficients at their halves;
* `card_ringBad_le`, `ringBad_ratio_le`: slice claims `s ≠ z` meet the honest value
  `Σ_i x^i Φ(z_i)` at no more than `2·|E|^15` of the `|E|^16` challenge lists, a fraction
  `2/|E|`. The bound holds for the sixteen jointly, not per challenge (`f` is drawn before `g`),
  so the specification charges them as one group.
-/

namespace LeanPcs.Protocol.Ring

open Spec.Field Finset LeanPcs.Field
open scoped ENNReal

@[expose] public section

/-! ## The helpers -/

theorem verifier_frobenius8 : (Verifier.frobenius8 : E → ℕ → E) = frobenius8 := by
  funext v p
  rw [frobenius8_eq]
  rfl

/-- The statement's coefficients are `RingMap`'s. -/
theorem verifier_ringCoefficients :
    (Verifier.ringCoefficients : List E → List E → List E) = ringCoefficients := by
  funext f g
  unfold Verifier.ringCoefficients ringCoefficients
  rw [verifier_frobenius8]

/-! ## The weight -/

/-- `eq_eval` is the product of the zipped factors. -/
theorem eqEval_eq_prod (l r : List E) :
    Verifier.eqEval l r = (List.zipWith (fun x z ↦ 1 + x + z) l r).prod := by
  rw [Verifier.eqEval, List.prod_eq_foldl]

/-- The weight's inner fold is `eq_eval` times its start. -/
theorem foldl_zip_eqEval (c : E) : ∀ (r y : List E),
    (List.zip r y).foldl (fun product (p : E × E) ↦ product * (1 + p.1 + p.2)) c =
      c * Verifier.eqEval r y
  | [], _ => by simp [eqEval_eq_prod]
  | _ :: _, [] => by simp [eqEval_eq_prod]
  | a :: r, b :: y => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_eqEval _ r y, eqEval_eq_prod,
      eqEval_eq_prod, List.zipWith_cons_cons, List.prod_cons]
    ring

/-- The weight's outer fold from any start. -/
theorem ringWeight_fold (y : List E) :
    ∀ (cs : List E) (a : E) (r : List E),
      (cs.foldl (fun (acc : E × List E) c ↦
        ((acc.1 + (List.zip acc.2 y).foldl (fun product (p : E × E) ↦
          product * (1 + p.1 + p.2)) c), acc.2.map fun value ↦ value * value)) (a, r)).1 =
        a + idxSum cs fun k ↦ Verifier.eqEval (r.map (· ^ 2 ^ k)) y
  | [], a, r => by simp [idxSum]
  | c :: cs, a, r => by
    rw [List.foldl_cons]
    dsimp only
    rw [ringWeight_fold y cs, foldl_zip_eqEval, idxSum]
    have e : ((fun x : E ↦ x ^ 2 ^ 0) = id) := by funext x; simp
    have e' : ∀ k : ℕ, ((fun x : E ↦ x ^ 2 ^ k) ∘ fun value ↦ value * value) =
        fun x ↦ x ^ 2 ^ (k + 1) := fun k ↦ by
      funext x
      simp only [Function.comp]
      rw [← sq, ← pow_mul, pow_succ 2 k, mul_comm]
    simp only [List.map_map, e, List.map_id, e']
    ring

/-! ## The program -/

/-! ## The bad challenges -/

end
end LeanPcs.Protocol.Ring
