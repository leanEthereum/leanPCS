-- New here: the heap's root and leaf relations at `t` (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Chunks
public import Pi1.Complete.Core.Rel.Values.ReadBack

/-!
# The heap's root and its blocks' leaves at `t`

* **The root** (`heapRelationsE`'s third relation): `init · T(1) = fin`, the heap read at the point `(1, 0, …, 0)`, the
  digits of `1` (`S(1) = 0`): **`root_holds`**, given the heap's root times the initial state's fingerprint is the final
  state's (the bus's balance, the heap's facts).
* **A used block's leaves** (`heapBlockStepE`): `pull · R_b(t) + scale · Q_b(t) = push`, `R_b` the block read at the
  mixed point, `Q_b` the leaf quotient in its chunks (`Assemble/Used/Leaf.lean`'s `leaf_rel`), from that identity,
  which holds at every `t` when the leaf quotient is exact:
  * the memory's and the bytecode's (`pull`, `push` their final and initial fingerprints, `scale = w_r(t)`):
    `R P + P' = Q w_r` (**`leafAlg_plain`**);
  * a table's (`pull = P w_r + z²`, `push = P' w_r + z²`, `scale = w_r z`, `z = Z_act(t)`):
    `(R P + P') Z_pad + (R + 1) Z_act = Q w_r` with `Z_act Z_pad = w_r` (`Assemble/Used/Table.lean`'s
    `leafAlg_table_at`).
-/

@[expose] public section

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Complete.Core.Values
open Base.Novel (nov)

/-! ## The root -/

/-- The point `(1, 0, …, 0)` of `h` coordinates holds the digits of `1`. -/
theorem atOne_digits (h : ℕ) :
    ∀ l < h, ((List.range h).map fun l ↦ if l = 0 then (1 : E) else 0).getD l 0 = QuotientSecurity.sq^[l] 1 := by
  intro l hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  rcases l with _ | l
  · rfl
  · have h0 : QuotientSecurity.sq (1 : E) = 0 := by
      unfold QuotientSecurity.sq; rw [mul_one]; exact CharTwo.add_self_eq_zero 1
    simp only [Option.map_some, Option.getD_some, Nat.add_one_ne_zero, ↓reduceIte]
    rw [Function.iterate_succ_apply, h0, QuotientSecurity.sq_iterate_zero]

/-- **The root relation holds**: the heap's column at digits of `x` is `T(x)`, and `init · T(1) = fin`. -/
theorem root_holds (st : Stacks) {h : ℕ} (hv : ℕ → E) (init fin : E)
    (hH : ∀ (p : List E) (x : E), (∀ l < h, p.getD l 0 = QuotientSecurity.sq^[l] x) →
      columnAt (st .c2) .heap p = (nov 0 h hv).eval x)
    (hroot : init * (nov 0 h hv).eval 1 = fin) :
    RelationHolds st ⟨[term .heap ((List.range h).map fun l ↦ if l = 0 then (1 : E) else 0) init], fin⟩ := by
  unfold RelationHolds
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [termValue_term st _ (fun _ h ↦ by cases h), show st (Column.heap).commitment = st .c2 from rfl,
    hH _ 1 (atOne_digits h), hroot]

/-! ## The leaves -/

/-- **The memory's and the bytecode's leaf identity at `t`**: from `R P + P' = Q w_r`. -/
theorem leafAlg_plain {R P P' Q : E[X]} {r : ℕ} (hN : R * P + P' = Q * digitPoly r) (t : E) :
    P.eval t * R.eval t + QuotientSecurity.sq^[r] t * Q.eval t = P'.eval t := by
  have h := congrArg (Polynomial.eval t) hN
  simp only [Polynomial.eval_add, Polynomial.eval_mul, digitPoly_eval] at h
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination h + (QuotientSecurity.sq^[r] t * Q.eval t - P'.eval t) * h2

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.root_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.root_holds

/-- info: 'Pi1.Complete.Core.AtT.leafAlg_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.leafAlg_plain
