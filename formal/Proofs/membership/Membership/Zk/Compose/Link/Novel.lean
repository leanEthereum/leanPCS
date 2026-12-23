module

public import Membership.Claims.Read
public import Spec.Membership.Prover

/-!
# The prover's revealed values are its columns' polynomials

`Spec.Membership.revealedAt` (`crates/membership/quotient/src/v5z/prover.rs`, `revealed`) evaluates each column's
novel-basis coefficients at `s` and `s + 1` from their even and odd halves at the digits `w₁(s) … w_{h−1}(s)`
(`novelEval`, `poly.rs`'s `evaluate_interleaved`). `polyOf h c ∈ E[X]` is the polynomial of `2^h` coefficients `c`
(`tablePoly`):

* `novelEval_eq`: `novelEval` at digits `w` is `digitsEval` of the coefficients it reads;
* `polyOf_eval`, `polyOf_eval_add_one`: `polyOf (n + 1) c` at `z` and `z + 1` is `A + z B` and `A + (z + 1) B`, `A`
  and `B` the two halves at `w₁(z) … w_n(z)` (`S(z + 1) = S(z)`);
* **`revealedAt_take`**: the first three revealed values are `ũ(s)`, `ṽ(s + 1)`, `ũ(s + 1) + ṽ(s)` of the columns'
  polynomials.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.Zk.Compose

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.Claims (cubeIdx cubeIdx_lt ofFn_getD)

/-! ## `novelEval` -/

/-- One step of `novelEval`'s fold. -/
def stepE (cur : Array E) (d : E) : Array E :=
  Array.ofFn (n := cur.size / 2) fun j ↦ cur.getD (2 * j.val) 0 + d * cur.getD (2 * j.val + 1) 0

/-- `digitsEval` is linear in its table. -/
theorem digitsEval_add_smul {m : ℕ} (f g : (Fin m → Bool) → E) (a : E) (w : Fin m → E) :
    digitsEval (fun b ↦ f b + a * g b) w = digitsEval f w + a * digitsEval g w := by
  unfold digitsEval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The fold of `novelEval`** evaluates the novel-basis polynomial of an array of `2^L` entries at digits `w`. -/
theorem foldl_stepE : ∀ (L : ℕ) (w : Fin L → E) (cur : Array E), cur.size = 2 ^ L →
    ((List.ofFn w).foldl stepE cur).getD 0 0 = digitsEval (fun b : Fin L → Bool ↦ cur.getD (cubeIdx b) 0) w
  | 0, w, cur, _ => by
    simp [digitsEval, Membership.Claims.cubeIdx]
  | L + 1, w, cur, h => by
    have hs : (stepE cur (w 0)).size = 2 ^ L := by
      unfold stepE; rw [Array.size_ofFn, h, pow_succ]; omega
    rw [List.ofFn_succ, List.foldl_cons, foldl_stepE L _ _ hs, Membership.Claims.digitsEval_cons,
      ← digitsEval_add_smul]
    congr 1
    funext b
    have hb := cubeIdx_lt b
    unfold stepE
    rw [ofFn_getD _ (by rw [h, pow_succ]; omega), Membership.Claims.cubeIdx_cons,
      Membership.Claims.cubeIdx_cons]
    simp [Nat.add_comm]

/-- **`novelEval` at the digits `w`** is `digitsEval` of the entries `first + step · j`. -/
theorem novelEval_eq (coeffs : Array K) (first step L : ℕ) (w : Fin L → E) :
    novelEval coeffs first step (List.ofFn w) =
      digitsEval (fun b : Fin L → Bool ↦ ofK (coeffs.getD (first + step * cubeIdx b) 0)) w := by
  unfold novelEval
  rw [List.length_ofFn]
  rw [show (fun (cur : Array E) (d : E) ↦ Array.ofFn (n := cur.size / 2) fun j ↦
      cur.getD (2 * j.val) 0 + d * cur.getD (2 * j.val + 1) 0) = stepE from rfl,
    foldl_stepE L w _ (by rw [Array.size_ofFn])]
  congr 1
  funext b
  rw [ofFn_getD _ (cubeIdx_lt b)]

/-! ## The digits -/

theorem chain_eq {F : Type} [Field F] : ∀ (n : ℕ) (x : F),
    Spec.Membership.chain x n = List.ofFn fun k : Fin n ↦ QuotientSecurity.sq^[(k : ℕ)] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Spec.Membership.chain, chain_eq n, List.ofFn_succ]
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ, Function.iterate_succ_apply]
    rfl

theorem chain_drop_one {F : Type} [Field F] (n : ℕ) (x : F) :
    (Spec.Membership.chain x (n + 1)).drop 1 = List.ofFn fun k : Fin n ↦ QuotientSecurity.sq^[(k : ℕ) + 1] x := by
  rw [chain_eq, List.ofFn_succ, List.drop_one, List.tail_cons]
  rfl

/-- The digits from `w₁` on are the same at `x + 1` (`S(x + 1) = S(x)`). -/
theorem chain_drop_one_add_one (n : ℕ) (x : E) :
    (Spec.Membership.chain (x + 1) (n + 1)).drop 1 = (Spec.Membership.chain x (n + 1)).drop 1 := by
  show Spec.Membership.chain ((x + 1) * (x + 1) + (x + 1)) n = Spec.Membership.chain (x * x + x) n
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [show (x + 1) * (x + 1) + (x + 1) = x * x + x by linear_combination (x + 1) * two]

/-! ## The columns' polynomials -/

/-- **The polynomial of `2^h` novel-basis coefficients** of `K`, over `E`. -/
noncomputable def polyOf (h : ℕ) (c : Array K) : E[X] :=
  tablePoly fun b : Fin h → Bool ↦ ofK (c.getD (cubeIdx b) 0)

/-- **A polynomial at `z`**: its even half at `w₁(z) …` plus `z` times its odd half there. -/
theorem polyOf_eval (n : ℕ) (c : Array K) (z : E) :
    (polyOf (n + 1) c).eval z =
      novelEval c 0 2 ((Spec.Membership.chain z (n + 1)).drop 1) +
        z * novelEval c 1 2 ((Spec.Membership.chain z (n + 1)).drop 1) := by
  rw [polyOf, tablePoly_eval, Membership.Claims.digitsEval_cons, chain_drop_one, novelEval_eq, novelEval_eq]
  simp only [Membership.Claims.cubeIdx_cons, Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ,
    Bool.false_eq_true, ↓reduceIte, zero_add]

/-- **A polynomial at `z + 1`**: the same halves, `z + 1` times the odd one. -/
theorem polyOf_eval_add_one (n : ℕ) (c : Array K) (z : E) :
    (polyOf (n + 1) c).eval (z + 1) =
      novelEval c 0 2 ((Spec.Membership.chain z (n + 1)).drop 1) +
        (z + 1) * novelEval c 1 2 ((Spec.Membership.chain z (n + 1)).drop 1) := by
  rw [polyOf_eval, chain_drop_one_add_one]

/-- **The revealed values** `X, C, S` are `ũ(s)`, `ṽ(s + 1)`, `ũ(s + 1) + ṽ(s)` of the columns' polynomials. -/
theorem revealedAt_take (index : Index) {n : ℕ} (hv : index.vars = n + 2) (uC vC : Array K) (s : E) :
    (revealedAt index uC vC s).take 3 =
      [(polyOf (n + 1) uC).eval s, (polyOf (n + 1) vC).eval (s + 1),
        (polyOf (n + 1) uC).eval (s + 1) + (polyOf (n + 1) vC).eval s] := by
  rw [polyOf_eval_add_one, polyOf_eval_add_one, polyOf_eval, polyOf_eval]
  unfold revealedAt
  rw [hv, show n + 2 - 1 = n + 1 from rfl]
  rfl

/-- info: 'Membership.Zk.Compose.revealedAt_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealedAt_take

end Membership.Zk.Compose

end
