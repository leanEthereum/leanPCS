module

public import Pi2.Piop.Constants
public import Pi2.Piop.FormulaPoly
public import Pi2.Piop.Fraction
public import Pi2.Piop.Groups
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The pushes as a polynomial

`docs/recursion.md` §2, §6: `P_v = w + Σ_p I_p (E_p + w)` (`κ` empty), `I_p` the pair's indicator (`indPoly`), `E_p` its
formula on the row's cells, the cell `c` of position `x` being `w(x + ω_(c ⊕ role))` (`pushPoly`). Its degree is at most
`3N − 3` (`natDegree_pushPoly_le`). **On the positions** it is the push of the copy argument (`pushPoly_eval_inPair`,
`pushPoly_eval_free`): the pair's formula on the position's row, or the position's own value. **At `t`** it is the
verifier's: `P_v(t) = v_0 + w_m(t) · A/B` with `A/B` the pushes' fraction `reduce` computes from the row's cells
(`pushPoly_eval_values`, D8t's grouping).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

local notation "sq" => QuotientSecurity.sq

variable (c : Circuit)

/-- Pair `i` of the circuit. -/
def pairAt (i : Nat) : Pair := c.pairs.getD i default

/-- Pair `i`'s formula. -/
def formulaAt (i : Nat) : Formula := c.formulas.getD (pairAt c i).formula default

/-- **Pair `i`'s indicator.** -/
noncomputable def indOf (i : Nat) : E[X] :=
  indPoly c.logN c.logRow (pairAt c i).logRows (pairAt c i).firstRow (pairAt c i).role

/-- The cell `c'` of a position `x` of pair role `k`: `w(x + ω_(c' ⊕ k))`. -/
noncomputable def cellPoly (wP : E[X]) (k c' : Nat) : E[X] := wP.comp (X + C (omega (c' ^^^ k)))

/-- **Pair `i`'s formula as a polynomial** `E_p`. -/
noncomputable def exprPoly (wP : E[X]) (gammas : Nat → E) (i : Nat) : E[X] :=
  formulaX (formulaAt c i) (cellPoly wP (pairAt c i).role) gammas

/-- **The pushes** `P_v = w + Σ_p I_p (E_p + w)`. -/
noncomputable def pushPoly (wP : E[X]) (gammas : Nat → E) : E[X] :=
  wP + ∑ i ∈ Finset.range c.pairs.size, indOf c i * (exprPoly c wP gammas i + wP)

/-- **The circuit's pairs are shaped** as `Circuit::validate` asks (aligned, inside, roles in the row). -/
def PairsShaped : Prop := ∀ i < c.pairs.size,
  PairShape c.logN c.logRow (pairAt c i).logRows (pairAt c i).firstRow (pairAt c i).role

/-- Position `j` is pair `i`'s. -/
def InPairAt (i j : Nat) : Prop :=
  InPair c.logRow (pairAt c i).logRows (pairAt c i).firstRow (pairAt c i).role j

instance (i j : Nat) : Decidable (InPairAt c i j) := inferInstanceAs (Decidable (InPair ..))

/-- In bounds, `pairAt` is the circuit's pair `i`. -/
theorem pairAt_eq {i : Nat} (hi : i < c.pairs.size) : pairAt c i = c.pairs[i] := by
  rw [pairAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-- A pair's formula polynomial at `x` is the formula on `w` at the row's cells. -/
theorem eval_exprPoly (wP : E[X]) (gammas : Nat → E) (i : Nat) (x : E) :
    (exprPoly c wP gammas i).eval x =
      (formulaAt c i).eval (fun c' ↦ wP.eval (x + omega (c' ^^^ (pairAt c i).role))) gammas := by
  rw [exprPoly, eval_formulaX]
  simp [cellPoly, eval_comp]

/-! ## The degree -/

/-- `P_v` has degree at most `3N − 3`. -/
theorem natDegree_pushPoly_le (hs : PairsShaped c) {wP : E[X]} (hw : wP.natDegree < 2 ^ c.logN) (gammas : Nat → E) :
    (pushPoly c wP gammas).natDegree + 3 ≤ 3 * 2 ^ c.logN := by
  set N := 2 ^ c.logN
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hcell : ∀ k c', (cellPoly wP k c').natDegree ≤ N - 1 := fun k c' ↦ by
    rw [cellPoly, natDegree_comp]
    have : (X + C (omega (c' ^^^ k)) : E[X]).natDegree = 1 := natDegree_X_add_C _
    rw [this, mul_one]; omega
  have hterm : ∀ i ∈ Finset.range c.pairs.size,
      (indOf c i * (exprPoly c wP gammas i + wP)).natDegree ≤ 3 * N - 3 := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have h1 := natDegree_indPoly_le (hs i hi')
    have h2 : (exprPoly c wP gammas i).natDegree ≤ 2 * (N - 1) :=
      natDegree_formulaX_le _ (fun c' ↦ hcell _ c') gammas
    have h3 : (exprPoly c wP gammas i + wP).natDegree ≤ 2 * (N - 1) :=
      natDegree_add_le_of_degree_le h2 (by omega)
    refine (natDegree_mul_le_of_le h1 h3).trans ?_
    have : 2 ^ (pairAt c i).logRows ≥ 1 := Nat.one_le_two_pow
    omega
  have hsum := Polynomial.natDegree_sum_le_of_forall_le (Finset.range c.pairs.size) _ hterm
  have := natDegree_add_le_of_degree_le (show wP.natDegree ≤ 3 * N - 3 by omega) hsum
  unfold pushPoly
  omega

/-! ## On the positions -/

section Positions

variable (h : CantorOK) (hm : c.logN ≤ extBasis) (hs : PairsShaped c) (wP : E[X]) (gammas : Nat → E)
include h hs

theorem indOf_eval_omega {i j : Nat} (hi : i < c.pairs.size) (hj : j < 2 ^ c.logN) :
    (indOf c i).eval (omega j) = if InPairAt c i j then 1 else 0 :=
  indPoly_eval_omega h (hs i hi) hj

/-- **A position of pair `i`** (and of no other) pushes pair `i`'s formula on its row. -/
theorem pushPoly_eval_inPair {i j : Nat} (hi : i < c.pairs.size) (hj : j < 2 ^ c.logN) (hin : InPairAt c i j)
    (hone : ∀ i' < c.pairs.size, InPairAt c i' j → i' = i) :
    (pushPoly c wP gammas).eval (omega j) = (exprPoly c wP gammas i).eval (omega j) := by
  unfold pushPoly
  rw [eval_add, eval_finsetSum, Finset.sum_eq_single i]
  · rw [eval_mul, indOf_eval_omega c h hs hi hj, ite_eq_left hin, one_mul, eval_add]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    linear_combination (wP.eval (omega j)) * h2
  · intro i' hi' hne
    rw [eval_mul, indOf_eval_omega c h hs (Finset.mem_range.mp hi') hj,
      ite_eq_right (fun h' ↦ hne (hone i' (Finset.mem_range.mp hi') h')), zero_mul]
  · intro hn; exact absurd (Finset.mem_range.mpr hi) hn

/-- **A position of no pair** forwards its own value. -/
theorem pushPoly_eval_free {j : Nat} (hj : j < 2 ^ c.logN) (hno : ∀ i < c.pairs.size, ¬ InPairAt c i j) :
    (pushPoly c wP gammas).eval (omega j) = wP.eval (omega j) := by
  unfold pushPoly
  rw [eval_add, eval_finsetSum, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [eval_mul, indOf_eval_omega c h hs (Finset.mem_range.mp hi) hj, ite_eq_right (hno i (Finset.mem_range.mp hi)),
    zero_mul]

end Positions

/-! ## At `t` -/

theorem foldl_max_logRows_ge : ∀ (l : List SpecPair) (b : Nat), b ≤ l.foldl (fun acc p ↦ max acc p.logRows) b
  | [], _ => le_refl _
  | p :: l, b => (le_max_left b p.logRows).trans (foldl_max_logRows_ge l _)

theorem mem_le_foldl_max_logRows : ∀ (l : List SpecPair) (b : Nat), ∀ p ∈ l,
    p.logRows ≤ l.foldl (fun acc p ↦ max acc p.logRows) b
  | [], _, _, hp => absurd hp (List.not_mem_nil)
  | q :: l, b, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (le_max_right b p.logRows).trans (foldl_max_logRows_ge l _)
    · exact mem_le_foldl_max_logRows l _ p hp

/-- Every pair's block size is at most the largest (`max_log_rows`). -/
theorem logRows_le_maxLogRows {i : Nat} (hi : i < c.pairs.size) :
    c.pairs[i].logRows ≤ (VerifierSpec.of c).maxLogRows := by
  unfold VerifierSpec.maxLogRows
  rw [← Array.foldl_toList]
  have hsz : i < (VerifierSpec.of c).pairs.size := by rw [specOf_pairs, Array.size_map]; exact hi
  have := mem_le_foldl_max_logRows (VerifierSpec.of c).pairs.toList 0 _
    (Array.getElem_mem_toList (xs := (VerifierSpec.of c).pairs) hsz)
  rw [← specPair_logRows c hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  exact this

/-- The verifier's denominator of pair `i` at `t`: `Ẑ_s(t) + z_p` (`d_p`). -/
def pairDen (t : E) (i : Nat) : E :=
  let sp := (VerifierSpec.of c).pairs.getD i default
  at! (blockVanishing (VerifierSpec.of c) t) sp.logRows + kE sp.z

/-- **`P_v` at `t`** through the indicators' values `w_m(t) / d_p`. -/
theorem pushPoly_eval_t (h : CantorOK) (hm : c.logN ≤ extBasis) (hs : PairsShaped c) (wP : E[X])
    (gammas : Nat → E) (t : E) (hd : ∀ i < c.pairs.size, pairDen c t i ≠ 0) :
    (pushPoly c wP gammas).eval t = wP.eval t + ∑ i ∈ Finset.range c.pairs.size,
      sq^[c.logN] t / pairDen c t i * ((exprPoly c wP gammas i).eval t + wP.eval t) := by
  unfold pushPoly
  rw [eval_add, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hsh := hs i hi'
  rw [pairAt_eq c hi'] at hsh
  obtain ⟨-, -, hI⟩ := pairIndicator h c hm hi' hsh (logRows_le_maxLogRows c hi')
  have hI' := hI t
  rw [eval_mul, eval_add]
  congr 1
  rw [eq_div_iff (hd i hi')]
  unfold indOf
  rw [pairAt_eq c hi']
  exact hI'

end Pi2.Piop

end
