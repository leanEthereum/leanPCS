module

public import Pi2.Piop.Multilinear
public import Pi2.Piop.Values
public import Base.QuotientSecurity.Tables
public import PcsUse
public import Common.FieldLaws

/-!
# A committed table as the polynomial the verifier reads

leanPCS's claim on words `W` (`2^m` of them) is their multilinear extension at the claim's point
(`multilinearEval`, `multilinearEval_eq_mleAt`: `mleAt m (tableOf W)`, the first coordinate the lowest bit). π2's
verifier reads `W` and the setup at points made of `t`'s digits `w_l = S^l(t)`, so they hold the polynomial
`mlePoly m A : x ↦ mle_m(A)(x, S(x), …, S^(m−1)(x))` (`eval_mlePoly`), of degree below `2^m`
(`natDegree_mlePoly_lt`); its values on `V_m` are in `K` (`eval_mlePoly_omega`: `valueAt`, what π2's circuit's
positions hold). `mleAt_eq_qsMle` reads the same extension in `QuotientSecurity`'s form, for `Q`'s slots.

D8t's claim on `W` (`witnessByValues`, its point `witnessPoint_eq`) is the fold at `ρ` of the true fold values
`foldValues` (`witness_claim_fold`), and fold values equal to the true ones give the row's cells `w(t + ω_x)`
(`valuesCells_eq`). The setup's claim is `σ(t)` (`setup_claim_eval`).
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop

local notation "sq" => QuotientSecurity.sq

/-! ## Tables and their polynomials -/

/-- A table's entries in `E`: word `k`, zero past the end. -/
def tableOf (words : List K) (k : ℕ) : E := ofK (words.getD k 0)

/-- **The polynomial of a table** as π2's verifier reads it: `x ↦ mle_m(A)(x, S(x), …, S^(m−1)(x))`. -/
noncomputable def mlePoly (m : ℕ) (A : ℕ → E) : E[X] :=
  ∑ k ∈ range (2 ^ m), C (A k) * ∏ l ∈ range m,
    (if k.testBit l then QuotientSecurity.digitPoly l else 1 + QuotientSecurity.digitPoly l)

/-- `mlePoly` at `x` is the multilinear extension at `x`'s digits. -/
theorem eval_mlePoly (m : ℕ) (A : ℕ → E) (x : E) :
    (mlePoly m A).eval x = mleAt m A (fun l ↦ sq^[l] x) := by
  unfold mlePoly mleAt eqW
  rw [eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_comm]
  congr 1
  refine prod_congr rfl fun l _ ↦ ?_
  split
  · exact QuotientSecurity.digitPoly_eval l x
  · rw [Polynomial.eval_add, Polynomial.eval_one, QuotientSecurity.digitPoly_eval]

theorem sum_two_pow_range (m : ℕ) : ∑ l ∈ range m, 2 ^ l + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

/-- **The table's polynomial has degree below `2^m`.** -/
theorem natDegree_mlePoly_lt (m : ℕ) (A : ℕ → E) : (mlePoly m A).natDegree < 2 ^ m := by
  have hterm : ∀ k, (C (A k) * ∏ l ∈ range m, (if k.testBit l then QuotientSecurity.digitPoly l
      else 1 + QuotientSecurity.digitPoly l) : E[X]).natDegree ≤ ∑ l ∈ range m, 2 ^ l := by
    intro k
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans (sum_le_sum fun l _ ↦ ?_))
    split
    · exact QuotientSecurity.natDegree_digitPoly_le l
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (QuotientSecurity.natDegree_digitPoly_le l))
  have := sum_two_pow_range m
  exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun k _ ↦ hterm k) (by omega)

/-- **A table's value at position `i`**, in `K`: `mle_m(words)` at `i`'s digits `ω_(i >> l)`. -/
def valueAt (m : ℕ) (words : List K) (i : ℕ) : K :=
  ∑ k ∈ range (2 ^ m), words.getD k 0 * ∏ l ∈ range m,
    (if k.testBit l then point (i >>> l) else 1 + point (i >>> l))

/-- `kE` is the algebra map. -/
theorem kE_eq_algebraMap (x : K) : kE x = algebraMap K E x := (algebraMap_apply_eq_ofK x).symm

/-- **On `V_m` a table's polynomial takes its values in `K`** (`valueAt`). -/
theorem eval_mlePoly_omega (m : ℕ) (words : List K) {i : ℕ} (hi : i < 2 ^ extBasis) :
    (mlePoly m (tableOf words)).eval (omega i) = kE (valueAt m words i) := by
  rw [eval_mlePoly, kE_eq_algebraMap]
  unfold mleAt eqW valueAt tableOf
  rw [map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_prod, mul_comm, ← algebraMap_apply_eq_ofK]
  congr 1
  refine prod_congr rfl fun l _ ↦ ?_
  dsimp only
  rw [sq_iterate_omega cantorOK l hi, omega, kE_eq_algebraMap]
  split
  · rfl
  · rw [map_add, map_one]

/-! ## leanPCS's claim as `mleAt` -/

theorem eqW_bitsToNat {m : ℕ} (z : ℕ → E) (x : Fin m → Bool) :
    eqW m z (LeanVM.Protocol.Whir.bitsToNat x) = ∏ b : Fin m, if x b then z b else 1 + z b := by
  unfold eqW
  rw [← Fin.prod_univ_eq_prod_range (fun l ↦ if (LeanVM.Protocol.Whir.bitsToNat x).testBit l then z l else 1 + z l)]
  refine prod_congr rfl fun b _ ↦ ?_
  rw [LeanVM.Protocol.Whir.testBit_bitsToNat]

/-- A sum over the cube is a sum over `range (2^m)`. -/
theorem sum_cube_eq_sum_range {m : ℕ} (f : ℕ → E) :
    ∑ x : Fin m → Bool, f (LeanVM.Protocol.Whir.bitsToNat x) = ∑ k ∈ range (2 ^ m), f k := by
  rw [← Fin.sum_univ_eq_sum_range f (2 ^ m)]
  exact Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv m) _ _ fun x ↦ by
    rw [LeanVM.Protocol.Whir.bitsEquiv_val]

/-- **leanPCS's claim value is `mleAt`** of the words' table, at the point's coordinates. -/
theorem multilinearEval_eq_mleAt {m : ℕ} (W : Vector K (2 ^ m)) (pt : List E) (hp : pt.length = m) :
    LeanVM.Protocol.Verifier.multilinearEval (W.toList.map ofK) pt =
      mleAt m (tableOf W.toList) (fun l ↦ pt.getD l 0) := by
  have hpt : pt = List.ofFn (fun i : Fin m ↦ pt.getD i 0) := by
    refine List.ext_getElem (by simp [hp]) fun i h1 h2 ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [hpt, PcsUse.multilinearEval_eq_mleK, LeanPcs.Zk.mleK_eq]
  rw [← hpt]
  unfold mleAt
  rw [← sum_cube_eq_sum_range (fun k ↦ eqW m (fun l ↦ pt.getD l 0) k * tableOf W.toList k)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [eqW_bitsToNat, mul_comm, algebraMap_apply_eq_ofK]
  unfold tableOf LeanPcs.ZkAlg.cubeEq
  congr 1

/-- `mleAt` is `QuotientSecurity.mle` of the table on the cube. -/
theorem mleAt_eq_qsMle (m : ℕ) (A : ℕ → E) (z : ℕ → E) :
    mleAt m A z = QuotientSecurity.mle (fun b : Fin m → Bool ↦ A (LeanVM.Protocol.Whir.bitsToNat b))
      (fun k : Fin m ↦ z k) := by
  unfold mleAt QuotientSecurity.mle
  rw [← sum_cube_eq_sum_range (fun k ↦ eqW m z k * A k)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [eqW_bitsToNat, mul_comm]

/-! ## D8t's claim on `W` -/

/-- **The true fold values** of a table at `t`: `g_k = mle_(m−r)(h ↦ A_(k + 2^r h))(S^r(t), …)`. -/
def foldValues (m r : ℕ) (A : ℕ → E) (t : E) (k : ℕ) : E :=
  mleAt (m - r) (fun h ↦ A (k + 2 ^ r * h)) (fun l ↦ sq^[r + l] t)

/-- The digits of `t` are `S^j(t)` for `j ≤ m`. -/
theorem digits_toList (t : E) (m : ℕ) : (digits t m).toList = (List.range (m + 1)).map fun j ↦ sq^[j] t := by
  rw [digits_eq]

/-- The first `r` entries of `ρ`'s powers are `ρ^(2^l)`, `l < r`. -/
theorem rhos_toList (rho : E) (r : ℕ) :
    (((List.range (r + 1)).map fun l ↦ rho ^ (2 ^ l)).toArray.take r).toList =
      (List.range r).map fun l ↦ rho ^ (2 ^ l) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  simp

/-- Of the digits `S^j(t)`, `j ≤ m`, the `m - r` from `r` on are `S^(r+l)(t)` for `l < m - r`. -/
theorem digits_drop_take (t : E) {m r : ℕ} (hr : r ≤ m) :
    List.take (m - r) (List.drop r ((List.range (m + 1)).map fun j ↦ sq^[j] t)) =
      (List.range (m - r)).map fun l ↦ sq^[r + l] t := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_map]

/-- **D8t's point on `W`**: `ρ^(2^l)` below `r`, then `t`'s digits. -/
theorem witnessPoint_eq (a : Array E) (rho t : E) {m r : ℕ} (hr : r ≤ m) (hm : minLogStack ≤ m) :
    (witnessByValues a rho (digits t m) r m).1 =
      (List.range m).map fun l ↦ if l < r then rho ^ (2 ^ l) else sq^[l] t := by
  unfold witnessByValues padded stackVars
  simp only [rhoSquares_eq, digits_eq, max_eq_left hm, List.toList_toArray]
  rw [rhos_toList, digits_drop_take t hr]
  have hlen : ((List.range r).map (fun l ↦ rho ^ (2 ^ l)) ++
      (List.range (m - r)).map fun l ↦ sq^[r + l] t).length = m := by simp; omega
  rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  by_cases hi : i < r
  · rw [List.getElem_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, hi, ite_false]
    congr 1
    omega

/-- **D8t's claim on `W` is the fold of the true fold values at `ρ`.** -/
theorem witness_claim_fold {m r : ℕ} (hr : r ≤ m) (hm : minLogStack ≤ m) (W : Vector K (2 ^ m)) (a : Array E)
    (rho t : E) :
    LeanVM.Protocol.Verifier.multilinearEval (W.toList.map ofK) (witnessByValues a rho (digits t m) r m).1 =
      foldAt r (foldValues m r (tableOf W.toList) t) rho := by
  rw [multilinearEval_eq_mleAt W _ (by rw [witnessPoint_eq a rho t hr hm]; simp), witnessPoint_eq a rho t hr hm]
  have hsplit := mleAt_split r (tableOf W.toList)
    (fun l ↦ ((List.range m).map fun l ↦ if l < r then rho ^ (2 ^ l) else sq^[l] t).getD l 0) (m - r)
  rw [show r + (m - r) = m by omega] at hsplit
  rw [hsplit, foldAt_eq_mleAt]
  have hlo : ∀ l < r, ((List.range m).map fun l ↦ if l < r then rho ^ (2 ^ l) else sq^[l] t).getD l 0 =
      rho ^ (2 ^ l) := fun l hl ↦ by
    simp [List.getD_eq_getElem?_getD, show l < m by omega, hl]
  rw [mleAt_congr_x r _ hlo]
  refine mleAt_congr r (fun k _ ↦ ?_) _
  unfold foldValues
  refine mleAt_congr_x _ _ fun l hl ↦ ?_
  simp [List.getD_eq_getElem?_getD, show r + l < m by omega]

/-- **The row's cells at the true fold values** are `w(t + ω_x)`. -/
theorem valuesCells_eq {c : Circuit} (hrow : c.logRow ≤ c.logN) (hext : c.logN ≤ extBasis) (A : ℕ → E)
    (head : Head) (a : Array E) (ha : ∀ k < 2 ^ c.logRow, at! a k = foldValues c.logN c.logRow A head.t k)
    {x : ℕ} (hx : x < 2 ^ c.logRow) :
    at! (valuesCells (VerifierSpec.of c) head a) x = (mlePoly c.logN A).eval (head.t + omega x) := by
  have hxe : x < 2 ^ extBasis := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (hrow.trans hext))
  have hsq : ∀ j, sq^[j] (head.t + omega x) = sq^[j] head.t + omega (x >>> j) := fun j ↦ by
    rw [QuotientSecurity.sq_iterate_add, sq_iterate_omega cantorOK j hxe]
  unfold valuesCells
  rw [show (VerifierSpec.of c).logN = c.logN from rfl, show (VerifierSpec.of c).logRow = c.logRow from rfl,
    foldCells_eq cantorOK _ _ _ hx, mleAt_congr _ ha, eval_mlePoly]
  have hsplit := mleAt_split c.logRow A (fun l ↦ sq^[l] (head.t + omega x)) (c.logN - c.logRow)
  rw [show c.logRow + (c.logN - c.logRow) = c.logN by omega] at hsplit
  rw [hsplit]
  refine Eq.trans (b := mleAt c.logRow (foldValues c.logN c.logRow A head.t) fun l ↦ sq^[l] (head.t + omega x))
    (mleAt_congr_x _ _ fun l hl ↦ ?_) (mleAt_congr _ (fun k _ ↦ ?_) _)
  · rw [hsq, at!, digits_getD _ _ (by omega)]
  · unfold foldValues
    refine mleAt_congr_x _ _ fun l _ ↦ ?_
    have h0 : x >>> (c.logRow + l) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hsq, h0, omega_zero, add_zero]

/-! ## The setup's claim -/

/-- **The setup's point**: `t`'s first `m` digits. -/
theorem setupPoint_eq (t : E) {m : ℕ} (hm : minLogStack ≤ m) :
    padded ((digits t m).toList.take m) (stackVars m).2.2 = (List.range m).map fun l ↦ sq^[l] t := by
  unfold padded stackVars
  simp only [digits_eq, max_eq_left hm, List.toList_toArray]
  have ht : List.take m ((List.range (m + 1)).map fun j ↦ sq^[j] t) = (List.range m).map fun l ↦ sq^[l] t := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  rw [ht]
  simp

/-- **The setup's claim is `σ(t)`.** -/
theorem setup_claim_eval {m : ℕ} (hm : minLogStack ≤ m) (S : Vector K (2 ^ m)) (t : E) :
    LeanVM.Protocol.Verifier.multilinearEval (S.toList.map ofK) (padded ((digits t m).toList.take m) (stackVars m).2.2)
      = (mlePoly m (tableOf S.toList)).eval t := by
  rw [setupPoint_eq t hm, multilinearEval_eq_mleAt S _ (by simp), eval_mlePoly]
  refine mleAt_congr_x _ _ fun l hl ↦ ?_
  simp [List.getD_eq_getElem?_getD, hl]

end Pi2.Sound

/-- info: 'Pi2.Sound.multilinearEval_eq_mleAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.multilinearEval_eq_mleAt

/-- info: 'Pi2.Sound.witness_claim_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.witness_claim_fold

/-- info: 'Pi2.Sound.valuesCells_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.valuesCells_eq

/-- info: 'Pi2.Sound.setup_claim_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.setup_claim_eval

/-- info: 'Pi2.Sound.eval_mlePoly_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.eval_mlePoly_omega

end
