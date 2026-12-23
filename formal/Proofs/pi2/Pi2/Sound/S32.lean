module

public import Pi2.Sound.Good

/-!
# S32's chain: the sumcheck, then the identity

**`sumcheck_satAll`**: at challenges outside the bad sets, where the sumcheck's reduction accepted (`sumcheckTail`)
and π2's claims hold (`W`'s two, the setup's, `Q`'s), π2's relation with every public term holds. The setup's claim
is `σ(t)`, and the deployed tail solves exactly it (`sumcheckTail_eq_some_iff`), so the last round checks at the true
`σ(t)`; `W`'s two claims are `ĝ(r_1) = g_1 e(r_1)`, `ĝ(r_2) = g_2 e(r_2)` of the true fold values, so the last round's
running sum is `F̂` at the point (`last_good`); no round's challenge being bad, round `0`'s `Θ` is `F̂`'s sum over the
cube (`init_good`), which is `X v_0 + Y A(v)` at the true cells (`Pi2.Piop.s32_theta`); so `I(t) = 0`
(`Pi2.Piop.s32_identity`), and as for D8t the relation.
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier

local notation "sq" => QuotientSecurity.sq

/-! ## The rounds -/

theorem partialState_succ (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E) (i : ℕ) :
    partialState vars first msgs xs (i + 1) =
      roundStep vars i (partialState vars first msgs xs i) (msgOf msgs i) (xs.getD i 0) := by
  unfold partialState
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem partialState_take (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E) :
    ∀ i j, i ≤ j → partialState vars first (msgs.take j) (xs.take j) i = partialState vars first msgs xs i
  | 0, _, _ => rfl
  | i + 1, j, h => by
    rw [partialState_succ, partialState_succ, partialState_take vars first msgs xs i j (by omega)]
    have hm : msgOf (msgs.take j) i = msgOf msgs i := by
      unfold msgOf
      split
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
      · rfl
    have hx : (xs.take j).getD i 0 = xs.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    rw [hm, hx]

/-- **No bad challenge, a good end**: the start is good. -/
theorem init_good (f : (ℕ → E) → E) (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E)
    (hx : ∀ i < vars, ¬ (¬ Good f vars i (partialState vars first msgs xs i) ∧
      Good f vars (i + 1) (roundStep vars i (partialState vars first msgs xs i) (msgOf msgs i) (xs.getD i 0))))
    (hend : Good f vars vars (partialState vars first msgs xs vars)) :
    Good f vars 0 (partialState vars first msgs xs 0) := by
  have : ∀ k ≤ vars, Good f vars (vars - k) (partialState vars first msgs xs (vars - k)) := by
    intro k hk
    induction k with
    | zero => simpa using hend
    | succ k ih =>
      have hk' := ih (by omega)
      by_contra hbad
      have i_eq : vars - (k + 1) + 1 = vars - k := by omega
      refine hx (vars - (k + 1)) (by omega) ⟨hbad, ?_⟩
      rw [← partialState_succ, i_eq]
      exact hk'
  simpa using this vars le_rfl

/-! ## The claims at a point of `r` coordinates, then `t`'s digits -/

theorem witnessPoint_gen (rho : List E) (t : E) {m r : ℕ} (hr : r ≤ m) (hm : minLogStack ≤ m)
    (hrho : rho.length = r) :
    padded (rho ++ ((digits t m).toList.drop r).take (m - r)) (stackVars m).1 =
      (List.range m).map fun l ↦ if l < r then rho.getD l 0 else sq^[l] t := by
  unfold padded stackVars
  simp only [digits_eq, max_eq_left hm, List.toList_toArray]
  rw [digits_drop_take t hr]
  have hlen : (rho ++ (List.range (m - r)).map fun l ↦ sq^[r + l] t).length = m := by simp [hrho]; omega
  rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp [hrho]; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  by_cases hi : i < r
  · rw [List.getElem_append_left (by rw [hrho]; exact hi)]
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < rho.length by omega)]
  · rw [List.getElem_append_right (by rw [hrho]; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, hi, ite_false, hrho]
    congr 1
    omega

/-- **`W`'s claim at `ρ⃗`, then `t`'s digits**, is the true fold values' extension at `ρ⃗`. -/
theorem witness_claim_mle {n m r : ℕ} (hn : n = m) (hr : r ≤ m) (hm : minLogStack ≤ m) (W : Vector K (2 ^ n))
    (rho : List E) (hrho : rho.length = r) (t : E) :
    multilinearEval (W.toList.map ofK) (padded (rho ++ ((digits t m).toList.drop r).take (m - r)) (stackVars m).1) =
      mleAt r (foldValues m r (tableOf W.toList) t) (fun l ↦ rho.getD l 0) := by
  subst hn
  rw [witnessPoint_gen rho t hr hm hrho, multilinearEval_eq_mleAt W _ (by simp)]
  have hsplit := mleAt_split r (tableOf W.toList)
    (fun l ↦ ((List.range n).map fun l ↦ if l < r then rho.getD l 0 else sq^[l] t).getD l 0) (n - r)
  rw [show r + (n - r) = n by omega] at hsplit
  rw [hsplit]
  refine Eq.trans (mleAt_congr _ (fun k _ ↦ ?_) _) (mleAt_congr_x _ _ fun l hl ↦ ?_)
  · unfold foldValues
    refine mleAt_congr_x _ _ fun l hl ↦ ?_
    simp [List.getD_eq_getElem?_getD, show r + l < n by omega]
  · simp [List.getD_eq_getElem?_getD, show l < n by omega, hl]

theorem foldl_one_add (l : List E) :
    l.foldl (fun acc x ↦ acc * (1 + x)) 1 = ∏ i ∈ range l.length, (1 + l.getD i 0) := by
  have h : ∀ (a : E), l.foldl (fun acc x ↦ acc * (1 + x)) a = a * ∏ i ∈ range l.length, (1 + l.getD i 0) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a
      rw [List.foldl_cons, ih, List.length_cons, prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
  rw [h, one_mul]

/-- **A true cell**: the fold values' extension at `y(x)` is `w(t + ω_x)`. -/
theorem cell_eq {m r : ℕ} (hrow : r ≤ m) (hext : m ≤ extBasis) (A : ℕ → E) (t : E) {x : ℕ} (hx : x < 2 ^ r) :
    mleAt r (foldValues m r A t) (fun l ↦ at! (digits t m) l + omega (x >>> l)) = (mlePoly m A).eval (t + omega x) := by
  have hxe : x < 2 ^ extBasis := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (hrow.trans hext))
  have hsq : ∀ j, sq^[j] (t + omega x) = sq^[j] t + omega (x >>> j) := fun j ↦ by
    rw [QuotientSecurity.sq_iterate_add, sq_iterate_omega cantorOK j hxe]
  rw [eval_mlePoly]
  have hsplit := mleAt_split r A (fun l ↦ sq^[l] (t + omega x)) (m - r)
  rw [show r + (m - r) = m by omega] at hsplit
  rw [hsplit]
  refine Eq.trans (b := mleAt r (foldValues m r A t) fun l ↦ sq^[l] (t + omega x))
    (mleAt_congr_x _ _ fun l hl ↦ ?_) (mleAt_congr _ (fun k _ ↦ ?_) _)
  · rw [hsq, at!, digits_getD _ _ (by omega)]
  · unfold foldValues
    refine mleAt_congr_x _ _ fun l _ ↦ ?_
    have h0 : x >>> (r + l) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hsq, h0, omega_zero, add_zero]

end Pi2.Sound

/-- info: 'Pi2.Sound.init_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.init_good

/-- info: 'Pi2.Sound.witness_claim_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.witness_claim_mle

end
