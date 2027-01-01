module

public import LeanPcs.Zk.AlgFacts
public import LeanPcs.Zk.Invisible
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Prover.Mle
import LeanVM.Prover.WhirTables
import LeanPcs.WhirProver.WeightTable
import LeanVM.ToMathlib.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.WhirProver.Ntt
public import LeanPcs.Protocol.Compile.Prog

/-!
# The masks set the first round message

The first round polynomial of level `0` is `q(X) = (1 + X) T(X)`, `T(X)` the table's value at the
claim's point with its first lane coordinate replaced by `X` (the claim's point has `0` there):
its constant coefficient is the claimed value, and its coefficient of `X²` is `T(0) + T(1)`. That
coefficient, the second scalar the prover sends, is additive in the table (`firstMessage_add`).

For a table of zero data and masks, `T(0)` is the data's value, zero, and `T(1)` the masks' value
in the half `h = 1` of the lanes with first bit `1`, which hold masks only: at a point that hides
the data, masks give the coefficient any value (`exists_masks_firstMessage`).

* `getD_two_prodRound`: the coefficient of `X²` of a round polynomial `(X + X²) c` is `c`.
* `tableEval_one_lane`: the value of a table that lives on the half `h = 1` of one lane.
-/

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanPcs.ZkAlg LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (prodRound basisTableA stackTableA)
open Finset

/-! ## The first round message is additive -/

/-- The first round message's coefficient of `X²` is additive in the table. -/
theorem firstMessage_add {m : Nat} (point : List E) (a b : Vector K (2 ^ m)) :
    (prodRound (level0Fold point (addWords a b) [])).getD 2 0 =
      (prodRound (level0Fold point a [])).getD 2 0 +
        (prodRound (level0Fold point b [])).getD 2 0 :=
  prodRound_getD_plus _ (arrayPlus_stackTableA a b).2.2 2

/-! ## The coefficient of `X²` by claims -/

/-- **The coefficient of `X²` of a round polynomial that is `(X + X²) c` everywhere** is `c`. -/
theorem getD_two_prodRound (W g : Array E) (hs : W.size = g.size) (c : E)
    (h : ∀ X : E, dot (foldPairs X W.toList) (foldPairs X g.toList) = (X + X ^ 2) * c) :
    (prodRound (W, g)).getD 2 0 = c := by
  have hpoly : ∀ X : E, polyEval (prodRound (W, g)) X = (X + X ^ 2) * c := fun X ↦ by
    rw [← h X, LeanVM.Prover.polyEval_prodRound,
      dot_eq_sum _ _ (by rw [length_foldPairs, length_foldPairs, Array.length_toList,
        Array.length_toList, hs]), length_foldPairs, Array.length_toList]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' : u < W.size / 2 := mem_range.mp hu
    rw [getD_foldPairs X _ u (by rw [Array.length_toList]; omega),
      getD_foldPairs X _ u (by rw [Array.length_toList, ← hs]; omega)]
    simp only [LeanVM.Prover.getD_toList]
    ring
  obtain ⟨a, b, d, habc⟩ := List.length_eq_three.mp (LeanVM.Prover.length_prodRound (W, g))
  rw [habc] at hpoly ⊢
  have h0 := hpoly 0
  have h1 := hpoly 1
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_one
  have ht := hpoly t
  rw [polyEval_three] at h0 h1 ht
  have ha : a = 0 := by simpa using h0
  subst ha
  have hbd : b = d := by
    linear_combination h1 + (c - d) * two_eq_zero_E
  subst hbd
  have hc2 : (b - c) * (t * (1 + t)) = 0 := by
    linear_combination ht
  have h1t : (1 + t) ≠ 0 := fun h' ↦ ht1 (by linear_combination h' - two_eq_zero_E)
  have := (mul_eq_zero.mp hc2).resolve_right (mul_ne_zero ht0 h1t)
  simpa [sub_eq_zero] using this

/-- **The first round's sum, by claims.** With the first lane coordinate fixed at `X`, the weight
table against the table of the words is, claim by claim, `eq` of the point's first lane coordinate
and `X` times the extension of the words at the point with that coordinate replaced by `X`. -/
theorem dot_foldPairs_weight₀ {n : ℕ} (hn : 6 ≤ n) (scales : List E) (ws : List (Fin n → E))
    (Δ : Vector K (2 ^ n)) (X : E) :
    dot (foldPairs X (weight₀ scales ws)) (foldPairs X (stack₀ Δ)) =
      dot scales (ws.map fun w ↦ (1 + (whirPt w).getD 0 0 + X) *
        multilinearEval (stack₀ Δ) (X :: (whirPt w).drop 1)) := by
  have hW : (weight₀ scales ws).length = 2 ^ ([X].length + (n - 1)) := by
    rw [weight₀, basisTable, length_tableOf]; congr 1; show n = 1 + (n - 1); omega
  have hg : (stack₀ Δ).length = 2 ^ ([X].length + (n - 1)) := by
    rw [stack₀, length_stackTable]; congr 1; show n = 1 + (n - 1); omega
  have hlen : ∀ x, ([X] ++ boolPoint (n - 1) x).length = n := fun x ↦ by
    rw [List.length_append, length_boolPoint]; show 1 + (n - 1) = n; omega
  rw [show foldPairs X (weight₀ scales ws) = foldAll (weight₀ scales ws) [X] from rfl,
    show foldPairs X (stack₀ Δ) = foldAll (stack₀ Δ) [X] from rfl,
    dot_eq_sum _ _ (by rw [length_foldAll [X] _ (n - 1) hW, length_foldAll [X] _ (n - 1) hg]),
    length_foldAll [X] _ (n - 1) hW]
  have hml : ∀ cl ∈ claimsOf ws, IsMultilinearFn n cl.1 := fun cl hcl ↦ by
    obtain ⟨w, -, hw⟩ := mem_claimsOf hcl
    rw [hw]
    simpa using isMultilinearFn_eqEval (List.ofFn w)
  have hterm : ∀ x ∈ range (2 ^ (n - 1)),
      (foldAll (weight₀ scales ws) [X]).getD x 0 * (foldAll (stack₀ Δ) [X]).getD x 0 =
        dot scales ((claimsOf ws).map fun cl ↦
          cl.1 (([X] ++ boolPoint (n - 1) x).drop laneBits ++
            ([X] ++ boolPoint (n - 1) x).take laneBits)) *
          (foldAll (stack₀ Δ) [X]).getD x 0 := fun x hx ↦ by
    rw [getD_foldAll_eq _ [X] (n - 1) x hW (mem_range.mp hx), weight₀,
      multilinearEval_basisTable (by simpa [laneBits] using hn) _ _ hml _ (hlen x)]
    rfl
  rw [sum_congr rfl hterm, sum_dot_map, claimsOf, List.map_map]
  refine congrArg (dot scales) (List.map_congr_left fun w _ ↦ ?_)
  show ∑ x ∈ range (2 ^ (n - 1)), eqEval (List.ofFn w)
      (([X] ++ boolPoint (n - 1) x).drop laneBits ++ ([X] ++ boolPoint (n - 1) x).take laneBits) *
      (foldAll (stack₀ Δ) [X]).getD x 0 = _
  have hwl : (whirPt w).length = n := length_whirPt w
  have hsplit : ∀ x ∈ range (2 ^ (n - 1)),
      eqEval (List.ofFn w) (([X] ++ boolPoint (n - 1) x).drop laneBits ++
          ([X] ++ boolPoint (n - 1) x).take laneBits) *
        (foldAll (stack₀ Δ) [X]).getD x 0 =
      eqEval ((whirPt w).take 1) [X] *
        (eqEval ((whirPt w).drop 1) (boolPoint (n - 1) x) *
          (foldAll (stack₀ Δ) [X]).getD x 0) := fun x _ ↦ by
    rw [← rot_whirPt hn w, eqEval_rotate _ _ _ (hwl.trans (hlen x).symm),
      ← List.take_append_drop 1 (whirPt w),
      eqEval_append _ _ _ _ (by rw [List.length_take, hwl]; show min 1 n = 1; omega),
      List.take_append_drop]
    ring
  have htake : (whirPt w).take 1 = [(whirPt w).getD 0 0] := by
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_length_pos (l := whirPt w) (by rw [hwl]; omega)
    rw [hal]
    rfl
  rw [sum_congr rfl hsplit, ← mul_sum,
    sum_eq_multilinearEval _ _ (n - 1) (length_foldAll [X] _ (n - 1) hg)
      (by rw [List.length_drop, hwl]), ← me_append]
  show eqEval ((whirPt w).take 1) [X] * multilinearEval (stack₀ Δ) (X :: (whirPt w).drop 1) = _
  rw [htake, eqEval_cons, eqEval_nil_left, mul_one]

variable {e : ℕ}

/-! ## A point with its first lane coordinate replaced -/

/-- A point with its first lane coordinate replaced keeps its other coordinates. -/
theorem linePoint_one_of_ne (X : E) (w : Fin (e + 7) → E) (k : Fin (e + 7)) (hk : k.val ≠ e + 1) :
    linePoint (fun _ ↦ X) w 1 k = w k := by
  unfold linePoint
  split_ifs with h
  · omega
  · rfl

/-- The first lane coordinate of a point with that coordinate replaced by `X`. -/
theorem linePoint_one_laneC (X : E) (w : Fin (e + 7) → E) :
    linePoint (fun _ ↦ X) w 1 (laneC 0) = X := by
  unfold linePoint
  split_ifs with h
  · rfl
  · have hv : (laneC (e := e) 0).val = e + 1 := rfl
    omega

/-- `eq` at a lane of a point with its first lane coordinate replaced by `X`. -/
theorem cubeEq_linePoint_one (X : E) (w : Fin (e + 7) → E) (a : Bool) (v : Fin 5 → Bool) :
    cubeEq (fun b ↦ linePoint (fun _ ↦ X) w 1 (laneC b)) (Fin.cons a v) =
      eqb X a * cubeEq (αB fun b ↦ w (laneC b)) v := by
  have hB : αB (fun b ↦ linePoint (fun _ ↦ X) w 1 (laneC b)) = αB fun b ↦ w (laneC b) :=
    funext fun b ↦ linePoint_one_of_ne X w (laneC b.succ)
      (by show e + 1 + (b.val + 1) ≠ e + 1; omega)
  rw [cubeEq_cons, hB, linePoint_one_laneC]

/-! ## A table on one lane -/

/-- **The value of a table that lives on the half `h = 1` of the lane `u₁`**, `A` there. -/
theorem tableEval_one_lane (t : Vector K (2 ^ (e + 7))) (A : (Fin e → Bool) → K)
    (u₁ : Fin 6 → Bool) (hcell : ∀ x h u, cell t x h u = if h = true ∧ u = u₁ then A x else 0)
    (w : Fin (e + 7) → E) :
    tableEval t w = w hC * (cubeEq (fun b ↦ w (laneC b)) u₁ * mleK A (fun b ↦ w (lo b))) := by
  have hfalse : ∀ u, (fun x ↦ cell t x false u) = fun _ ↦ 0 := fun u ↦ funext fun x ↦ by
    rw [hcell]; simp
  have h₁ : (fun x ↦ cell t x true u₁) = A := funext fun x ↦ by rw [hcell]; simp
  have hrest : ∀ u, u ≠ u₁ → (fun x ↦ cell t x true u) = fun _ ↦ 0 := fun u hu' ↦
    funext fun x ↦ by rw [hcell]; simp [hu']
  rw [eval_cells', sum_bool]
  simp only [hfalse, mleK_zero, mul_zero, Finset.sum_const_zero, zero_add, eqb_true]
  refine congrArg (w hC * ·) ?_
  rw [Finset.sum_eq_single u₁ (fun u _ hu' ↦ by simp only [hrest u hu', mleK_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), h₁]

/-! ## The masks -/

/-- A lane at which `eq` of a point is not zero: a bit is set where the coordinate is not zero. -/
theorem exists_cubeEq_ne_zero (ρ : Fin 5 → E) : ∃ v : Fin 5 → Bool, cubeEq ρ v ≠ 0 :=
  ⟨fun b ↦ decide (ρ b ≠ 0), Finset.prod_ne_zero_iff.mpr fun b _ ↦ by
    by_cases h : ρ b = 0 <;> simp [h]⟩

/-- **Masks set the first round message's coefficient of `X²`**, for data of `2^(e+5)` words at a
point that hides the data: masks `A` on the half `h = 1` of a lane with first bit `1`. -/
theorem exists_masks_firstCoeff (p : Vector E (e + 5)) (hp : hides p = true) (c : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (prodRound (level0Fold (point p).toList (table (Vector.replicate _ 0) ρ) [])).getD 2 0 =
        c := by
  obtain ⟨v, hD⟩ := exists_cubeEq_ne_zero (pB (dataFn p))
  generalize hDdef : cubeEq (pB (dataFn p)) v = D at hD
  obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK p hp
  obtain ⟨A, hA⟩ := mleK_surjective_of_two (pLo (dataFn p)) hb h₁ h₂ (c / D)
  have hA' : mleK A (pLo (dataFn p)) = c / D := hA
  set u₁ : Fin 6 → Bool := Fin.cons true v with hu₁
  obtain ⟨ρ, -, hρ⟩ := exists_masks (e := e) fun x h u ↦ if h = true ∧ u = u₁ then A x else 0
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x h u =
      if h = true ∧ u = u₁ then A x else 0 := fun x h u ↦ by
    rw [cell_table]
    by_cases h1 : h = true ∧ u 0 = false
    · have hne : u ≠ u₁ := fun he ↦ by
        have := congrFun he 0
        simp [hu₁, h1.2] at this
      simp only [h1, and_self, ↓reduceIte, hne, and_false]
      exact dcell_replicate_zero x _
    · simp only [h1, ↓reduceIte]
      exact hρ x h u h1
  have hn : 6 ≤ e + 7 := by omega
  set t := table (Vector.replicate (2 ^ (e + 5)) 0) ρ with ht
  refine ⟨ρ, ?_⟩
  rw [toList_point]
  show (prodRound (basisTableA (e + 7) [1] [.ood (List.ofFn (pointFn p)) 0],
    stackTableA (e + 7) t.toArray)).getD 2 0 = c
  refine getD_two_prodRound _ _ ?_ c fun X ↦ ?_
  · rw [← Array.length_toList, ← Array.length_toList, toList_basisTableA_ood,
      toList_stackTableA_toArray, weight₀, basisTable, length_tableOf, stack₀, length_stackTable]
  · rw [toList_basisTableA_ood, toList_stackTableA_toArray, dot_foldPairs_weight₀ hn]
    have h0 : (whirPt (pointFn p)).getD 0 0 = 0 := (whirPt_getD hn (pointFn p) 0).trans
      ((congrArg (pointFn p) (Fin.ext (show e + 7 - 6 + 0 = e + 1 + 0 by omega))).trans
        (pointFn_laneC_zero p))
    have hline : multilinearEval (stack₀ t) (X :: (whirPt (pointFn p)).drop 1) =
        tableEval t (linePoint (fun _ ↦ X) (pointFn p) 1) := by
      rw [eval_eq_multilinearEval_stack hn, whirPt_linePoint hn _ (pointFn p) (by norm_num : 1 ≤ 6)]
      rfl
    have hlo : (fun b ↦ linePoint (fun _ ↦ X) (pointFn p) 1 (lo b)) = pLo (dataFn p) :=
      funext fun b ↦ (linePoint_one_of_ne X (pointFn p) (lo b)
        (by have := b.isLt; show b.val ≠ e + 1; omega)).trans (pointFn_lo p b)
    have hB : (αB fun b ↦ pointFn p (laneC b)) = pB (dataFn p) :=
      funext fun b ↦ pointFn_laneC_succ p b
    simp only [List.map_cons, List.map_nil, dot_cons, dot_nil_left, add_zero, one_mul, h0,
      hline]
    rw [tableEval_one_lane t A u₁ hcell, linePoint_one_of_ne X (pointFn p) hC
      (by show e ≠ e + 1; omega), pointFn_hC, hu₁, cubeEq_linePoint_one, hB, hDdef, hlo, hA',
      eqb_true]
    field_simp

/-- **Masks set the first round message**: at a point that hides the data, every `c` is the
coefficient of `X²` of the first round polynomial of level `0` of the table of zero data and some
masks. -/
theorem exists_masks_firstMessage {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (p : Vector E n) (hp : Zk.hides p = true) (c : E) :
    ∃ masks : Vector K (2 ^ (n + 2)),
      (prodRound (level0Fold (Zk.point p).toList (Zk.table (Vector.replicate _ 0) masks)
        [])).getD 2 0 = c := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
    have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
  exact exists_masks_firstCoeff p hp c

end LeanPcs.Zk

end
