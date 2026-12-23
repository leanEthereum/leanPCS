-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P): the simulator's linear solves, explicit.
import V5zCore.Hiding
import LeanVM.Prover.Mle

/-!
# The simulator's linear solves, explicit

The simulator (`ZK5End.Defs`) needs, for a `K`-linear map `f : K^N → E` (a layout's data or mask coordinates to the
table's value at a point), some `x` with `f x = v`, whenever there is one. It must not be a free choice: a choice
among all solutions could be the witness. Here the solution is **explicit and unique by construction**:

* **The greedy basis** (`greedy w`, `w i = f (e_i)` the coordinates' weights): scan `i = 0, 1, …, N − 1`, keep `i`
  when `w i` is outside the span of the weights kept so far. It is `K`-independent (`greedy_linearIndepOn`), spans
  the weights' span (`greedy_span`), and has at most `3 = [E : K]` indices (`card_greedy_le`): `N` membership tests
  in a span of at most three vectors of `K³`.
* **The solve** (`solveK w v`): `v`'s coordinates in that basis on its indices, zero elsewhere (zero if `v` is not
  in the span). `sum_solveK`: `Σ_i x_i w_i = v` for `v` in the span; `solveK_unique`: it is **the only** `x`
  supported on the greedy indices with that sum, so its value is a function of `(w, v)` alone, pinned down whatever
  `LinearIndependent.repr` unfolds to.
* **`solveLin f v`** (`solveK` on `f`'s weights): `f (solveLin f v) = v` whenever some `x` has `f x = v`
  (`solveLin_spec`).
* **`tabEvalLin n pt`**: `t ↦ tableEval t.toArray pt` (mumbai's `mleK`) is `K`-linear on `Table n` at every point
  list `pt` (`multilinearEval`'s folds are linear: `foldPairs_add`, `foldPairs_smul`).
-/

namespace V5z.Solve

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier PcsQuotient V5zCore
open Submodule

noncomputable section

/-! ## `tableEval` is `K`-linear in the table -/

theorem foldPairs_add (r : E) : ∀ a b : List E,
    foldPairs r (List.zipWith (· + ·) a b) = List.zipWith (· + ·) (foldPairs r a) (foldPairs r b)
  | x :: y :: a, x' :: y' :: b => by
      simp only [List.zipWith_cons_cons, foldPairs, foldPairs_add r a b, List.cons.injEq, and_true]
      ring
  | [], _ => rfl
  | [_], [] => rfl
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => rfl

theorem foldPairs_smul (r c : E) : ∀ a : List E, foldPairs r (a.map (c * ·)) = (foldPairs r a).map (c * ·)
  | x :: y :: a => by
      simp only [List.map_cons, foldPairs, foldPairs_smul r c a, List.cons.injEq, and_true]
      ring
  | [] => rfl
  | [_] => rfl

theorem length_foldPairs' (r : E) : ∀ a : List E, (foldPairs r a).length = a.length / 2
  | _ :: _ :: a => by
      simp only [foldPairs, List.length_cons, length_foldPairs' r a]
      omega
  | [] => rfl
  | [x] => by rw [show foldPairs r [x] = [] from rfl]; simp

theorem foldl_add (pt : List E) : ∀ a b : List E,
    pt.foldl (fun cur r ↦ foldPairs r cur) (List.zipWith (· + ·) a b) =
      List.zipWith (· + ·) (pt.foldl (fun cur r ↦ foldPairs r cur) a) (pt.foldl (fun cur r ↦ foldPairs r cur) b) := by
  induction pt with
  | nil => intro a b; rfl
  | cons r pt ih => intro a b; simp only [List.foldl_cons]; rw [foldPairs_add, ih]

theorem foldl_smul (pt : List E) (c : E) : ∀ a : List E,
    pt.foldl (fun cur r ↦ foldPairs r cur) (a.map (c * ·)) = (pt.foldl (fun cur r ↦ foldPairs r cur) a).map (c * ·) := by
  induction pt with
  | nil => intro a; rfl
  | cons r pt ih => intro a; simp only [List.foldl_cons]; rw [foldPairs_smul, ih]

theorem length_foldl (pt : List E) : ∀ a b : List E, a.length = b.length →
    (pt.foldl (fun cur r ↦ foldPairs r cur) a).length = (pt.foldl (fun cur r ↦ foldPairs r cur) b).length := by
  induction pt with
  | nil => intro a b h; exact h
  | cons r pt ih =>
    intro a b h
    simp only [List.foldl_cons]
    exact ih _ _ (by rw [length_foldPairs', length_foldPairs', h])

theorem headD_zipWith_add : ∀ a b : List E, a.length = b.length →
    (List.zipWith (· + ·) a b).headD 0 = a.headD 0 + b.headD 0
  | [], [], _ => by simp
  | _ :: _, _ :: _, _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem headD_map_mul (c : E) : ∀ a : List E, (a.map (c * ·)).headD 0 = c * a.headD 0
  | [] => by simp
  | _ :: _ => rfl

theorem multilinearEval_add (a b pt : List E) (h : a.length = b.length) :
    multilinearEval (List.zipWith (· + ·) a b) pt = multilinearEval a pt + multilinearEval b pt := by
  unfold multilinearEval
  rw [foldl_add, headD_zipWith_add _ _ (length_foldl pt a b h)]

theorem multilinearEval_smul (c : E) (a pt : List E) :
    multilinearEval (a.map (c * ·)) pt = c * multilinearEval a pt := by
  unfold multilinearEval
  rw [foldl_smul, headD_map_mul]

theorem tableEval_toArray {n : ℕ} (t : Table n) (pt : List E) :
    tableEval t.toArray pt = multilinearEval ((List.ofFn t).map ofK) pt := by
  rw [tableEval, LeanVM.Prover.mleK_eq, Table.toArray, Array.toList_ofFn]

theorem tableEval_add {n : ℕ} (t t' : Table n) (pt : List E) :
    tableEval (t + t').toArray pt = tableEval t.toArray pt + tableEval t'.toArray pt := by
  rw [tableEval_toArray, tableEval_toArray, tableEval_toArray]
  have h : (List.ofFn (t + t')).map ofK = List.zipWith (· + ·) ((List.ofFn t).map ofK) ((List.ofFn t').map ofK) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zipWith, Pi.add_apply]
    exact map_add (algebraMap K E) _ _
  rw [h, multilinearEval_add _ _ _ (by simp)]

theorem tableEval_smul {n : ℕ} (c : K) (t : Table n) (pt : List E) :
    tableEval (c • t).toArray pt = algebraMap K E c * tableEval t.toArray pt := by
  rw [tableEval_toArray, tableEval_toArray]
  have h : (List.ofFn (c • t)).map ofK = ((List.ofFn t).map ofK).map (algebraMap K E c * ·) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, Pi.smul_apply, smul_eq_mul]
    exact map_mul (algebraMap K E) _ _
  rw [h, multilinearEval_smul]

/-- **A table's value at a point list, as a `K`-linear map** (`tableEval t.toArray pt`, at every `pt`). -/
def tabEvalLin (n : ℕ) (pt : List E) : Table n →ₗ[K] E where
  toFun t := tableEval t.toArray pt
  map_add' t t' := tableEval_add t t' pt
  map_smul' c t := by
    rw [tableEval_smul, Algebra.smul_def]
    rfl

@[simp] theorem tabEvalLin_apply {n : ℕ} (pt : List E) (t : Table n) : tabEvalLin n pt t = tableEval t.toArray pt :=
  rfl

/-! ## The greedy basis -/

variable {N : ℕ}

open Classical in
/-- One step of the scan: keep `i` if `w i` is outside the span of the kept weights. -/
def greedyStep (w : Fin N → E) (S : Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  if w i ∈ span K (w '' ↑S) then S else insert i S

/-- **The greedy basis** of the weights `w`: the scan of `0, 1, …, N − 1`. -/
def greedy (w : Fin N → E) : Finset (Fin N) := (List.finRange N).foldl (greedyStep w) ∅

theorem greedyStep_spec (w : Fin N → E) (S : Finset (Fin N)) (i : Fin N) (h : LinearIndepOn K w ↑S) :
    LinearIndepOn K w ↑(greedyStep w S i) ∧ span K (w '' ↑(greedyStep w S i)) = span K (w '' ↑S) ⊔ span K {w i} := by
  classical
  unfold greedyStep
  split_ifs with hw
  · exact ⟨h, (sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hw)).symm⟩
  · have hi : i ∉ (↑S : Set (Fin N)) := fun hi ↦ hw (subset_span ⟨i, hi, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]
      exact (linearIndepOn_insert hi).2 ⟨h, hw⟩
    · rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]

theorem greedy_inv (w : Fin N → E) : ∀ (l : List (Fin N)) (S : Finset (Fin N)), LinearIndepOn K w ↑S →
    LinearIndepOn K w ↑(l.foldl (greedyStep w) S) ∧
      span K (w '' ↑(l.foldl (greedyStep w) S)) = span K (w '' ↑S) ⊔ span K (w '' {i | i ∈ l})
  | [], S, h => by
      refine ⟨h, ?_⟩
      simp
  | i :: l, S, h => by
      rw [List.foldl_cons]
      obtain ⟨h0, e0⟩ := greedyStep_spec w S i h
      obtain ⟨h1, e1⟩ := greedy_inv w l _ h0
      refine ⟨h1, ?_⟩
      have hs : w '' {j | j ∈ i :: l} = insert (w i) (w '' {j | j ∈ l}) := by
        rw [← Set.image_insert_eq]
        congr 1
        ext j
        simp
      rw [e1, e0, hs, span_insert, sup_assoc]

theorem greedy_linearIndepOn (w : Fin N → E) : LinearIndepOn K w ↑(greedy w) :=
  (greedy_inv w _ ∅ (by rw [Finset.coe_empty]; exact linearIndepOn_empty K w)).1

/-- `greedy_linearIndepOn` as `LinearIndependent` of the subtype family. -/
theorem greedy_li (w : Fin N → E) : LinearIndependent K fun x : (↑(greedy w) : Set (Fin N)) ↦ w x :=
  greedy_linearIndepOn w

theorem greedy_span (w : Fin N → E) : span K (w '' ↑(greedy w)) = span K (Set.range w) := by
  rw [greedy, (greedy_inv w _ ∅ (by rw [Finset.coe_empty]; exact linearIndepOn_empty K w)).2]
  have : {i | i ∈ List.finRange N} = Set.univ := by ext i; simp
  rw [this, Set.image_univ, Finset.coe_empty, Set.image_empty, span_empty, bot_sup_eq]

/-- **The greedy basis has at most `[E : K] = 3` indices.** -/
theorem card_greedy_le (w : Fin N → E) : (greedy w).card ≤ 3 := by
  have : Module.Finite K E := Module.Finite.of_finite
  have h := (greedy_linearIndepOn w).fintype_card_le_finrank
  rw [finrank_KE] at h
  simpa using h

/-! ## The solve -/

/-- **The explicit solve**: `v`'s coordinates in the greedy basis on its indices, zero elsewhere; zero if `v` is
outside the weights' span. -/
def solveK (w : Fin N → E) (v : E) : Fin N → K :=
  open Classical in
  if h : v ∈ span K (Set.range fun x : (↑(greedy w) : Set (Fin N)) ↦ w x) then
    fun i ↦ if hi : i ∈ greedy w then LinearIndependent.repr (greedy_li w) ⟨v, h⟩ ⟨i, hi⟩ else 0
  else 0

theorem solveK_support (w : Fin N → E) (v : E) (i : Fin N) (hi : i ∉ greedy w) : solveK w v i = 0 := by
  unfold solveK
  split_ifs <;> simp [hi]

/-- A sum supported on the greedy indices is a sum over them. -/
theorem sum_eq_sum_greedy (w : Fin N → E) (g : Fin N → E) (hg : ∀ i ∉ greedy w, g i = 0) :
    ∑ i, g i = ∑ x : (↑(greedy w) : Set (Fin N)), g x := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (greedy w)) (fun i _ hi ↦ hg i hi)]
  exact Finset.sum_subtype _ (fun x ↦ Iff.rfl) g

theorem mem_span_greedy (w : Fin N → E) {v : E} (hv : v ∈ span K (Set.range w)) :
    v ∈ span K (Set.range fun x : (↑(greedy w) : Set (Fin N)) ↦ w x) := by
  rw [← Set.image_eq_range, greedy_span]
  exact hv

/-- **The solve solves**: `Σ_i x_i w_i = v` for `v` in the weights' span. -/
theorem sum_solveK (w : Fin N → E) {v : E} (hv : v ∈ span K (Set.range w)) :
    ∑ i, solveK w v i • w i = v := by
  have h := mem_span_greedy w hv
  rw [sum_eq_sum_greedy w _ fun i hi ↦ by rw [solveK_support w v i hi, zero_smul]]
  have e : ∀ x : (↑(greedy w) : Set (Fin N)), solveK w v x =
      LinearIndependent.repr (greedy_li w) ⟨v, h⟩ x := by
    intro x
    have hx : (x : Fin N) ∈ greedy w := x.2
    unfold solveK
    simp only [h, hx, ↓reduceDIte]
  simp_rw [e]
  have := (greedy_li w).linearCombination_repr ⟨v, h⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at this
  · exact this
  · intro i
    exact zero_smul K _

/-- **The solve is unique**: any `x` supported on the greedy indices with `Σ_i x_i w_i = v` is `solveK w v`. So
`solveK w v` is a function of `(w, v)` alone, whatever `LinearIndependent.repr` unfolds to. -/
theorem solveK_unique (w : Fin N → E) {v : E} (hv : v ∈ span K (Set.range w)) (x : Fin N → K)
    (hx : ∀ i ∉ greedy w, x i = 0) (hsum : ∑ i, x i • w i = v) : x = solveK w v := by
  have hd : ∑ a : (↑(greedy w) : Set (Fin N)), (x a - solveK w v a) • w a = 0 := by
    rw [← sum_eq_sum_greedy w (fun i ↦ (x i - solveK w v i) • w i)
      (fun i hi ↦ by rw [hx i hi, solveK_support w v i hi, sub_zero, zero_smul])]
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, sum_solveK w hv, sub_self]
  have h0 := Fintype.linearIndependent_iff.1 (greedy_li w) _ hd
  funext i
  by_cases hi : i ∈ greedy w
  · exact sub_eq_zero.1 (h0 ⟨i, hi⟩)
  · rw [hx i hi, solveK_support w v i hi]

theorem solveK_of_not_mem (w : Fin N → E) {v : E} (hv : v ∉ span K (Set.range w)) : solveK w v = 0 := by
  unfold solveK
  have hn : v ∉ span K (Set.range fun x : (↑(greedy w) : Set (Fin N)) ↦ w x) :=
    fun h ↦ hv (by rw [← greedy_span, Set.image_eq_range]; exact h)
  simp only [hn, ↓reduceDIte]

/-! ## The solve of a linear map -/

/-- The weight of coordinate `i`: `f` at the `i`-th unit vector. -/
def weights (f : (Fin N → K) →ₗ[K] E) (i : Fin N) : E := f fun j ↦ if i = j then 1 else 0

/-- **The explicit solve of `f x = v`**: `solveK` on `f`'s weights. -/
def solveLin (f : (Fin N → K) →ₗ[K] E) (v : E) : Fin N → K := solveK (weights f) v

theorem apply_eq_sum (f : (Fin N → K) →ₗ[K] E) (x : Fin N → K) : f x = ∑ i, x i • weights f i :=
  LinearMap.pi_apply_eq_sum_univ f x

theorem mem_span_weights (f : (Fin N → K) →ₗ[K] E) (x : Fin N → K) : f x ∈ span K (Set.range (weights f)) := by
  rw [apply_eq_sum]
  exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- **`solveLin` solves** whenever there is a solution. -/
theorem solveLin_spec (f : (Fin N → K) →ₗ[K] E) {v : E} (h : ∃ x, f x = v) : f (solveLin f v) = v := by
  obtain ⟨x, rfl⟩ := h
  rw [apply_eq_sum]
  exact sum_solveK _ (mem_span_weights f x)

/-- **`solveLin` is zero when there is no solution.** -/
theorem solveLin_of_not (f : (Fin N → K) →ₗ[K] E) {v : E} (h : ¬ ∃ x, f x = v) : solveLin f v = 0 := by
  refine solveK_of_not_mem _ fun hv ↦ h ⟨solveK (weights f) v, ?_⟩
  rw [apply_eq_sum]
  exact sum_solveK _ hv

/-- **`solveLin` is the unique solution supported on the greedy indices of `f`'s weights.** -/
theorem solveLin_unique (f : (Fin N → K) →ₗ[K] E) (x : Fin N → K) (hx : ∀ i ∉ greedy (weights f), x i = 0) :
    solveLin f (f x) = x :=
  (solveK_unique _ (mem_span_weights f x) x hx (apply_eq_sum f x).symm).symm

end

end V5z.Solve
