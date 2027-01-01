module

public import Pi1.Proof.Frobenius
public import Pi1.Proof.Transition
public import Pi1.Proof.Joint

/-!
# The packed χ argument is sound

The joint sumcheck's claim (`JointSum.claim`) is the sum of the rows of each table that is not covered yet, the raw
lanes before the first cover or the slot weights against the trace's folds after it, and a term of π1's other parts
(`JointSum.extra`). A row round binds one coordinate of it (`claim_round`), and the cover of a table after its last
row moves the table's products to the slot weights (`claim_cover`), the same at each table. `RowWon` says that the
verifier's target is the claim after each row round and each cover. A false claim stays false at all but `3`
challenges (`card_rowWon`).

For the packed χ argument, `Won` says that the claim after the challenges so far is true. A wrong call makes it false
at the start, each challenge makes it true at `bound` values at most, and an accepting transcript ends with it true,
so **`keccakSound`** follows from `prob_won_le`.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial LeanPcs.Field
open Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Pi1 (slotVars)
open scoped ENNReal

/-! ## Extensions -/

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

/-- **A fold at the first pair is the extension.** -/
theorem foldAll_zero (f : ℕ → E) (r : List E) : foldAll f r 0 = rowValue f r := by
  rw [foldAll_eq_sum, rowValue]
  exact sum_congr rfl fun u _ ↦ by rw [cubeEq_eq_eqAt, zero_mul, zero_add]

/-- A fold at `i` is the extension of block `i` of `2^|r|` words. -/
theorem foldAll_eq_rowValue (f : ℕ → E) (r : List E) (i : ℕ) :
    foldAll f r i = rowValue (fun row ↦ f (i * 2 ^ r.length + row)) r := by
  rw [foldAll_eq_sum, rowValue]
  exact sum_congr rfl fun u _ ↦ by rw [cubeEq_eq_eqAt]

theorem factors_head : ∀ lams : List E, (factors lams).getD 0 0 = 1
  | [] => rfl
  | lam :: rest => by
    rw [factors_cons, List.getD_append _ _ _ _ (by rw [factors_length]; positivity), factors_head rest]

theorem rowValue_const_one (r : List E) : rowValue (fun _ ↦ 1) r = 1 := by
  simp only [rowValue, mul_one]
  exact sum_eqAt r

theorem natDegree_listSum_le {l : List E[X]} {n : ℕ} (h : ∀ p ∈ l, p.natDegree ≤ n) : l.sum.natDegree ≤ n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact natDegree_add_le_of_degree_le (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-! ## The cover's algebra -/

/-- **The cover's check as a cubic in `ξ`.** Its constant term is the claim's error less the sent values' errors on
the products. -/
theorem cover_sub (T : Terminal) (w : ℕ → E) (even : List E) (ξ c K : E) :
    c + (cover T.linear T.product even ξ).2 - (K + ∑ σ ∈ range 5, (cover T.linear T.product even ξ).1 σ * w σ) =
      (c - (K + (∑ x ∈ range 5, T.linear x * w x +
          ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5))) -
        (T.product 0 * w 1 * (even.getD 1 0 - w 2) + T.product 1 * w 3 * (even.getD 1 0 - w 2) +
          T.product 2 * w 3 * (even.getD 2 0 - w 4) + T.product 3 * w 0 * (even.getD 2 0 - w 4) +
          T.product 4 * w 1 * (even.getD 0 0 - w 0))) +
        ξ * (even.getD 0 0 - w 0) + ξ ^ 2 * (even.getD 1 0 - w 2) + ξ ^ 3 * (even.getD 2 0 - w 4) := by
  simp only [cover, ends, sum_eq, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **The cover is sound.** From a false claim at most `3` values of `ξ` make the covered claim true, whatever the
known term `K`. -/
theorem card_cover (T : Terminal) (w : ℕ → E) (even : List E) (K c : E)
    (hc : c ≠ K + (∑ x ∈ range 5, T.linear x * w x + ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5))) :
    (univ.filter fun ξ : E ↦ c + (cover T.linear T.product even ξ).2 =
      K + ∑ σ ∈ range 5, (cover T.linear T.product even ξ).1 σ * w σ).card ≤ 3 := by
  have hδ : (c - (K + (∑ x ∈ range 5, T.linear x * w x +
          ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5))) -
        (T.product 0 * w 1 * (even.getD 1 0 - w 2) + T.product 1 * w 3 * (even.getD 1 0 - w 2) +
          T.product 2 * w 3 * (even.getD 2 0 - w 4) + T.product 3 * w 0 * (even.getD 2 0 - w 4) +
          T.product 4 * w 1 * (even.getD 0 0 - w 0))) ≠ 0 ∨
      ∃ i, (![even.getD 0 0 - w 0, even.getD 1 0 - w 2, even.getD 2 0 - w 4] : Fin 3 → E) i ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_exists, not_not] at hcon
    obtain ⟨h0, he⟩ := hcon
    have e0 : even.getD 0 0 - w 0 = 0 := he 0
    have e1 : even.getD 1 0 - w 2 = 0 := he 1
    have e2 : even.getD 2 0 - w 4 = 0 := he 2
    rw [e0, e1, e2] at h0
    simp only [mul_zero, add_zero, sub_zero, sub_eq_zero] at h0
    exact hc h0
  refine (card_le_card fun ξ hξ ↦ ?_).trans (card_cover_le _ _ hδ)
  simp only [mem_filter, mem_univ, true_and] at hξ ⊢
  have h := cover_sub T w even ξ c K
  rw [hξ, sub_self] at h
  exact h.symm

/-- The cover adds the same weights to any slot weights. -/
theorem cover_add (s l product : ℕ → E) (even : List E) (ξ : E) (σ : ℕ) :
    (cover (fun τ ↦ s τ + l τ) product even ξ).1 σ = s σ + (cover l product even ξ).1 σ := by
  simp only [cover]
  ring

/-! ## Slot weights -/

/-- The verifier's fold of the slot weights at `y`. -/
def fold (W : List E) (y : E) : List E :=
  (List.range (W.length / 2)).map fun k ↦ W.getD (2 * k) 0 + y * (W.getD (2 * k) 0 + W.getD (2 * k + 1) 0)

theorem fold_length (W : List E) (y : E) : (fold W y).length = W.length / 2 := by simp [fold]

theorem fold_getD (W : List E) (y : E) {i : ℕ} (hi : i < W.length / 2) :
    (fold W y).getD i 0 = foldT (fun σ ↦ W.getD σ 0) y i := by
  simp [fold, List.getD_eq_getElem?_getD, hi, foldT]

/-- Writing `g` over the window `[a, a + 5)` of the weights `W` adds `g − W` there to their sum against `C`. -/
theorem sum_window (W : List E) (a : ℕ) (g C : ℕ → E) (ha : a + 5 ≤ W.length) :
    ∑ i ∈ range W.length, ((List.range W.length).map fun σ ↦
        if a ≤ σ ∧ σ < a + 5 then g (σ - a) else W.getD σ 0).getD i 0 * C i =
      ∑ i ∈ range W.length, W.getD i 0 * C i + ∑ σ ∈ range 5, (g σ - W.getD (a + σ) 0) * C (a + σ) := by
  have hget : ∀ i ∈ range W.length, ((List.range W.length).map fun σ ↦
      if a ≤ σ ∧ σ < a + 5 then g (σ - a) else W.getD σ 0).getD i 0 * C i =
        W.getD i 0 * C i + if a ≤ i ∧ i < a + 5 then (g (i - a) - W.getD i 0) * C i else 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    split_ifs <;> ring
  rw [sum_congr rfl hget, sum_add_distrib, ← sum_filter]
  congr 1
  have hs : (range W.length).filter (fun i ↦ a ≤ i ∧ i < a + 5) = (range 5).map (addLeftEmbedding a) := by
    ext i
    simp only [mem_filter, mem_range, mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨i - a, by omega, by omega⟩
    · rintro ⟨σ, hσ, rfl⟩
      omega
  rw [hs, sum_map]
  simp

/-- The weights that are zero but `v` at `p` give `v` times `C p`. -/
theorem sum_set_replicate {N p : ℕ} (hp : p < N) (v : E) (C : ℕ → E) :
    ∑ i ∈ range N, ((List.replicate N 0).set p v).getD i 0 * C i = v * C p := by
  rw [sum_eq_single p (fun i hi hip ↦ by simp [List.getD_eq_getElem?_getD, Ne.symm hip, mem_range.mp hi])
    (fun h ↦ absurd (mem_range.mpr hp) h)]
  simp [List.getD_eq_getElem?_getD, hp]

/-! ## The joint sumcheck's claim -/

/-- **What the joint sumcheck sums**: the packed χ terms of the trace `C1` of `vars` variables at `u, v` and the
folds' `λ`, and a sum of products of tables `extra` over the same variables, π1's other parts. -/
structure JointSum where
  packs : Packs
  vars : ℕ
  trace : Trace
  u : E
  v : E
  lams : List E
  extra : ProdSum

namespace JointSum

variable (R : JointSum)

/-- The folds' factors. -/
abbrev f : List E := factors R.lams

/-- The trace's words in `E`. -/
def word (i : ℕ) : E := ofK (R.trace i)

/-- **The joint sum fits the verifier**: the tables of the layout rule, at least three slot variables, and `extra`
over the trace's variables. -/
structure Fits : Prop where
  packs : R.packs.overflow → 3 ≤ R.packs.log
  vars : R.packs.rowVars + 3 ≤ R.vars
  extra : R.extra.vars = R.vars

/-- Table `t`'s rows: a linear weight and its word, a product weight and its two words. -/
def table (t : Table) : Joint where
  vars := t.rowVars
  n := 10
  A k row := if k < 5 then R.f.getD 0 0 * linearWeight t R.u R.v k row else productWeight t R.u R.v R.f (k - 5) row
  B k := slotWord t R.trace (if k < 5 then k else (k - 4) % 5)
  C k row := if k < 5 then 1 else slotWord t R.trace ((k - 3) % 5) row

/-- The raw lanes' rows, over the row variables of the first cover. -/
def raw : ProdSum :=
  ⟨cut R.packs, 1, fun _ ↦ 1, fun _ ↦ rawWeight R.packs R.u R.v R.f, fun _ ↦ rawWord R.packs R.trace⟩

/-- The slot weights `W` against the trace's folds at the rows `r`. -/
def slots (W r : List E) : ProdSum :=
  ⟨R.vars - r.length, 1, fun _ ↦ 1, fun _ σ ↦ W.getD σ 0, fun _ ↦ foldAll R.word r⟩

/-- **The claim** at the rows `r` after the covers of the tables of at most `k` row variables, with the slot weights
`W`. -/
def claim (k : ℕ) (r W : List E) : E :=
  (R.packs.tables.map fun t ↦ if k < t.rowVars then (R.table t).T r else 0).sum +
    (if k < cut R.packs then R.raw.T r else (R.slots W r).T []) + R.extra.T r

/-! ### The claim before the rows, and after them -/

theorem table_nil (t : Table) : (R.table t).T [] = tableSum t R.trace R.u R.v R.f := by
  simp only [Joint.T, table, List.length_nil, Nat.sub_zero, foldAll, List.foldl_nil, tableSum, pair]
  rw [show 10 = 5 + 5 from rfl, sum_range_add, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (sum_congr rfl fun x _ ↦ ?_)
  · simp only [mem_range.mp hx, ↓reduceIte, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  · simp only [show ¬5 + x < 5 by omega, ↓reduceIte, show 5 + x - 5 = x by omega,
      show (5 + x - 4) % 5 = (x + 1) % 5 by omega, show (5 + x - 3) % 5 = (x + 2) % 5 by omega]
    exact sum_congr rfl fun _ _ ↦ by ring

theorem rawWeight_eq_zero {row : ℕ} (h : 2 ^ (R.packs.callVars + 6) ≤ row) : rawWeight R.packs R.u R.v R.f row = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  rw [mul_eq_zero]
  refine Or.inr (sum_eq_zero fun p hp ↦ sum_eq_zero fun i hi ↦ sum_eq_zero fun l hl ↦ ?_)
  have := raw_lt R.packs (mem_range.mp hp) (mem_range.mp hi) (mem_range.mp hl)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- **The claim before the rows** is the rows' sum. -/
theorem claim_start (hR : R.Fits) : R.claim 0 [] [] = rowSum R.packs R.u R.v R.f R.trace + R.extra.T [] := by
  obtain ⟨-, -, hc⟩ := bWords_fits hR.packs
  simp only [claim, show 0 < cut R.packs by omega, ↓reduceIte]
  rw [rowSum_eq]
  refine congrArg (· + R.extra.T []) (congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)) ?_)
  · simp only [show 0 < t.rowVars by simp [Table.rowVars], ↓reduceIte]
    exact R.table_nil t
  · have hz (row : ℕ) (hrow : row ∈ Ico (2 ^ (R.packs.callVars + 6)) (2 ^ cut R.packs)) :
        rawWeight R.packs R.u R.v R.f row * rawWord R.packs R.trace row = 0 := by
      rw [R.rawWeight_eq_zero (mem_Ico.mp hrow).1, zero_mul]
    have hsplit := sum_range_add_sum_Ico (fun row ↦ rawWeight R.packs R.u R.v R.f row * rawWord R.packs R.trace row)
      (Nat.pow_le_pow_right two_pos hc)
    rw [sum_eq_zero hz, add_zero] at hsplit
    simp only [ProdSum.T, raw, List.length_nil, Nat.sub_zero, foldAll, List.foldl_nil, sum_range_one, one_mul]
    rw [← hsplit, pair, rawRows_eq]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **After the rows the claim is the slot weights' sum.** -/
theorem claim_end (hR : R.Fits) (r W : List E) :
    R.claim R.packs.rowVars r W = (R.slots W r).T [] + R.extra.T r := by
  have hc := (exists_cut hR.packs).choose_spec
  have hcD := (mem_tables hR.packs hc.1).2.1
  rw [claim, List.sum_eq_zero fun a ha ↦ ?_, zero_add]
  · simp only [show ¬R.packs.rowVars < cut R.packs by omega, ↓reduceIte]
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  have := (mem_tables hR.packs ht).2.1
  simp only [show ¬R.packs.rowVars < t.rowVars by omega, ↓reduceIte]

/-! ### A row round -/

theorem slots_fold {W r : List E} (hW : W.length = 2 ^ (R.vars - r.length)) (hr : r.length < R.vars) (y : E) :
    (R.slots W r).T [y] = (R.slots (fold W y) (r ++ [y])).T [] := by
  simp only [ProdSum.T, slots, List.length_singleton, List.length_nil, List.length_append, Nat.sub_zero, one_mul,
    sum_range_one]
  rw [show R.vars - (r.length + 1) = R.vars - r.length - 1 by omega, foldAll_append]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [foldAll, List.foldl_cons, List.foldl_nil]
  rw [fold_getD W y (by rw [hW, show R.vars - r.length = R.vars - r.length - 1 + 1 by omega, pow_succ]; simpa using hi)]

/-- **The true round polynomial** at the rows `r` with the slot weights `W`. -/
noncomputable def roundPoly (r W : List E) : E[X] :=
  (R.packs.tables.map fun t ↦ if r.length < t.rowVars then (R.table t).H r else 0).sum +
    (if r.length < cut R.packs then R.raw.H r else (R.slots W r).H []) + R.extra.H r

/-- **A row round binds one coordinate of the claim**, a polynomial of degree `3` in it. -/
theorem claim_round (hR : R.Fits) {r W : List E} (hr : r.length < R.packs.rowVars)
    (hW : cut R.packs ≤ r.length → W.length = 2 ^ (R.vars - r.length)) :
    (R.roundPoly r W).natDegree ≤ 3 ∧ R.claim r.length r W = (R.roundPoly r W).eval 0 + (R.roundPoly r W).eval 1 ∧
      ∀ y, (R.roundPoly r W).eval y = R.claim r.length (r ++ [y]) (fold W y) := by
  have hv := hR.vars
  have he := hR.extra
  set k := r.length
  set tables : E[X] := (R.packs.tables.map fun t ↦ if k < t.rowVars then (R.table t).H r else 0).sum
  set rest : E[X] := if k < cut R.packs then R.raw.H r else (R.slots W r).H []
  show (tables + rest + R.extra.H r).natDegree ≤ 3 ∧
    R.claim k r W = (tables + rest + R.extra.H r).eval 0 + (tables + rest + R.extra.H r).eval 1 ∧
      ∀ y, (tables + rest + R.extra.H r).eval y = _
  have htables : ∀ y, tables.eval y =
      (R.packs.tables.map fun t ↦ if k < t.rowVars then (R.table t).T (r ++ [y]) else 0).sum := fun y ↦ by
    rw [eval_listSum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    simp only [Function.comp_apply]
    split_ifs
    · exact (R.table t).eval_H r y
    · exact eval_zero
  have hrest : ∀ y, rest.eval y =
      if k < cut R.packs then R.raw.T (r ++ [y]) else (R.slots (fold W y) (r ++ [y])).T [] := fun y ↦ by
    simp only [rest]
    split_ifs with h
    · exact ProdSum.eval_H _ _ _
    · rw [ProdSum.eval_H, List.nil_append, R.slots_fold (hW (by omega)) (by omega)]
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ((ProdSum.deg_H _ _).trans (by norm_num))
    · refine natDegree_listSum_le fun p hp ↦ ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
      split_ifs
      · exact Joint.deg_H _ _
      · simp
    · simp only [rest]
      split_ifs <;> exact (ProdSum.deg_H _ _).trans (by norm_num)
  · simp only [eval_add, htables, hrest]
    rw [claim, add_add_add_comm, add_add_add_comm (List.sum _), ← List.sum_map_add,
      R.extra.T_eq r (by omega)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)) ?_) rfl
    · split_ifs with h
      · rw [(R.table t).T_eq r h, Joint.eval_H, Joint.eval_H]
      · simp
    · split_ifs with h
      · rw [R.raw.T_eq r h, ProdSum.eval_H, ProdSum.eval_H]
      · rw [← R.slots_fold (hW (by omega)) (by omega), ← R.slots_fold (hW (by omega)) (by omega),
          (R.slots W r).T_eq [] (by simp only [slots, List.length_nil]; omega), ProdSum.eval_H, ProdSum.eval_H,
          List.nil_append, List.nil_append]
  · simp only [eval_add, htables, hrest, claim, ProdSum.eval_H]

/-- **A round after which no table ends** keeps the claim. -/
theorem claim_succ (hR : R.Fits) {i : ℕ} (hi : R.packs.tables.find? (·.rowVars == i + 1) = none) (r W : List E) :
    R.claim (i + 1) r W = R.claim i r W := by
  have hne : ∀ t ∈ R.packs.tables, t.rowVars ≠ i + 1 := fun t ht h ↦ by
    simpa [h] using List.find?_eq_none.mp hi t ht
  obtain ⟨t₀, ht₀, hc⟩ := exists_cut hR.packs
  have hcut : cut R.packs ≠ i + 1 := fun h ↦ hne t₀ ht₀ (hc.trans h)
  have hmap : (R.packs.tables.map fun t ↦ if i + 1 < t.rowVars then (R.table t).T r else 0) =
      R.packs.tables.map fun t ↦ if i < t.rowVars then (R.table t).T r else 0 :=
    List.map_congr_left fun t ht ↦ by simp only [show i + 1 < t.rowVars ↔ i < t.rowVars by have := hne t ht; omega]
  rw [claim, claim, hmap]
  simp only [show i + 1 < cut R.packs ↔ i < cut R.packs by omega]

/-! ### A cover -/

theorem sum_tables_split (g : Table → E) {m : ℕ} (hm : 1 ≤ m) : ∀ (l : List Table) {t : Table}, t ∈ l →
    (l.map (·.rowVars)).Nodup → t.rowVars = m →
      (l.map fun t' ↦ if m - 1 < t'.rowVars then g t' else 0).sum =
        g t + (l.map fun t' ↦ if m < t'.rowVars then g t' else 0).sum
  | [], _, ht, _, _ => absurd ht List.not_mem_nil
  | a :: l, t, ht, hnd, htm => by
    simp only [List.map_cons, List.sum_cons]
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [show m - 1 < t.rowVars by omega, show ¬m < t.rowVars by omega, ↓reduceIte, zero_add]
      refine congrArg (g t + ·) (congrArg List.sum (List.map_congr_left fun t' ht' ↦ ?_))
      have : t'.rowVars ≠ m := fun h ↦ hnd.1 ⟨t', ht', h.trans htm.symm⟩
      simp only [show m - 1 < t'.rowVars ↔ m < t'.rowVars by omega]
    · have ha : a.rowVars ≠ m := fun h ↦ hnd.1 ⟨t, ht, htm.trans h.symm⟩
      rw [sum_tables_split g hm l ht hnd.2 htm]
      simp only [show m - 1 < a.rowVars ↔ m < a.rowVars by omega]
      ring

/-- **A table at its full point** is its terminal weights against its columns' extensions. -/
theorem table_full (hR : R.Fits) {t : Table} (ht : t ∈ R.packs.tables) {r : List E} (hr : r.length = t.rowVars) :
    (R.table t).T r =
      ∑ x ∈ range 5, (terminal t R.u R.v R.f r).linear x * foldAll R.word r (t.start >>> t.rowVars + x) +
        ∑ x ∈ range 5, (terminal t R.u R.v R.f r).product x * foldAll R.word r (t.start >>> t.rowVars + (x + 1) % 5) *
          foldAll R.word r (t.start >>> t.rowVars + (x + 2) % 5) := by
  have hstart := (mem_tables hR.packs ht).2.2.1
  set a := t.start >>> t.rowVars
  have hcol (σ : ℕ) : rowValue (slotWord t R.trace σ) r = foldAll R.word r (a + σ) := by
    rw [foldAll_eq_rowValue, hr]
    refine congrArg (rowValue · r) (funext fun row ↦ ?_)
    rw [slotWord, word, hstart]
    ring_nf
  rw [Joint.T_full _ r hr, show (R.table t).n = 5 + 5 from rfl, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (sum_congr rfl fun x hx ↦ ?_)
  · have hx5 := mem_range.mp hx
    simp only [table, hx5, ↓reduceIte, f, factors_head, one_mul, foldAll_zero, hcol, rowValue_const_one, mul_one]
    rw [← ((terminalEq R.packs R.u R.v R.f r).1 t ht hr x hx5).1]
  · have hx5 := mem_range.mp hx
    simp only [table, show ¬5 + x < 5 by omega, ↓reduceIte, show 5 + x - 5 = x by omega,
      show (5 + x - 4) % 5 = (x + 1) % 5 by omega, show (5 + x - 3) % 5 = (x + 2) % 5 by omega, foldAll_zero, hcol]
    rw [← ((terminalEq R.packs R.u R.v R.f r).1 t ht hr x hx5).2]

/-- **The raw lanes at the first cover** are the raw weight against their block's extension. -/
theorem raw_full (hR : R.Fits) {r : List E} (hr : r.length = cut R.packs) :
    R.raw.T r = rawTerminal R.packs R.u R.v R.f r * foldAll R.word r (R.packs.bWords >>> cut R.packs) := by
  obtain ⟨hb, -, hc⟩ := bWords_fits hR.packs
  have h1 : R.raw.T r = rowValue (rawWeight R.packs R.u R.v R.f) r * rowValue (rawWord R.packs R.trace) r := by
    rw [ProdSum.T_full _ r hr]
    simp only [raw, sum_range_one, one_mul, foldAll_zero]
  have h2 : rawTerminal R.packs R.u R.v R.f r = rowValue (rawWeight R.packs R.u R.v R.f) r :=
    (terminalEq R.packs R.u R.v R.f r).2 (hr ▸ hc)
  have h3 : rowValue (rawWord R.packs R.trace) r = foldAll R.word r (R.packs.bWords >>> cut R.packs) := by
    rw [foldAll_eq_rowValue, hr]
    exact congrArg (rowValue · r) (funext fun row ↦ by rw [rawWord, word, ← hb])
  rw [h1, h2, h3]

/-! ### The verifier's steps -/

/-- A row round at `y`, its target and the folded slot weights. -/
def roundStep (message : List E) (y : E) (st : E × List E) : E × List E := (round st.1 message 3 y, fold st.2 y)

/-- The slot weights at a cover after `m` rows. The first cover makes them, with the raw weight at the raw lanes. -/
def startSlots (m : ℕ) (r W : List E) : List E :=
  if W.isEmpty then
    (List.replicate (2 ^ (R.vars - m)) 0).set (R.packs.bWords >>> m) (rawTerminal R.packs R.u R.v R.f r)
  else W

/-- The cover of table `t` after `m` rows at `r`, with the sent values `even` and the challenge `ξ`. -/
def coverStep (t : Table) (m : ℕ) (r even : List E) (ξ : E) (st : E × List E) : E × List E :=
  let slots := R.startSlots m r st.2
  let weights := terminal t R.u R.v R.f r
  let a := t.start >>> m
  let covered := cover (fun σ ↦ slots.getD (a + σ) 0 + weights.linear σ) weights.product even ξ
  (st.1 + covered.2, (List.range slots.length).map fun σ ↦
    if a ≤ σ ∧ σ < a + 5 then covered.1 (σ - a) else slots.getD σ 0)

theorem rowStep_eq (sent : ℕ → List E) (x : List E) (st : E × List E) (i : ℕ) :
    rowStep R.packs R.vars R.u R.v R.f sent x st i =
      match R.packs.tables.find? (·.rowVars == i + 1) with
      | none => roundStep (sent (R.packs.rowAt i)) (x.getD (R.packs.rowAt i) 0) st
      | some t => R.coverStep t (i + 1) ((point R.packs x).take (i + 1)) (sent (R.packs.rowAt i + 1))
          (x.getD (R.packs.rowAt i + 1) 0) (roundStep (sent (R.packs.rowAt i)) (x.getD (R.packs.rowAt i) 0) st) :=
  rfl

/-! ### A cover -/

/-- **The claim at a cover**, before and after it: the table's terms against its columns, and the cover's slot weights
against the same columns, beside a known term `K`. -/
theorem claim_cover_eq (hR : R.Fits) {t : Table} (ht : t ∈ R.packs.tables) {r : List E} (hr : r.length = t.rowVars)
    {st : E × List E} (hW0 : r.length = cut R.packs → st.2 = [])
    (hW : cut R.packs < r.length → st.2.length = 2 ^ (R.vars - r.length)) (even : List E) :
    let T := terminal t R.u R.v R.f r
    let w : ℕ → E := fun σ ↦ foldAll R.word r (t.start >>> r.length + σ)
    let K := (R.packs.tables.map fun t' ↦ if r.length < t'.rowVars then (R.table t').T r else 0).sum +
      (R.slots (R.startSlots r.length r st.2) r).T [] + R.extra.T r
    R.claim (r.length - 1) r st.2 = K + (∑ x ∈ range 5, T.linear x * w x +
        ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5)) ∧
      ∀ ξ, R.claim r.length r (R.coverStep t r.length r even ξ st).2 =
        K + ∑ σ ∈ range 5, (cover T.linear T.product even ξ).1 σ * w σ := by
  have hv := hR.vars
  obtain ⟨hcut, -, -, ha⟩ := mem_tables hR.packs ht
  obtain ⟨-, hbr, hc10⟩ := bWords_fits hR.packs
  rw [← hr] at hcut ha
  have hpow (n : ℕ) (hn : n ≤ R.packs.rowVars) : 2 ^ (R.packs.rowVars + 3 - n) ≤ 2 ^ (R.vars - n) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hD : r.length ≤ R.packs.rowVars := hr ▸ (mem_tables hR.packs ht).2.1
  set a := t.start >>> r.length
  set T := terminal t R.u R.v R.f r
  set w : ℕ → E := fun σ ↦ foldAll R.word r (a + σ)
  set Wb := R.startSlots r.length r st.2
  have hlen : Wb.length = 2 ^ (R.vars - r.length) := by
    by_cases h : r.length = cut R.packs
    · simp [Wb, startSlots, hW0 h]
    · have h' := hW (by omega)
      have hne : st.2 ≠ [] := fun h0 ↦ by rw [h0] at h'; exact (Nat.two_pow_pos _).ne h'
      simp [Wb, startSlots, hne, h']
  have hslots (W : List E) : (R.slots W r).T [] = ∑ i ∈ range (2 ^
    (R.vars - r.length)), W.getD i 0 * foldAll R.word r i := by
    simp [ProdSum.T, slots, foldAll]
  set K := (R.packs.tables.map fun t' ↦ if r.length < t'.rowVars then (R.table t').T r else 0).sum +
    (R.slots Wb r).T [] + R.extra.T r
  have hrest : (if r.length - 1 < cut R.packs then R.raw.T r else (R.slots st.2 r).T []) = (R.slots Wb r).T [] := by
    by_cases h : r.length = cut R.packs
    · have hWb : Wb = (List.replicate (2 ^ (R.vars - r.length)) 0).set (R.packs.bWords >>> r.length)
          (rawTerminal R.packs R.u R.v R.f r) := by simp [Wb, startSlots, hW0 h]
      simp only [show r.length - 1 < cut R.packs by omega, ↓reduceIte]
      rw [R.raw_full hR h, hslots, hWb, sum_set_replicate (by rw [h]; exact hbr.trans_le (hpow _ (h ▸ hD))), h]
    · have hne : st.2 ≠ [] := fun h0 ↦ by
        have := hW (by omega); rw [h0] at this; exact (Nat.two_pow_pos _).ne this
      simp only [show ¬r.length - 1 < cut R.packs by omega, ↓reduceIte]
      simp [Wb, startSlots, hne]
  have hbefore : R.claim (r.length - 1) r st.2 = K + (∑ x ∈ range 5, T.linear x * w x +
      ∑ x ∈ range 5, T.product x * w ((x + 1) % 5) * w ((x + 2) % 5)) := by
    have hfull := R.table_full hR ht hr
    rw [← hr] at hfull
    rw [claim, sum_tables_split (fun t' ↦ (R.table t').T r) (by omega) _ ht (rowVars_nodup hR.packs) hr.symm, hrest,
      hfull]
    simp only [K, w, a, T]
    ring
  have hafter (ξ : E) : R.claim r.length r (R.coverStep t r.length r even ξ st).2 =
      K + ∑ σ ∈ range 5, (cover T.linear T.product even ξ).1 σ * w σ := by
    have hsnd : (R.coverStep t r.length r even ξ st).2 = (List.range Wb.length).map fun σ ↦
        if a ≤ σ ∧ σ < a + 5 then (cover (fun τ ↦ Wb.getD (a + τ) 0 + T.linear τ) T.product even ξ).1 (σ - a)
        else Wb.getD σ 0 := rfl
    rw [hsnd, claim]
    simp only [show ¬r.length < cut R.packs by omega, ↓reduceIte]
    rw [hslots, ← hlen, sum_window _ _ _ _ (by rw [hlen]; exact ha.trans (hpow _ hD)),
      hlen, ← hslots]
    simp only [cover_add, add_sub_cancel_left, K, w]
    ring
  exact ⟨hbefore, hafter⟩

/-- **The cover of a table after its last row is sound.** From a false claim, at most `3` values of `ξ` make the
claim after the cover true. At the first cover the raw lanes become a slot weight. -/
theorem claim_cover (hR : R.Fits) {t : Table} (ht : t ∈ R.packs.tables) {r : List E} (hr : r.length = t.rowVars)
    {st : E × List E} (hW0 : r.length = cut R.packs → st.2 = [])
    (hW : cut R.packs < r.length → st.2.length = 2 ^ (R.vars - r.length)) (even : List E)
    (hc : st.1 ≠ R.claim (r.length - 1) r st.2) :
    (univ.filter fun ξ : E ↦ (R.coverStep t r.length r even ξ st).1 =
      R.claim r.length r (R.coverStep t r.length r even ξ st).2).card ≤ 3 := by
  obtain ⟨hbefore, hafter⟩ := R.claim_cover_eq hR ht hr hW0 hW even
  refine (card_le_card fun ξ hξ ↦ ?_).trans (card_cover _ _ even _ st.1 (hbefore ▸ hc))
  simp only [mem_filter, mem_univ, true_and] at hξ ⊢
  rw [← hafter ξ, ← hξ]
  rfl

/-! ### The verifier's states -/

variable (x : List E) (sent : ℕ → List E) (t0 : E)

/-- The verifier's target and slot weights after `i` row rounds and their covers. -/
def rowState (i : ℕ) : E × List E := (List.range i).foldl (rowStep R.packs R.vars R.u R.v R.f sent x) (t0, [])

/-- The verifier's target and slot weights after row round `i`, before the cover that follows it. -/
def half (i : ℕ) : E × List E :=
  roundStep (sent (R.packs.rowAt i)) (x.getD (R.packs.rowAt i) 0) (R.rowState x sent t0 i)

theorem rowState_succ (i : ℕ) :
    R.rowState x sent t0 (i + 1) = rowStep R.packs R.vars R.u R.v R.f sent x (R.rowState x sent t0 i) i := by
  simp only [rowState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem fold_nil (y : E) : fold [] y = [] := rfl

theorem fold_length_pow {W : List E} {n : ℕ} (hW : W.length = 2 ^ (n + 1)) (y : E) : (fold W y).length = 2 ^ n := by
  rw [fold_length, hW, pow_succ, Nat.mul_div_cancel _ two_pos]

/-- **The slot weights' shape**: none before the first cover, then one for each point of the variables left. -/
theorem rowState_slots (hR : R.Fits) : ∀ i ≤ R.packs.rowVars,
    (i < cut R.packs → (R.rowState x sent t0 i).2 = []) ∧
      (cut R.packs ≤ i → (R.rowState x sent t0 i).2.length = 2 ^ (R.vars - i))
  | 0, _ => ⟨fun _ ↦ rfl, fun h ↦ absurd h (by have := (bWords_fits hR.packs).2.2; omega)⟩
  | i + 1, hi => by
    obtain ⟨ih0, ih1⟩ := rowState_slots hR i (by omega)
    have hv := hR.vars
    have hf0 : i < cut R.packs → (R.half x sent t0 i).2 = [] := fun h ↦ by simp [half, roundStep, ih0 h, fold_nil]
    have hf1 : cut R.packs ≤ i → (R.half x sent t0 i).2.length = 2 ^ (R.vars - (i + 1)) := fun h ↦
      fold_length_pow (by rw [ih1 h]; congr 1; omega) _
    rw [rowState_succ, rowStep_eq]
    cases hfind : R.packs.tables.find? (·.rowVars == i + 1) with
    | none =>
      obtain ⟨t₀, ht₀, hc⟩ := exists_cut hR.packs
      have hcut : cut R.packs ≠ i + 1 := fun h ↦ by
        simpa [hc.trans h] using List.find?_eq_none.mp hfind t₀ ht₀
      exact ⟨fun h ↦ hf0 (by omega), fun h ↦ hf1 (by omega)⟩
    | some t =>
      have htr : t.rowVars = i + 1 := by simpa using List.find?_some hfind
      have hct := (mem_tables hR.packs (List.mem_of_find?_eq_some hfind)).1
      refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩
      simp only [coverStep, List.length_map, List.length_range, startSlots]
      split_ifs with he
      · simp
      · have : cut R.packs ≤ i := by
          by_contra h'
          exact he (by rw [show roundStep _ _ _ = R.half x sent t0 i from rfl, hf0 (by omega)]; rfl)
        exact hf1 this

theorem half_slots (hR : R.Fits) {i : ℕ} (hi : i < R.packs.rowVars) :
    (i + 1 = cut R.packs → (R.half x sent t0 i).2 = []) ∧
      (cut R.packs < i + 1 → (R.half x sent t0 i).2.length = 2 ^ (R.vars - (i + 1))) := by
  obtain ⟨h0, h1⟩ := R.rowState_slots x sent t0 hR i hi.le
  have hv := hR.vars
  exact ⟨fun h ↦ by simp [half, roundStep, h0 (by omega), fold_nil],
    fun h ↦ fold_length_pow (by rw [h1 (by omega)]; congr 1; omega) _⟩

end JointSum

/-- The first `i` row challenges of the challenges `x`. -/
def rowPoint (packs : Packs) (x : List E) (i : ℕ) : List E := (List.range i).map fun k ↦ x.getD (packs.rowAt k) 0

theorem rowPoint_length (packs : Packs) (x : List E) (i : ℕ) : (rowPoint packs x i).length = i := by simp [rowPoint]

theorem rowPoint_succ (packs : Packs) (x : List E) (i : ℕ) :
    rowPoint packs x (i + 1) = rowPoint packs x i ++ [x.getD (packs.rowAt i) 0] := by
  simp [rowPoint, List.range_succ]

theorem point_take (packs : Packs) (x : List E) {i : ℕ} (hi : i ≤ packs.rowVars) :
    (point packs x).take i = rowPoint packs x i := by
  unfold point rowPoint
  rw [List.take_append_of_le_length (by rw [List.length_map, List.length_range]; exact hi), ← List.map_take,
    List.take_range, min_eq_left hi]

namespace JointSum

variable (R : JointSum) (x : List E) (sent : ℕ → List E) (t0 : E)

/-- **The verifier's state depends only on the row challenges and messages before it**, from challenge `8` on. -/
theorem rowState_congr_rows (hR : R.Fits) {x' : List E} {sent' : ℕ → List E} : ∀ i ≤ R.packs.rowVars,
    (∀ c, 8 ≤ c → c < R.packs.rowAt i → x'.getD c 0 = x.getD c 0) →
      (∀ c, 8 ≤ c → c < R.packs.rowAt i → sent' c = sent c) → R.rowState x' sent' t0 i = R.rowState x sent t0 i := by
  intro i
  induction i with
  | zero => intros; simp only [rowState, List.range_zero, List.foldl_nil]
  | succ i ih =>
    intro hi hx hs
    have hsucc := rowAt_succ hR.packs i
    have h8 (k : ℕ) : 8 ≤ R.packs.rowAt k := rowAt_zero (packs := R.packs) ▸ (rowAt_le hR.packs (Nat.zero_le k)).trans'
      (Nat.le_add_right _ _)
    have h1 : R.packs.rowAt i < R.packs.rowAt (i + 1) := by omega
    rw [rowState_succ, rowState_succ, ih (by omega) (fun c h hc ↦ hx c h (by omega))
      (fun c h hc ↦ hs c h (by omega)), rowStep_eq, rowStep_eq, hx _ (h8 i) h1, hs _ (h8 i) h1]
    cases hf : R.packs.tables.find? (·.rowVars == i + 1) with
    | none => rfl
    | some t =>
      have h2 : R.packs.rowAt i + 1 < R.packs.rowAt (i + 1) := by rw [hsucc, hf]; simp
      have hp : (point R.packs x').take (i + 1) = (point R.packs x).take (i + 1) := by
        rw [point_take _ _ hi, point_take _ _ hi]
        exact List.map_congr_left fun k hk ↦ hx _ (h8 k) (lt_of_le_of_lt (by
          rcases (show k ≤ i by simp at hk; omega).lt_or_eq with hk | rfl
          · exact (rowAt_lt hR.packs hk).le
          · rfl) h1)
      simp only [hp, hx _ (by have := h8 i; omega) h2, hs _ (by have := h8 i; omega) h2]

/-- **The verifier's state depends only on the challenges and messages before it.** -/
theorem rowState_congr (hR : R.Fits) {x' : List E} {sent' : ℕ → List E} (i : ℕ) (hi : i ≤ R.packs.rowVars)
    (hx : ∀ c < R.packs.rowAt i, x'.getD c 0 = x.getD c 0) (hs : ∀ c < R.packs.rowAt i, sent' c = sent c) :
    R.rowState x' sent' t0 i = R.rowState x sent t0 i :=
  R.rowState_congr_rows x sent t0 hR i hi (fun c _ hc ↦ hx c hc) fun c _ hc ↦ hs c hc

/-- **The target is the claim** at the challenges `x` of the rows, after each row round and each cover. -/
def RowWon (L : ℕ) : Prop :=
  ∀ i ≤ R.packs.rowVars,
    (L = R.packs.rowAt i →
      (R.rowState x sent t0 i).1 = R.claim i (rowPoint R.packs x i) (R.rowState x sent t0 i).2) ∧
    (i < R.packs.rowVars → L = R.packs.rowAt i + 1 → (R.packs.tables.find? (·.rowVars == i + 1)).isSome →
      (R.half x sent t0 i).1 = R.claim i (rowPoint R.packs x (i + 1)) (R.half x sent t0 i).2)

theorem rowWon_at (hR : R.Fits) {i : ℕ} (hi : i ≤ R.packs.rowVars) : R.RowWon x sent t0 (R.packs.rowAt i) ↔
    (R.rowState x sent t0 i).1 = R.claim i (rowPoint R.packs x i) (R.rowState x sent t0 i).2 := by
  refine ⟨fun h ↦ (h i hi).1 rfl, fun h j _ ↦ ⟨fun hij ↦ ?_, fun _ hij hc ↦ ?_⟩⟩
  · obtain rfl : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd hij (rowAt_lt hR.packs h').ne
      · exact h'
      · exact absurd hij (rowAt_lt hR.packs h').ne'
    exact h
  · exfalso
    have hs := rowAt_succ hR.packs j
    rw [hc] at hs
    rcases le_or_gt i j with h' | h'
    · have := rowAt_le hR.packs h'
      omega
    · have := rowAt_le hR.packs (show j + 1 ≤ i by omega)
      simp at hs
      omega

/-- **`RowWon` at `L` reads only the messages before `L`.** -/
theorem rowWon_congr (hR : R.Fits) {sent' : ℕ → List E} {L : ℕ} (hs : ∀ c < L, sent' c = sent c) :
    R.RowWon x sent' t0 L ↔ R.RowWon x sent t0 L := by
  have hst (i : ℕ) (hi : i ≤ R.packs.rowVars) (h : R.packs.rowAt i ≤ L) :
      R.rowState x sent' t0 i = R.rowState x sent t0 i :=
    R.rowState_congr x sent t0 hR i hi (fun _ _ ↦ rfl) fun c hc ↦ hs c (by omega)
  refine forall₂_congr fun i hi ↦ and_congr (imp_congr_right fun h ↦ by rw [hst i hi h.ge]) ?_
  refine imp_congr_right fun _ ↦ imp_congr_right fun h ↦ imp_congr_right fun _ ↦ ?_
  rw [half, half, hst i hi (by omega), hs _ (by omega)]

open Classical in
/-- **A false claim in the rows stays false at all but `3` challenges.** -/
theorem card_rowWon (hR : R.Fits) {sent' : E → ℕ → List E} (hs : ∀ y, ∀ c ≤ x.length, sent' y c = sent c)
    (hL : x.length < R.packs.rowAt R.packs.rowVars) (hn : ¬R.RowWon x sent t0 x.length) :
    (univ.filter fun y : E ↦ R.RowWon (x ++ [y]) (sent' y) t0 (x.length + 1)).card ≤ 3 := by
  obtain ⟨i, hi, h⟩ : ∃ i ≤ R.packs.rowVars,
      (x.length = R.packs.rowAt i ∧
        (R.rowState x sent t0 i).1 ≠ R.claim i (rowPoint R.packs x i) (R.rowState x sent t0 i).2) ∨
      (i < R.packs.rowVars ∧ x.length = R.packs.rowAt i + 1 ∧
        (R.packs.tables.find? (·.rowVars == i + 1)).isSome ∧
        (R.half x sent t0 i).1 ≠ R.claim i (rowPoint R.packs x (i + 1)) (R.half x sent t0 i).2) := by
    by_contra hall
    push Not at hall
    exact hn fun i hi ↦ ⟨fun h ↦ (hall i hi).1 h, fun h1 h2 h3 ↦ (hall i hi).2 h1 h2 h3⟩
  have hsucc := rowAt_succ hR.packs i
  have hx (y : E) {c : ℕ} (hc : c < x.length) : (x ++ [y]).getD c 0 = x.getD c 0 := List.getD_append _ _ _ _ hc
  have hlast (y : E) : (x ++ [y]).getD x.length 0 = y := by simp
  have hle : R.packs.rowAt i ≤ x.length := by omega
  have hst (y : E) : R.rowState (x ++ [y]) (sent' y) t0 i = R.rowState x sent t0 i :=
    R.rowState_congr x sent t0 hR i hi (fun c hc ↦ hx y (by omega)) (fun c hc ↦ hs y c (by omega))
  have hpt (y : E) : rowPoint R.packs (x ++ [y]) i = rowPoint R.packs x i :=
    List.map_congr_left fun k hk ↦ hx y ((rowAt_lt hR.packs (by simpa using hk)).trans_le hle)
  rcases h with ⟨hL0, hbad⟩ | ⟨hiD, hL1, hc, hbad⟩
  · have hiD : i < R.packs.rowVars := lt_of_le_of_ne hi fun h' ↦ by rw [h'] at hL0; omega
    set st := R.rowState x sent t0 i
    obtain ⟨hdeg, h0, hev⟩ := R.claim_round hR (r := rowPoint R.packs x i) (W := st.2)
      (by rw [rowPoint_length]; exact hiD)
      (fun h' ↦ by rw [rowPoint_length] at h' ⊢; exact (R.rowState_slots x sent t0 hR i hi).2 h')
    rw [rowPoint_length] at h0 hev
    refine (card_le_card fun y hy ↦ ?_).trans
      (card_round_le st.1 (sent (R.packs.rowAt i)) _ 3 (Or.inr rfl) hdeg (h0 ▸ hbad))
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [hev]
    have hy' : (x ++ [y]).getD (R.packs.rowAt i) 0 = y := by rw [← hL0, hlast]
    have hpt' : rowPoint R.packs (x ++ [y]) (i + 1) = rowPoint R.packs x i ++ [y] := by
      rw [rowPoint_succ, hpt, hy']
    have hm : sent' y (R.packs.rowAt i) = sent (R.packs.rowAt i) := hs y _ hle
    cases hf : R.packs.tables.find? (·.rowVars == i + 1) with
    | none =>
      have h' := (hy (i + 1) (by omega)).1 (by rw [hsucc, hf, hL0]; rfl)
      rw [rowState_succ, rowStep_eq, hst, hf] at h'
      dsimp only at h'
      rw [hm, hy', hpt', R.claim_succ hR hf] at h'
      exact h'
    | some t =>
      have h' := (hy i hi).2 hiD (by rw [hL0]) (by rw [hf]; rfl)
      rw [half, hst, hm, hy', hpt'] at h'
      exact h'
  · obtain ⟨t, hf⟩ := Option.isSome_iff_exists.mp hc
    have htm : t ∈ R.packs.tables := List.mem_of_find?_eq_some hf
    have htr : t.rowVars = i + 1 := by simpa using List.find?_some hf
    set r := rowPoint R.packs x (i + 1)
    have hrl : r.length = i + 1 := rowPoint_length _ _ _
    obtain ⟨hW0, hW1⟩ := R.half_slots x sent t0 hR hiD
    refine (card_le_card fun y hy ↦ ?_).trans (R.claim_cover hR htm (hrl.trans htr.symm) (st := R.half x sent t0 i)
      (fun h' ↦ hW0 (hrl ▸ h')) (fun h' ↦ hrl ▸ hW1 (hrl ▸ h')) (sent (R.packs.rowAt i + 1))
      (by rw [hrl, Nat.add_sub_cancel]; exact hbad))
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [hrl]
    have h' := (hy (i + 1) (by omega)).1 (by rw [hsucc, hf, hL1]; rfl)
    have hptS : rowPoint R.packs (x ++ [y]) (i + 1) = r :=
      List.map_congr_left fun k hk ↦ hx y (lt_of_le_of_lt (by
        rcases (show k ≤ i by simp at hk; omega).lt_or_eq with hk | rfl
        · exact (rowAt_lt hR.packs hk).le
        · rfl) (by omega))
    rw [rowState_succ, rowStep_eq, hst, hf] at h'
    dsimp only at h'
    rw [point_take _ _ (show i + 1 ≤ R.packs.rowVars by omega), hptS, hs y _ hle,
      hx y (c := R.packs.rowAt i) (by omega), show R.packs.rowAt i + 1 = x.length from hL1.symm, hlast,
      hs y _ le_rfl] at h'
    rw [show R.packs.rowAt i + 1 = x.length from hL1.symm, half]
    exact h'

/-! ### The slot rounds and the end -/

/-- **A false claim in the slot rounds stays false at all but `2` challenges.** -/
theorem card_slot (hR : R.Fits) {W r s : List E} (hrs : r.length + s.length < R.vars) (message : List E) {c : E}
    (hc : c ≠ (R.slots W r).T s + R.extra.T (r ++ s)) :
    (univ.filter fun y : E ↦
      round c message 2 y = (R.slots W r).T (s ++ [y]) + R.extra.T (r ++ s ++ [y])).card ≤ 2 := by
  refine (card_le_card fun y hy ↦ ?_).trans (card_round_le c message ((R.slots W r).H s + R.extra.H (r ++ s)) 2
    (Or.inl rfl) (natDegree_add_le_of_degree_le (ProdSum.deg_H _ _) (ProdSum.deg_H _ _)) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [eval_add, ProdSum.eval_H, ProdSum.eval_H]
    exact hy
  · rwa [eval_add, eval_add, add_add_add_comm, ← ProdSum.T_eq _ _ (by simp only [slots]; omega),
      ← ProdSum.T_eq _ _ (by rw [hR.extra, List.length_append]; omega)]

theorem slots_full {W r s : List E} (hs : s.length = R.vars - r.length) :
    (R.slots W r).T s = rowValue (fun σ ↦ W.getD σ 0) s * rowValue (foldAll R.word r) s := by
  rw [ProdSum.T_full _ s hs]
  simp [slots, foldAll_zero]

/-- The trace's value at `r ++ s` is its folds at `r`, extended at `s`. -/
theorem traceValue_append (r s : List E) : traceValue R.trace (r ++ s) = rowValue (foldAll R.word r) s := by
  rw [traceValue, rowValue, List.length_append, pow_add, sum_range_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [foldAll_eq_rowValue, rowValue, mul_sum]
  refine sum_congr rfl fun row hrow ↦ ?_
  rw [eqAt_append r s (mem_range.mp hrow), word]
  ring_nf

end JointSum

/-! ## The packed χ argument's transcript -/

variable (packs : Packs) (ch : List E) (msg : ℕ → List E) (c1 : Trace)

/-- The target after `n` folds. -/
def foldTarget (n : ℕ) : E :=
  (List.range n).foldl (fun target k ↦
    let message := (msg (2 + k)).getD 0 0
    target + psi message (folds.getD k 0) + ch.getD (2 + k) 0 * message)
    (roundConstants packs (ch.getD 0 0) (ch.getD 1 0))

/-- The first `n` fold challenges. -/
def lamsOf (n : ℕ) : List E := (List.range n).map fun k ↦ ch.getD (2 + k) 0

/-- **The joint sum of the packed χ argument** at the challenges `ch`, with no other part. -/
def jointOf : JointSum :=
  ⟨packs, packs.rowVars + slotVars, c1, ch.getD 0 0, ch.getD 1 0, lamsOf ch 6, ⟨packs.rowVars + slotVars, 0, 0, 0, 0⟩⟩

/-- The verifier's target and slot weights after the rows. -/
def rowsEnd : E × List E := (jointOf packs ch c1).rowState ch msg (foldTarget packs ch msg 6) packs.rowVars

/-- The challenge of slot round `j`. -/
def slotAt (j : ℕ) : ℕ := 8 + packs.rowVars + packs.tables.length + j

/-- The first `j` slot challenges. -/
def slotPt (j : ℕ) : List E := (List.range j).map fun k ↦ ch.getD (slotAt packs k) 0

/-- The target after the rows and `j` slot rounds. -/
def slotTarget (j : ℕ) : E :=
  (List.range j).foldl (fun target k ↦ round target (msg (slotAt packs k)) 2 (ch.getD (slotAt packs k) 0))
    (rowsEnd packs ch msg c1).1

theorem verify_eq (value : E) : verifyPacked packs msg ch value =
    (slotTarget packs ch msg c1 slotVars + sum (2 ^ slotVars) (fun σ ↦ (rowsEnd packs ch msg c1).2.getD σ 0 *
      eqAt ((point packs ch).drop packs.rowVars) σ) * value == 0) := rfl

theorem point_eq : point packs ch = rowPoint packs ch packs.rowVars ++ slotPt packs ch slotVars := rfl

theorem jointOf_fits (hv : packs.overflow → 3 ≤ packs.log) : (jointOf packs ch c1).Fits :=
  ⟨hv, by simp [jointOf, slotVars], rfl⟩

theorem jointOf_packs : (jointOf packs ch c1).packs = packs := rfl

theorem extra_jointOf (r : List E) : (jointOf packs ch c1).extra.T r = 0 := by simp [jointOf, ProdSum.T]

theorem foldTarget_succ (n : ℕ) : foldTarget packs ch msg (n + 1) =
    foldClaim (folds.getD n 0) (foldTarget packs ch msg n) ((msg (2 + n)).getD 0 0) (ch.getD (2 + n) 0) := by
  simp only [foldTarget, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldClaim]

theorem slotTarget_succ (j : ℕ) : slotTarget packs ch msg c1 (j + 1) =
    round (slotTarget packs ch msg c1 j) (msg (slotAt packs j)) 2 (ch.getD (slotAt packs j) 0) := by
  simp only [slotTarget, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem zip_append_singleton : ∀ (a : List ℕ) (l : List E) (y : E), l.length < a.length →
    a.zip (l ++ [y]) = a.zip l ++ [(a.getD l.length 0, y)]
  | _ :: _, [], _, _ => by simp
  | a0 :: a, b :: l, y, h => by
    rw [List.cons_append, List.zip_cons_cons, zip_append_singleton a l y (by simp at h; omega)]; rfl

theorem foldsOf_append (t : ℕ → E) (l : List E) (y : E) (hl : l.length < 6) :
    foldsOf t (l ++ [y]) = foldBundle (folds.getD l.length 0) (foldsOf t l) y := by
  rw [foldsOf, zip_append_singleton folds l y hl, List.foldl_append]; rfl

theorem folds_getD {n : ℕ} (hn : n < 6) : folds.getD n 0 = 2 ^ (5 - n) := by interval_cases n <;> rfl

/-! ## Prefixes -/

variable (prover : List E → List E)

/-- The prover's messages at the challenges `ch`. Message `i` answers the challenges before it. -/
def msgs (i : ℕ) : List E := prover (ch.take i)

variable {ch} {y : E}

theorem getD_append_lt {j : ℕ} (hj : j < ch.length) : (ch ++ [y]).getD j 0 = ch.getD j 0 :=
  List.getD_append _ _ _ _ hj

theorem getD_append_self : (ch ++ [y]).getD ch.length 0 = y := by simp

theorem msgs_append {i : ℕ} (hi : i ≤ ch.length) : msgs (ch ++ [y]) prover i = msgs ch prover i := by
  simp only [msgs, List.take_append_of_le_length hi]

theorem lamsOf_append {n : ℕ} (hn : 2 + n ≤ ch.length) : lamsOf (ch ++ [y]) n = lamsOf ch n :=
  List.map_congr_left fun k hk ↦ getD_append_lt (by simp only [List.mem_range] at hk; omega)

theorem foldTarget_append {n : ℕ} (hn : 2 + n ≤ ch.length) :
    foldTarget packs (ch ++ [y]) (msgs (ch ++ [y]) prover) n = foldTarget packs ch (msgs ch prover) n := by
  unfold foldTarget
  rw [getD_append_lt (by omega), getD_append_lt (by omega)]
  refine List.foldl_ext _ _ _ fun t k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [getD_append_lt (by omega), msgs_append prover (by omega)]

theorem jointOf_append (h : 8 ≤ ch.length) : jointOf packs (ch ++ [y]) c1 = jointOf packs ch c1 := by
  rw [jointOf, jointOf, getD_append_lt (by omega), getD_append_lt (by omega), lamsOf_append (by omega)]

theorem lamsOf_snoc {n : ℕ} (hn : 2 + n = ch.length) : lamsOf (ch ++ [y]) (n + 1) = lamsOf ch n ++ [y] := by
  have h := lamsOf_append (ch := ch) (y := y) (show 2 + n ≤ ch.length by omega)
  simp only [lamsOf, List.range_succ, List.map_append, List.map_cons, List.map_nil] at h ⊢
  rw [h, hn, getD_append_self]

variable (hv : packs.overflow → 3 ≤ packs.log)
include hv

theorem rowsEnd_append (h : packs.rowAt packs.rowVars ≤ ch.length) :
    rowsEnd packs (ch ++ [y]) (msgs (ch ++ [y]) prover) c1 = rowsEnd packs ch (msgs ch prover) c1 := by
  have h8 : 8 ≤ ch.length := by have := rowAt_le hv (Nat.zero_le packs.rowVars); rw [rowAt_zero] at this; omega
  unfold rowsEnd
  rw [jointOf_append packs c1 h8, foldTarget_append packs prover (by omega)]
  exact (jointOf packs ch c1).rowState_congr ch _ _ (jointOf_fits packs ch c1 hv) _ le_rfl
    (fun c (hc : c < packs.rowAt packs.rowVars) ↦ getD_append_lt (by omega))
    (fun c (hc : c < packs.rowAt packs.rowVars) ↦ msgs_append prover (by omega))

theorem slotTarget_append {j : ℕ} (h : slotAt packs j ≤ ch.length) :
    slotTarget packs (ch ++ [y]) (msgs (ch ++ [y]) prover) c1 j = slotTarget packs ch (msgs ch prover) c1 j := by
  have hrow : packs.rowAt packs.rowVars ≤ ch.length := by rw [rowAt_rowVars hv]; unfold slotAt at h; omega
  unfold slotTarget
  rw [rowsEnd_append packs c1 prover hv hrow]
  refine List.foldl_ext _ _ _ fun t k hk ↦ ?_
  have : slotAt packs k < slotAt packs j := by simp only [List.mem_range] at hk; unfold slotAt; omega
  rw [getD_append_lt (by omega), msgs_append prover (by omega)]

omit hv in
theorem slotPt_snoc {j : ℕ} (h : slotAt packs j = ch.length) :
    slotPt packs (ch ++ [y]) (j + 1) = slotPt packs ch j ++ [y] := by
  simp only [slotPt, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun k hk ↦ getD_append_lt ?_) (by rw [h, getD_append_self])
  simp only [List.mem_range] at hk
  unfold slotAt at h ⊢
  omega

theorem rowPoint_append {i : ℕ} (h : packs.rowAt i ≤ ch.length) :
    rowPoint packs (ch ++ [y]) i = rowPoint packs ch i :=
  List.map_congr_left fun k hk ↦ getD_append_lt (by
    have := rowAt_lt hv (show k < i by simpa using hk)
    omega)

omit hv

/-! ## The claim after each challenge -/

variable (ch)

/-- **`Won`** says that the claim after the challenges `ch` is true: the transition test at `u`, the folds' claims,
the joint sum's claim in the rows (`RowWon`), and in the slot rounds. -/
def Won : Prop :=
  if ch.length = 0 then False
  else if ch.length = 1 then polyV packs c1 (ch.getD 0 0) = 0
  else if ch.length ≤ 8 then
    foldTarget packs ch (msgs ch prover) (ch.length - 2) =
      claimOf (2 ^ (8 - ch.length)) (foldsOf (bundle packs c1 (ch.getD 0 0) (ch.getD 1 0)) (lamsOf ch (ch.length - 2)))
  else if ch.length ≤ packs.rowAt packs.rowVars then
    (jointOf packs ch c1).RowWon ch (msgs ch prover) (foldTarget packs ch (msgs ch prover) 6) ch.length
  else
    slotTarget packs ch (msgs ch prover) c1 (ch.length - slotAt packs 0) =
      ((jointOf packs ch c1).slots (rowsEnd packs ch (msgs ch prover) c1).2 (rowPoint packs ch packs.rowVars)).T
        (slotPt packs ch (ch.length - slotAt packs 0))

variable {ch}

theorem won_one (h : ch.length = 1) : Won packs ch c1 prover ↔ polyV packs c1 (ch.getD 0 0) = 0 := by
  simp only [Won, h, one_ne_zero, ↓reduceIte]

theorem won_fold (h2 : 2 ≤ ch.length) (h8 : ch.length ≤ 8) : Won packs ch c1 prover ↔
    foldTarget packs ch (msgs ch prover) (ch.length - 2) =
      claimOf (2 ^ (8 - ch.length)) (foldsOf (bundle packs c1 (ch.getD 0 0) (ch.getD 1 0))
        (lamsOf ch (ch.length - 2))) := by
  simp only [Won, show ch.length ≠ 0 by omega, show ch.length ≠ 1 by omega, h8, ↓reduceIte]

theorem won_row (h8 : 8 < ch.length) (hd : ch.length ≤ packs.rowAt packs.rowVars) : Won packs ch c1 prover ↔
    (jointOf packs ch c1).RowWon ch (msgs ch prover) (foldTarget packs ch (msgs ch prover) 6) ch.length := by
  simp only [Won, show ch.length ≠ 0 by omega, show ch.length ≠ 1 by omega, show ¬ch.length ≤ 8 by omega, hd,
    ↓reduceIte]

theorem won_slot (h : packs.rowAt packs.rowVars < ch.length) : Won packs ch c1 prover ↔
    slotTarget packs ch (msgs ch prover) c1 (ch.length - slotAt packs 0) =
      ((jointOf packs ch c1).slots (rowsEnd packs ch (msgs ch prover) c1).2 (rowPoint packs ch packs.rowVars)).T
        (slotPt packs ch (ch.length - slotAt packs 0)) := by
  have h8 : 8 ≤ packs.rowAt packs.rowVars := by unfold Packs.rowAt; omega
  simp only [Won, show ch.length ≠ 0 by omega, show ch.length ≠ 1 by omega, show ¬ch.length ≤ 8 by omega,
    show ¬ch.length ≤ packs.rowAt packs.rowVars by omega, ↓reduceIte]

/-! ## Each challenge turns the claim true at a few values -/

/-- The challenges' bounds are `P − 1` for `u`, `39999` for `v`, `1` for each `λ`, `3` for each cubic round and for
each `ξ`, `2` for each slot round. -/
def bound (L : ℕ) : ℕ :=
  if L = 0 then packs.count - 1 else if L = 1 then 39999 else if L < 8 then 1
  else if L < packs.rowAt packs.rowVars then 3 else 2

private theorem add_eq_zero_iff_eq' (a b : E) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

variable {pre : List E}

open Classical

theorem step_u (hv : packs.overflow → 3 ≤ packs.log)
    (hwrong : ∃ c < packs.tableCalls, output packs c1 c ≠ keccakF1600 (input packs c1 c)) (hL : pre.length = 0) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ packs.count - 1 := by
  obtain rfl := List.length_eq_zero_iff.mp hL
  obtain ⟨p, hp, j, hj, l, hl, z, hz, hres⟩ := exists_res_ne packs c1 hv hwrong
  refine (card_le_card fun y hy ↦ ?_).trans (card_u_le packs c1 hp hj hl hz hres)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_one packs c1 prover (by simp)] at hy
  simpa using hy

theorem step_v (hv : packs.overflow → 3 ≤ packs.log) (hL : pre.length = 1) (hn : ¬Won packs pre c1 prover) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ 39999 := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hL
  rw [won_one packs c1 prover hL] at hn
  refine (card_le_card fun y hy ↦ ?_).trans (card_v_le packs c1 hn)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_fold packs c1 prover (by simp) (by simp)] at hy
  rw [frobeniusForm packs hv c1, add_eq_zero_iff_eq']
  simpa [foldTarget, lamsOf, foldsOf] using hy

/-- The claim after a fold, from the claim before it. -/
theorem won_fold_pre {n : ℕ} (hL : pre.length = 2 + n) (hn6 : n < 6) :
    Won packs pre c1 prover ↔ foldTarget packs pre (msgs pre prover) n =
      claimOf (2 * 2 ^ (5 - n)) (foldsOf (bundle packs c1 (pre.getD 0 0) (pre.getD 1 0)) (lamsOf pre n)) := by
  rw [won_fold packs c1 prover (by omega) (by omega), hL, show 2 + n - 2 = n by omega,
    show 8 - (2 + n) = 1 + (5 - n) by omega, pow_add, pow_one]

theorem won_fold_snoc {n : ℕ} (hL : pre.length = 2 + n) (hn6 : n < 6) :
    Won packs (pre ++ [y]) c1 prover ↔
      foldClaim (2 ^ (5 - n)) (foldTarget packs pre (msgs pre prover) n) ((msgs pre prover (2 + n)).getD 0 0) y =
        claimOf (2 ^ (5 - n))
          (foldBundle (2 ^ (5 - n)) (foldsOf (bundle packs c1 (pre.getD 0 0) (pre.getD 1 0)) (lamsOf pre n)) y) := by
  rw [won_fold packs c1 prover (by simp; omega) (by simp; omega)]
  simp only [List.length_append, List.length_singleton, hL, show 2 + n + 1 - 2 = n + 1 by omega,
    show 8 - (2 + n + 1) = 5 - n by omega]
  rw [foldTarget_succ, foldTarget_append packs prover (by omega), msgs_append prover (by omega),
    show 2 + n = pre.length from hL.symm, getD_append_self, lamsOf_snoc hL.symm, getD_append_lt (by omega),
    getD_append_lt (by omega), foldsOf_append _ _ _ (by simp [lamsOf]; omega),
    show (lamsOf pre n).length = n by simp [lamsOf], hL, folds_getD hn6]

theorem step_fold (h2 : 2 ≤ pre.length) (h8 : pre.length < 8) (hn : ¬Won packs pre c1 prover) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ 1 := by
  obtain ⟨n, hn6, hL⟩ : ∃ n, n < 6 ∧ pre.length = 2 + n := ⟨pre.length - 2, by omega, by omega⟩
  rw [won_fold_pre packs c1 prover hL hn6] at hn
  refine (card_le_card fun y hy ↦ ?_).trans (card_foldBad_le_one (2 ^ (5 - n))
    (by interval_cases n <;> norm_num) _ _ ((msgs pre prover (2 + n)).getD 0 0) hn)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact (won_fold_snoc packs c1 prover hL hn6).mp hy

/-- After the folds the claim is the rows' sum, the joint sum's claim before the rows. -/
theorem won_eight (hv : packs.overflow → 3 ≤ packs.log) (hL : pre.length = 8) : Won packs pre c1 prover ↔
    (jointOf packs pre c1).RowWon pre (msgs pre prover) (foldTarget packs pre (msgs pre prover) 6) pre.length := by
  have hR := jointOf_fits packs pre c1 hv
  have h0 := (jointOf packs pre c1).rowWon_at pre (msgs pre prover) (foldTarget packs pre (msgs pre prover) 6) hR
    (Nat.zero_le _)
  simp only [jointOf_packs, rowAt_zero, JointSum.rowState, List.range_zero, List.foldl_nil, rowPoint, List.map_nil,
    (jointOf packs pre c1).claim_start hR, extra_jointOf, add_zero] at h0
  have hf := foldsEnd packs c1 (pre.getD 0 0) (pre.getD 1 0) (lamsOf pre 6) (by simp [lamsOf])
  rw [won_fold packs c1 prover (by omega) hL.le, hL, h0, show 8 - 2 = 6 from rfl, Nat.sub_self, pow_zero]
  simp only [claimOf, sum_range_one, psi, ↓reduceIte, hf]
  rfl

theorem step_row (hv : packs.overflow → 3 ≤ packs.log) (h8 : 8 ≤ pre.length)
    (hd : pre.length < packs.rowAt packs.rowVars) (hn : ¬Won packs pre c1 prover) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ 3 := by
  set R := jointOf packs pre c1
  have hn' : ¬R.RowWon pre (msgs pre prover) (foldTarget packs pre (msgs pre prover) 6) pre.length := by
    rcases h8.lt_or_eq with h8 | h8
    · rwa [won_row packs c1 prover h8 hd.le] at hn
    · rwa [won_eight packs c1 prover hv h8.symm] at hn
  refine (card_le_card fun y hy ↦ ?_).trans (R.card_rowWon pre (msgs pre prover) _ (jointOf_fits packs pre c1 hv)
    (sent' := fun y ↦ msgs (pre ++ [y]) prover) (fun y c hc ↦ msgs_append prover hc) hd hn')
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_row packs c1 prover (by simp; omega) (by simp; omega), jointOf_append packs c1 h8,
    foldTarget_append packs prover (by omega), List.length_append, List.length_singleton] at hy
  exact hy

theorem step_slot (hv : packs.overflow → 3 ≤ packs.log) (h1 : packs.rowAt packs.rowVars ≤ pre.length)
    (h2 : pre.length < packs.rowAt packs.rowVars + slotVars) (hn : ¬Won packs pre c1 prover) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ 2 := by
  have hrow := rowAt_rowVars hv
  have hD : 10 ≤ packs.rowVars := by
    obtain ⟨t, ht, hc⟩ := exists_cut hv
    have := (bWords_fits hv).2.2
    have := (mem_tables hv ht).2.1
    simp only [Packs.callVars] at *
    omega
  have h8 : 8 ≤ pre.length := by omega
  have hR := jointOf_fits packs pre c1 hv
  have hs0' : slotAt packs 0 = packs.rowAt packs.rowVars := by unfold slotAt; omega
  have hs0 : slotAt packs 0 ≤ pre.length := by omega
  set j := pre.length - slotAt packs 0
  have hj : slotAt packs j = pre.length := by simp only [j, slotAt] at hs0 ⊢; omega
  have hn' : slotTarget packs pre (msgs pre prover) c1 j ≠
      ((jointOf packs pre c1).slots (rowsEnd packs pre (msgs pre prover) c1).2 (rowPoint packs pre packs.rowVars)).T
        (slotPt packs pre j) + (jointOf packs pre c1).extra.T (rowPoint packs pre
          packs.rowVars ++ slotPt packs pre j) := by
    rw [extra_jointOf, add_zero]
    rcases h1.lt_or_eq with h1 | h1
    · rwa [won_slot packs c1 prover h1] at hn
    · have h0 := (jointOf packs pre c1).rowWon_at pre (msgs pre prover) (foldTarget packs pre (msgs pre prover) 6) hR
        (i := packs.rowVars) le_rfl
      have hc := (jointOf packs pre c1).claim_end hR
      simp only [jointOf_packs] at hc h0
      rw [hc, extra_jointOf, add_zero] at h0
      rw [won_row packs c1 prover (by omega) h1.ge, ← h1, h0] at hn
      have hj0 : j = 0 := by simp only [j, slotAt] at hs0 ⊢; omega
      simpa [hj0, slotTarget, slotPt, rowsEnd] using hn
  refine (card_le_card fun y hy ↦ ?_).trans ((jointOf packs pre c1).card_slot hR
    (by rw [rowPoint_length]; simp only [slotPt, List.length_map, List.length_range, jointOf]; omega)
    (msgs pre prover (slotAt packs j)) hn')
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_slot packs c1 prover (by simp; omega), List.length_append, List.length_singleton,
    show pre.length + 1 - slotAt packs 0 = j + 1 by omega, slotTarget_succ,
    slotTarget_append packs c1 prover hv hj.le, msgs_append prover hj.le, hj, getD_append_self,
    slotPt_snoc packs hj, jointOf_append packs c1 h8, rowsEnd_append packs c1 prover hv h1,
    rowPoint_append packs hv h1] at hy
  rw [extra_jointOf, add_zero, hj]
  exact hy

theorem step (hv : packs.overflow → 3 ≤ packs.log)
    (hwrong : ∃ c < packs.tableCalls, output packs c1 c ≠ keccakF1600 (input packs c1 c))
    (hL : pre.length ≤ packs.rowAt packs.rowVars + 2) (hn : ¬Won packs pre c1 prover) :
    (univ.filter fun y : E ↦ Won packs (pre ++ [y]) c1 prover).card ≤ bound packs pre.length := by
  unfold bound
  split_ifs with h0 h1 h8 hd
  · exact step_u packs c1 prover hv hwrong h0
  · exact step_v packs c1 prover hv h1 hn
  · exact step_fold packs c1 prover (by omega) h8 hn
  · exact step_row packs c1 prover hv (by omega) hd hn
  · exact step_slot packs c1 prover hv (by omega) (by simp [slotVars]; omega) hn

/-! ## The bound -/

theorem sum_bound (hv : packs.overflow → 3 ≤ packs.log) :
    ∑ L ∈ range (packs.rowAt packs.rowVars + 2 + 1), bound packs L = soundnessError packs := by
  have hrow := rowAt_rowVars hv
  rw [show packs.rowAt packs.rowVars + 2 + 1 = 8 + (packs.rowVars + packs.tables.length) + 3 by omega, sum_range_add,
    sum_range_add, sum_congr rfl fun k hk ↦ show bound packs (8 + k) = 3 by
      simp only [mem_range] at hk; simp only [bound]; split_ifs <;> omega,
    sum_congr rfl fun k hk ↦ show bound packs (8 + (packs.rowVars + packs.tables.length) + k) = 2 by
      simp only [bound]; split_ifs <;> omega]
  simp [sum_range_succ, bound, soundnessError, folds, slotVars]
  omega

open Classical in
theorem pr_mono (n : ℕ) (P Q : List E → Prop) (h : ∀ ch : List E, ch.length = n → P ch → Q ch) :
    Pr{let c ← Pi1.Rounds.draws E n}[P c] ≤ Pr{let c ← Pi1.Rounds.draws E n}[Q c] := by
  rw [prEvent_draws_card, prEvent_draws_card]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (card_le_card fun v hv ↦ ?_)) _
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact h _ (List.length_ofFn) hv

/-- **A full transcript is accepted exactly when its claim is true.** -/
theorem won_iff_accepts (hv : packs.overflow → 3 ≤ packs.log) {ch : List E} (hlen : ch.length = packs.challenges) :
    Won packs ch c1 prover ↔ accepts packs c1 prover ch := by
  have hrow := rowAt_rowVars hv
  set R := jointOf packs ch c1
  have hj : ch.length - slotAt packs 0 = slotVars := by rw [hlen, Packs.challenges]; simp [slotAt, slotVars]; omega
  have hs : (slotPt packs ch slotVars).length = R.vars - (rowPoint packs ch packs.rowVars).length := by
    simp [slotPt, rowPoint_length, R, jointOf]
  have hw : ∀ W : List E, sum (2 ^ slotVars) (fun σ ↦ W.getD σ 0 * eqAt ((point packs ch).drop packs.rowVars) σ) =
      rowValue (fun σ ↦ W.getD σ 0) (slotPt packs ch slotVars) := fun W ↦ by
    rw [sum_eq, point_eq, List.drop_left' (rowPoint_length _ _ _), rowValue, show (slotPt packs ch slotVars).length =
      slotVars by simp [slotPt]]
    exact sum_congr rfl fun σ _ ↦ mul_comm _ _
  rw [won_slot packs c1 prover (by rw [hlen, Packs.challenges]; omega), hj, R.slots_full hs, accepts, verify_eq,
    beq_iff_eq, hw, add_eq_zero_iff_eq', point_eq, show c1 = R.trace from rfl, R.traceValue_append]
  rfl

/-- **The packed χ argument is sound.** -/
theorem keccakSound : KeccakSound := by
  intro packs c1 prover hv hwrong
  have hn : packs.challenges = packs.rowAt packs.rowVars + 2 + 1 := by
    rw [Pi1.Proof.rowAt_rowVars hv, Packs.challenges]; omega
  calc Pr{let draws ← Pi1.Rounds.draws E packs.challenges}[accepts packs c1 prover draws]
      ≤ Pr{let draws ← Pi1.Rounds.draws E packs.challenges}[Pi1.Proof.Won packs draws c1 prover] :=
        Pi1.Proof.pr_mono _ _ _ fun _ hch hacc ↦ (Pi1.Proof.won_iff_accepts packs c1 prover hv hch).mpr hacc
    _ ≤ ((∑ i ∈ range (packs.rowAt packs.rowVars + 2 + 1), Pi1.Proof.bound packs i : ℕ) : ℝ≥0∞) /
          (Fintype.card E : ℝ≥0∞) := by
        rw [hn]
        exact Pi1.Proof.prob_won_le _ _ _ (by simp [Pi1.Proof.Won]) fun _ hL hw ↦
          Pi1.Proof.step packs c1 prover hv hwrong hL hw
    _ = soundnessError packs / (Fintype.card E : ℝ≥0∞) := by rw [Pi1.Proof.sum_bound packs hv]

/-! ## The phases' statements -/

theorem residualSound : PackedSound := packedSound_of_residual

theorem foldSound : FoldSound := card_foldBad_le_one

theorem cubicRoundSound : CubicRoundSound := fun claim message H hH h ↦
  card_round_le claim message H 3 (Or.inr rfl) hH h

theorem coverSound : CoverSound := card_cover_le

theorem slotRoundSound : SlotRoundSound := fun claim message H hH h ↦
  card_round_le claim message H 2 (Or.inl rfl) hH h

end Pi1.Proof

end
