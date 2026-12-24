-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/{Weights,Align,Eval}.lean (`inner_colPoly`, `inner_slot`, `evOf`,
-- `holds_of_diffs`) and b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/{Weights,Ev}.lean, on `weightAtE`'s
-- contributions (`Pi1.Ids.Weight`) and `StackLayout.new`'s blocks.
module

public import Pi1.Ids.RingIn
public import Pi1.Ids.BPolys

@[expose] public section

/-!
# A term's reading against its stack is its column's claim

* **The layouts** (`new_blocks`): every block of `StackLayout.new` is aligned to its size, inside the stack, of a
  limb below `3`; where a column has one size in its columns (`Consistent`), all its limbs have it (`new_limbs_vars`).
* **A term's weight against a zero-extended stack** (`inner_row`): an untwisted term on a column `col` at a point `q`
  of at least `col`'s variables reads `Σ_limbs scale · Σ_x eq(q, x) C(offset + x)`, its column's claim at any point
  of polynomials agreeing with `q` at `t` (`colPoly`); a `q_flock` slot `j` at `y` (`inner_slot`) reads `q_flock`'s
  claim at `(bits(j), y)`.
* **`evAt`**: what the differences read a column at a point as (its term's weight at the merged point against the
  commitment's stack); where the differences vanish, every untwisted relation on one commitment holds under it
  (`holds_of_diffs`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Finset Polynomial

/-! ## `StackLayout.new`'s blocks -/

/-- `StackLayout::new`'s pieces before the sort. -/
def rawPieces (columns : List (Column × ℕ × Bool)) : List (Column × ℕ × ℕ) :=
  columns.flatMap fun (column, vars, eValued) ↦
    (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)

theorem piecesOf_perm (columns : List (Column × ℕ × Bool)) : (piecesOf columns).Perm (rawPieces columns) :=
  List.mergeSort_perm _ _

theorem piecesOf_sorted (columns : List (Column × ℕ × Bool)) :
    (piecesOf columns).Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) := by
  have := List.pairwise_mergeSort (le := fun a b : Column × ℕ × ℕ ↦ decide (a.2.2 ≥ b.2.2))
    (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (rawPieces columns)
  exact this.imp fun h ↦ by simpa using h

theorem mem_rawPieces {columns : List (Column × ℕ × Bool)} {x : Column × ℕ × ℕ} (h : x ∈ rawPieces columns) :
    ∃ e ∈ columns, e.1 = x.1 ∧ e.2.1 = x.2.2 ∧ x.2.1 < 3 := by
  obtain ⟨⟨c, v, ev⟩, he, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  refine ⟨_, he, rfl, rfl, ?_⟩
  have := List.mem_range.mp hk
  show k < 3
  split_ifs at this <;> omega

/-- **Every block of `StackLayout.new`** is aligned to its size, inside the stack, and of a limb below `3`. -/
theorem new_blocks (columns : List (Column × ℕ × Bool)) :
    ∀ b ∈ (StackLayout.new columns).blocks, 2 ^ b.2.2.1 ∣ b.2.2.2 ∧
      b.2.2.2 + 2 ^ b.2.2.1 ≤ 2 ^ (StackLayout.new columns).vars ∧ b.2.1 < 3 ∧
      ∃ e ∈ columns, e.1 = b.1 ∧ e.2.1 = b.2.2.1 := by
  intro b hb
  rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
  have hnew : (StackLayout.new columns).blocks = B ∧
      (StackLayout.new columns).vars = max (Spec.Pi1.log2Ceil (max total 2)) minVariables := by
    rw [stackLayout_new_eq, hR]
    exact ⟨rfl, rfl⟩
  rw [hnew.1] at hb
  rw [hnew.2]
  have hproj := fold_proj (piecesOf columns) ([], 0)
  rw [hR] at hproj
  simp only [List.map_nil, List.nil_append] at hproj
  have hpm : (b.1, b.2.1, b.2.2.1) ∈ piecesOf columns := by
    rw [← hproj]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨e, he, h1, h2, h3⟩ := mem_rawPieces ((piecesOf_perm columns).subset hpm)
  refine ⟨?_, ?_, h3, e, he, h1, h2⟩
  · have h := fold_aligned (piecesOf columns) ([], 0) (piecesOf_sorted columns) (by simp) b (by rw [hR]; exact hb)
    rcases h with h | h
    · simp at h
    · exact h
  · have h := fold_inside (piecesOf columns) ([], 0) (by simp) b (by rw [hR]; exact hb)
    rw [hR] at h
    have h2 := le_two_pow_log2Ceil (max total 2) (le_max_right _ _)
    have h3 : 2 ^ Spec.Pi1.log2Ceil (max total 2) ≤
        2 ^ max (Spec.Pi1.log2Ceil (max total 2)) minVariables :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : total ≤ max total 2 := le_max_left _ _
    exact h.trans (h4.trans (h2.trans h3))

/-- **A layout's blocks are aligned, inside, of limbs below `3`.** -/
def Aligned (L : StackLayout) : Prop :=
  ∀ b ∈ L.blocks, 2 ^ b.2.2.1 ∣ b.2.2.2 ∧ b.2.2.2 + 2 ^ b.2.2.1 ≤ 2 ^ L.vars ∧ b.2.1 < 3

theorem aligned_new (columns : List (Column × ℕ × Bool)) : Aligned (StackLayout.new columns) :=
  fun b hb ↦ let h := new_blocks columns b hb; ⟨h.1, h.2.1, h.2.2.1⟩

theorem aligned_layoutOf (S : Shape) (c : Commitment) : Aligned (layoutOf S c) := by
  obtain ⟨X, hX⟩ := layoutOf_new S c
  rw [hX]; exact aligned_new X

/-- **One size a column** in a stack's columns. -/
def Consistent (columns : List (Column × ℕ × Bool)) : Prop :=
  ∀ a ∈ columns, ∀ b ∈ columns, a.1 = b.1 → a.2.1 = b.2.1

theorem mem_limbs {L : StackLayout} {col : Column} {x : ℕ × ℕ × ℕ} (h : x ∈ L.limbs col) :
    (col, x.1, x.2.1, x.2.2) ∈ L.blocks := by
  simp only [StackLayout.limbs, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨c, l, v, o⟩, ⟨hb, hc⟩, rfl⟩ := h
  simp only [beq_iff_eq] at hc
  subst hc
  exact hb

/-- **A column's limbs have its size**, where it has one in the columns. -/
theorem new_limbs_vars {columns : List (Column × ℕ × Bool)} (hc : Consistent columns) {col : Column} {v : ℕ}
    {ev : Bool} (hm : (col, v, ev) ∈ columns) : ∀ x ∈ (StackLayout.new columns).limbs col, x.2.1 = v := by
  intro x hx
  obtain ⟨-, -, -, e, he, h1, h2⟩ := new_blocks columns _ (mem_limbs hx)
  exact h2.symm.trans (hc e he _ hm h1)

theorem lv_of_vars {L : StackLayout} {col : Column} {v : ℕ} (h : ∀ x ∈ L.limbs col, x.2.1 = v) : lv L col ≤ v := by
  unfold lv
  rcases hl : L.limbs col with _ | ⟨x, l⟩
  · simp
  · simp [h x (by rw [hl]; exact List.mem_cons_self)]

theorem limbs_lv {L : StackLayout} {col : Column} {v : ℕ} (h : ∀ x ∈ L.limbs col, x.2.1 = v) :
    ∀ x ∈ L.limbs col, x.2.1 = lv L col := by
  intro x hx
  unfold lv
  rcases hl : L.limbs col with _ | ⟨y, l⟩
  · rw [hl] at hx; simp at hx
  · simp [h x hx, h y (by rw [hl]; exact List.mem_cons_self)]

/-! ## A term's weight against a stack -/

/-- **A term's weight at a cube point** is its contribution. -/
theorem termW_eq (L : StackLayout) (hL : LimbsSmall L) (rm : List E) (V : ℕ) (hV : V ≤ 64) (col : Column)
    (pt : List E) (tw u : ℕ) : termW L rm V col pt tw u = contrib (bitsE u V) rm L col pt tw 1 := by
  unfold termW
  rw [weightAtE_eq _ L _ 0 rm (by rw [bitsE_length']; exact hV) hL]
  simp

theorem limbScale_eq (x : ℕ × ℕ × ℕ) (h : x.1 < 3) : limbScale x.1 = limbSc x := by
  unfold limbScale limbSc
  split_ifs
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [limbBasisE]; omega), getElem!_pos limbBasisE x.1
      (by simp [limbBasisE]; omega)]

theorem sum_list_comm {α : Type} (s : Finset ℕ) (l : List α) (g : ℕ → α → E) :
    ∑ u ∈ s, (l.map (g u)).sum = (l.map fun x ↦ ∑ u ∈ s, g u x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- An aligned offset inside the stack is its own block's base. -/
theorem base_eq {off v V : ℕ} (hal : 2 ^ v ∣ off) (hin : off + 2 ^ v ≤ 2 ^ V) : off % 2 ^ V / 2 ^ v * 2 ^ v = off := by
  have hlt : off < 2 ^ V := by have := Nat.two_pow_pos v; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.div_mul_cancel hal]

/-- **A row's eq product on a block** is the cube's eq at the block's row. -/
theorem rowProd_block {V v off x : ℕ} (hal : 2 ^ v ∣ off) (hin : off + 2 ^ v ≤ 2 ^ V) (hx : x < 2 ^ v)
    (q : List E) (hq : v ≤ q.length) (hvV : v ≤ V) :
    rowProd (bitsE (off + x) V) q v = cubeEq q v x := by
  have hu : off + x < 2 ^ V := by omega
  rw [rowProd_eq (bitsE_length' _ _), cubeEq]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkv := Finset.mem_range.mp hk
  rw [oprF, ite_eq_left (by omega), bitsE_getD_lt _ _ _ hu,
    bitN_block off x v k (Nat.mod_eq_zero_of_dvd hal) hx hkv, getElem!_pos q k (by omega),
    ← List.getD_eq_getElem _ 0 (by omega), bitN]
  ring

/-- **An untwisted term's reading on its stack is its column's claim** at a point of polynomials agreeing with the
term's point at `t`, for a column whose limbs share its variables, at most the point's. -/
theorem inner_row (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (hLV : L.vars ≤ V) (hA : Aligned L) (rm : List E)
    (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (hv : ∀ b ∈ L.limbs col, b.2.1 = lv L col) (C : Stk)
    (q : List E) (hq : lv L col ≤ q.length) (P : ℕ → Polynomial E) (t : E)
    (hP : ∀ l < lv L col, (P l).eval t = q.getD l 0) :
    ∑ u ∈ range (2 ^ V), contrib (bitsE u V) rm L col q 0 1 * stE C L.vars u = (colPoly L C col P).eval t := by
  have hlvV : lv L col ≤ V := by
    unfold lv
    rcases hl : L.limbs col with _ | ⟨x, l⟩
    · simp
    · obtain ⟨-, hb, -⟩ := hA _ (mem_limbs (show x ∈ L.limbs col by rw [hl]; exact List.mem_cons_self))
      dsimp only at hb
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      have h2 := Nat.pow_le_pow_right (n := 2) (by norm_num) hLV
      have : 2 ^ x.2.1 ≤ 2 ^ V := by omega
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hrow : ∀ u, contrib (bitsE u V) rm L col q 0 1 = rowProd (bitsE u V) q (lv L col) *
      ((L.limbs col).map (fun x ↦ limbSc x * selT (bitsE u V) (lv L col) x.2.2 64)).sum := by
    intro u
    rw [contrib_row _ _ _ _ _ _ _ hcol, rowVal, ite_eq_right (by decide), sqIter, one_mul, partSum]
    exact congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun x _ ↦ limbVal_eq _ _ _ _))
  simp only [hrow]
  have e1 : ∀ u, rowProd (bitsE u V) q (lv L col) *
      ((L.limbs col).map fun x ↦ limbSc x * selT (bitsE u V) (lv L col) x.2.2 64).sum * stE C L.vars u =
      ((L.limbs col).map fun x ↦ limbSc x * (rowProd (bitsE u V) q (lv L col) *
        selT (bitsE u V) (lv L col) x.2.2 64 * stE C L.vars u)).sum := by
    intro u
    rw [mul_assoc, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun x _ ↦ by ring)
  simp only [e1]
  rw [sum_list_comm]
  unfold colPoly
  rw [eval_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  obtain ⟨hal, hin, hl3⟩ := hA _ (mem_limbs hx)
  have hxv := hv x hx
  rw [hxv] at hal hin
  have hin' : x.2.2 + 2 ^ lv L col ≤ 2 ^ V := hin.trans (Nat.pow_le_pow_right (by norm_num) hLV)
  simp only [Function.comp, ← Finset.mul_sum]
  rw [Polynomial.eval_mul, eval_C, limbScale_eq x hl3]
  congr 1
  rw [block_sum V (lv L col) x.2.2 hlvV (by omega), base_eq hal hin', hxv,
    eval_mlP _ _ P t q hP]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [rowProd_block hal hin' (Finset.mem_range.mp hy) q hq hlvV]

/-- **A `q_flock` slot's reading on `C1`** at `y`: `q_flock`'s claim at `(bits(j), y)`, `q_flock` one aligned block
of `qv ≥ |y|` variables. -/
theorem inner_slot (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (hLV : L.vars ≤ V) (rm : List E) (j : ℕ) (C : Stk)
    (y : List E) (qv off : ℕ) (hlimbs : L.limbs .qflock = [(0, qv, off)]) (hal : 2 ^ qv ∣ off)
    (hin : off + 2 ^ qv ≤ 2 ^ L.vars) (hy : y.length ≤ qv) (P : ℕ → Polynomial E) (t : E)
    (hP : ∀ l < qv, (P l).eval t = if l < qv - y.length then (if j.testBit l then 1 else 0)
      else y.getD (l - (qv - y.length)) 0) :
    ∑ u ∈ range (2 ^ V), contrib (bitsE u V) rm L (.qflockSlot j) y 0 1 * stE C L.vars u =
      (colPoly L C .qflock P).eval t := by
  have hqv : lv L .qflock = qv := by simp [lv, hlimbs]
  have hin' : off + 2 ^ qv ≤ 2 ^ V := hin.trans (Nat.pow_le_pow_right (by norm_num) hLV)
  have hqV : qv ≤ V := by
    have : 2 ^ qv ≤ 2 ^ V := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  set sb := qv - y.length with hsb
  have hc : ∀ u, contrib (bitsE u V) rm L (.qflockSlot j) y 0 1 * stE C L.vars u =
      (rowFromProd (bitsE u V) y sb * bitsV (bitsE u V) j sb) * selT (bitsE u V) qv off 64 * stE C L.vars u := by
    intro u
    simp only [contrib, slotG, partSum, hlimbs, hqv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, limbVal, ↓reduceIte, one_mul]
    ring
  simp only [hc]
  rw [block_sum V qv off hqV (by omega), base_eq hal hin']
  unfold colPoly
  rw [hlimbs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, limbScale, ↓reduceIte, map_one,
    one_mul]
  set p : List E := (List.range qv).map fun l ↦ (P l).eval t with hp
  have hpl : ∀ l < qv, (P l).eval t = p.getD l 0 := fun l hl ↦ by
    simp [hp, List.getD_eq_getElem?_getD, hl]
  rw [eval_mlP _ _ P t p hpl]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.mp hx
  congr 1
  have hbit : ∀ k < qv, (bitsE (off + x) V).getD k 0 = bitN x k := fun k hk ↦ by
    rw [bitsE_getD_lt _ _ _ (by omega), bitN_block off x qv k (Nat.mod_eq_zero_of_dvd hal) hx' hk]
  rw [rowFromProd_eq (bitsE_length' _ _), bitsV_eq (bitsE_length' _ _), min_eq_left (by omega), cubeEq,
    show qv = sb + y.length by omega, Finset.prod_range_add, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [← hpl k (by omega), hP k (by omega), ite_eq_left hk']
    simp only [bangF, oprF, show k < V by omega, ↓reduceIte, hbit k (by omega), bitN]
    by_cases hj : j.testBit k <;> by_cases hb : x.testBit k <;> simp [hj, hb, CharTwo.add_self_eq_zero]
  · refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    rw [← hpl (sb + n) (by omega), hP (sb + n) (by omega), ite_eq_right (by omega), hbit (sb + n) (by omega), bitN,
      show sb + n - sb = n by omega]
    ring

/-! ## What the differences read -/

section Ev

variable (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E) (vals : List E)

/-- **What the differences read a column at a point as**: the term's weight at its merged point on its
commitment's stack, against the zero-extended stack. -/
noncomputable def evAt (col : Column) (p : List E) : E :=
  ∑ u ∈ range (2 ^ batchV D.shape), termW (layoutOf D.shape col.commitment) (ringMapAt D.κ fd) (batchV D.shape) col
    (mergedPoint (mine (relsAt D s ch fd t vals) col.commitment) p) 0 u *
      stE (stackFor D c1 c2 col.commitment) (layoutOf D.shape col.commitment).vars u

/-- **A relation holds** under a reading of its terms. -/
def RelHolds (ev : Column → List E → E) (r : Relation E) : Prop :=
  (r.terms.map fun tm ↦ tm.coefficient * ev tm.column tm.point).sum = r.value

theorem eq_of_add_eq_zero' {a b : E} (h : a + b = 0) : a = b := by
  have := eq_neg_of_add_eq_zero_left h
  rwa [CharTwo.neg_eq] at this

/-- **The differences, all zero, make every untwisted relation on one commitment hold** under `evAt`. -/
theorem holds_of_diffs (hg : CountsFit D.shape s.2 ∧ FlockGood D.κ fd ∧ ValsFit vals)
    (hd : ∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) (r : Relation E)
    (hr : r ∈ relsAt D s ch fd t vals)
    (hterms : ∀ tm ∈ r.terms, tm.twist = 0 ∧ tm.column.commitment = r.commitment) :
    RelHolds (evAt D s c1 ch fd c2 t vals) r := by
  unfold diffs at hd
  rw [ite_eq_left hg] at hd
  have hcm : r.commitment ∈ commitments := by cases r.commitment <;> simp [commitments]
  have h0 := hd _ (List.mem_map.mpr ⟨r.commitment, hcm, rfl⟩) _
    (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩)
  unfold relDiff at h0
  unfold RelHolds
  refine eq_of_add_eq_zero' (h0 ▸ ?_)
  refine congrArg (· + r.value) (congrArg List.sum (List.map_congr_left fun tm htm ↦ ?_))
  rw [(hterms tm htm).1]
  unfold evAt
  rw [(hterms tm htm).2]

/-- A point some relation on a commitment reads a term at. -/
def IsPt (c : Commitment) (p : List E) : Prop :=
  ∃ r ∈ relsAt D s ch fd t vals, r.commitment = c ∧ ∃ tm ∈ r.terms, tm.point = p

/-- **A column's reading at a point of its commitment's relations** is its claim at a point of polynomials agreeing
with the point at `t`. -/
theorem evAt_row (hV : batchV D.shape ≤ 64) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (p : List E)
    (hp : IsPt D s ch fd t vals col.commitment p)
    (hv : ∀ b ∈ (layoutOf D.shape col.commitment).limbs col, b.2.1 = lv (layoutOf D.shape col.commitment) col)
    (hlen : lv (layoutOf D.shape col.commitment) col ≤ p.length) (P : ℕ → Polynomial E)
    (hP : ∀ l < lv (layoutOf D.shape col.commitment) col, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals col p =
      (colPoly (layoutOf D.shape col.commitment) (stackFor D c1 c2 col.commitment) col P).eval t := by
  obtain ⟨r, hr, hrc, tm, htm, hpt⟩ := hp
  have hpre := mergedPoint_take (mine (relsAt D s ch fd t vals) col.commitment) r
    (List.mem_filter.mpr ⟨hr, by simp [hrc]⟩) tm htm
  rw [hpt] at hpre
  set q := mergedPoint (mine (relsAt D s ch fd t vals) col.commitment) p with hq
  have hql : p.length ≤ q.length := by
    have := congrArg List.length hpre
    simp only [List.length_take] at this
    omega
  unfold evAt
  rw [← hq]
  simp only [termW_eq _ (limbsSmall_of D.shape hV col.commitment) _ _ hV]
  refine inner_row _ hV _ (layoutVars D.shape _) (aligned_layoutOf D.shape _) _ col hcol hv _ q
    (hlen.trans hql) P t fun l hl ↦ ?_
  rw [hP l hl, ← hpre, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega)]

end Ev

end Pi1.Ids

end

/-- info: 'Pi1.Ids.holds_of_diffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.holds_of_diffs

/-- info: 'Pi1.Ids.evAt_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.evAt_row

/-- info: 'Pi1.Ids.inner_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.inner_slot
