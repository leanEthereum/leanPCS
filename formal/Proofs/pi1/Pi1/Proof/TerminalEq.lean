module

public import Pi1.Proof.Terminal
public import Pi1.Proof.PagesLayout

/-!
# The terminal is the dense weights' extensions

A dense weight puts each equation's weight on the row of the word it reads, so read against a table it is the sum
of the weights at the words' rows (`pair_linearWeight`, `pair_productWeight`, `pair_rawWeight`), and its multilinear
extension at `r` is that sum against `eq(r, row)`. These sums are `hSum`, `ownSum` and `rawSum`, which
`conjugate` computes (`Pi1.Proof.Terminal`). The conjugates `φ^k` pass through the weights (`chiWeight_map`,
`rawBitWeight_map`), so **`terminalEq`** holds at every conjugate's factor.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-! ## Pushed weights against a table -/

theorem rowValue_eq_pair (w : ℕ → E) (r : List E) : rowValue w r = pair (2 ^ r.length) (eqAt r) w := rfl

theorem pair_sum {ι : Type*} (n : ℕ) (T : ℕ → E) (S : Finset ι) (F : ι → ℕ → E) :
    pair n T (fun row ↦ ∑ s ∈ S, F s row) = ∑ s ∈ S, pair n T (F s) := by
  simp only [pair, mul_sum]; exact sum_comm

theorem pair_add (n : ℕ) (T f g : ℕ → E) : pair n T (fun row ↦ f row + g row) = pair n T f + pair n T g := by
  simp only [pair, mul_add, sum_add_distrib]

theorem pair_mul (n : ℕ) (T : ℕ → E) (c : E) (f : ℕ → E) : pair n T (fun row ↦ c * f row) = c * pair n T f := by
  simp only [pair, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- A weight on one row gives the weight times the table there. -/
theorem pair_ite (n : ℕ) (T : ℕ → E) {a : ℕ} (ha : a < n) (c : E) :
    pair n T (fun row ↦ if a = row then c else 0) = c * T a := by
  simp only [pair, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp [mem_range.mpr ha, mul_comm]

theorem pair_ite_const (n : ℕ) (T : ℕ → E) (A : Prop) [Decidable A] (f : ℕ → E) :
    pair n T (fun row ↦ if A then f row else 0) = if A then pair n T f else 0 := by
  split_ifs <;> simp [pair]

/-! ## The rows are in range -/

/-- A table's pages are at most its packs. -/
theorem pageLog_le (packs : Packs) : ∀ t ∈ packs.tables, t.pageLog ≤ t.log := by
  intro t ht
  unfold Packs.tables at ht
  split_ifs at ht
  · rw [List.mem_singleton.mp ht]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Nat.sub_le_sub_left (by norm_num) _
    · exact le_refl _

theorem row_lt (t : Table) (ht : t.pageLog ≤ t.log) {p j y z : ℕ} (hp : p < t.count) (hj : j < 24) (hy : y < 5)
    (hz : z < 64) : t.row p j y z < 2 ^ t.rowVars := by
  have hq : z + 64 * plane j y < 8192 := by simp only [plane]; omega
  have hm := Nat.mod_lt p (show 0 < 2 ^ t.pageLog by positivity)
  have hd : p / 2 ^ t.pageLog < 2 ^ (t.log - t.pageLog) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel ht]; exact hp
  have h1 : p % 2 ^ t.pageLog + (z + 64 * plane j y) * 2 ^ t.pageLog < 2 ^ (t.pageLog + 13) :=
    calc _ < 2 ^ t.pageLog + (z + 64 * plane j y) * 2 ^ t.pageLog := by omega
      _ = (z + 64 * plane j y + 1) * 2 ^ t.pageLog := by ring
      _ ≤ 2 ^ 13 * 2 ^ t.pageLog := Nat.mul_le_mul_right _ hq
      _ = 2 ^ (t.pageLog + 13) := by rw [← pow_add, add_comm]
  have h2 : (p / 2 ^ t.pageLog + 1) * 2 ^ (t.pageLog + 13) ≤ 2 ^ t.rowVars :=
    calc _ ≤ 2 ^ (t.log - t.pageLog) * 2 ^ (t.pageLog + 13) := Nat.mul_le_mul_right _ hd
      _ = 2 ^ t.rowVars := by rw [← pow_add, Table.rowVars]; congr 1; omega
  rw [Table.row, Table.word]
  rw [add_mul, one_mul] at h2
  omega

theorem raw_lt (packs : Packs) {p i l : ℕ} (hp : p < packs.count) (hi : i < 16) (hl : l < 50) :
    l * packs.calls + 16 * p + i < 2 ^ (packs.callVars + 6) := by
  rw [Packs.calls, pack, show packs.callVars + 6 = packs.log + 10 by rfl, pow_add]
  rw [Packs.count] at hp
  nlinarith

/-! ## The conjugates -/

/-- `φ^k` as a ring map. -/
noncomputable def frob (k : ℕ) : E →+* E := iterateFrobenius E 2 k

theorem phi_eq_frob (a : E) (k : ℕ) : phi a k = frob k a := by rw [phi_eq, frob, iterateFrobenius_def]

theorem chiWeight_map (σ : E →+* E) (u v : E) (p j l z : ℕ) :
    σ (chiWeight u v p j l z) = chiWeight (σ u) (σ v) p j l z := by
  unfold chiWeight thetaT wt
  split_ifs <;> simp [map_add, map_mul, map_pow, map_sum]

theorem rawBitWeight_map (σ : E →+* E) (u v : E) (p l z : ℕ) :
    σ (rawBitWeight u v p l z) = rawBitWeight (σ u) (σ v) p l z := by
  unfold rawBitWeight thetaT wt
  split_ifs <;> simp [map_add, map_mul, map_pow, map_sum]

/-! ## The three weights -/

section Own

variable (packs : Packs) (t : Table)

/-- **The linear weight against a table** is its equations' weights at the words' rows. -/
theorem pair_ownLinearWeight (ht : t.pageLog ≤ t.log) (T : ℕ → E) (u v : E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (ownLinearWeight t u v x) =
      ∑ p ∈ range t.count, ∑ j ∈ range 24,
        ((∑ y ∈ range 5, ∑ z ∈ range 64,
          (chiWeight u v (t.first + p) j (x + 5 * y) z + chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z) *
            T (t.row p j y z)) +
        ∑ l ∈ range 25, ∑ z ∈ range 64, if keccakPi l % 5 = x then
          wt u v (t.first + p) j l z * T (t.row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64)) else 0) := by
  unfold ownLinearWeight
  rw [pair_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [pair_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [pair_add, add_comm, pair_sum, pair_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun y hy ↦ ?_
    rw [pair_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    exact pair_ite _ _ (row_lt t ht (mem_range.mp hp) (mem_range.mp hj) (mem_range.mp hy) (mem_range.mp hz)) _
  · refine sum_congr rfl fun l hl ↦ ?_
    rw [pair_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    simp only [ite_and]
    rw [pair_ite_const]
    split_ifs with h
    · have := keccakPi_lt l (mem_range.mp hl)
      exact pair_ite _ _ (row_lt t ht (mem_range.mp hp) (mem_range.mp hj) (by omega) (Nat.mod_lt _ (by omega))) _
    · rfl

/-- **The product weight against a table.** -/
theorem pair_ownProductWeight (ht : t.pageLog ≤ t.log) (T : ℕ → E) (u v : E) (f : List E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (ownProductWeight t u v f x) =
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
        ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
          phi (chiWeight u v (t.first + p) j (x + 5 * y) z) k * T (t.row p j y z) := by
  unfold ownProductWeight
  rw [pair_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pair_mul, pair_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun p hp ↦ ?_)
  rw [pair_sum]; refine sum_congr rfl fun j hj ↦ ?_
  rw [pair_sum]; refine sum_congr rfl fun y hy ↦ ?_
  rw [pair_sum]; refine sum_congr rfl fun z hz ↦ ?_
  exact pair_ite _ _ (row_lt t ht (mem_range.mp hp) (mem_range.mp hj) (mem_range.mp hy) (mem_range.mp hz)) _

/-- **The raw weight against a table** of at least the raw lanes' rows. -/
theorem pair_rawWeight {n : ℕ} (hn : 2 ^ (packs.callVars + 6) ≤ n) (T : ℕ → E) (u v : E) (f : List E) :
    pair n T (rawWeight packs u v f) =
      ∑ k ∈ range f.length, f.getD k 0 * ∑ p ∈ range packs.count, ∑ i ∈ range 16, ∑ l ∈ range 50,
        ofK (K.powTwoPow (unit i) k) * (∑ z ∈ range 64, ofK (mu z) * phi (rawBitWeight u v p l z) k) *
          T (l * packs.calls + 16 * p + i) := by
  unfold rawWeight
  rw [pair_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pair_mul, pair_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun p hp ↦ ?_)
  rw [pair_sum]; refine sum_congr rfl fun i hi ↦ ?_
  rw [pair_sum]; refine sum_congr rfl fun l hl ↦ ?_
  exact pair_ite _ _ ((raw_lt packs (mem_range.mp hp) (mem_range.mp hi) (mem_range.mp hl)).trans_le hn) _

variable (r : List E)

theorem rowValue_ownLinearWeight (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (x : ℕ) :
    rowValue (ownLinearWeight t u v x) r =
      hSum t r u v x + hSum t r u v ((x + 3) % 5) + ownSum t r u v x := by
  rw [rowValue_eq_pair, hr, pair_ownLinearWeight t ht, hSum, hSum, ownSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun y _ ↦ ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ add_mul _ _ _

theorem rowValue_ownProductWeight (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (f : List E)
    (x : ℕ) :
    rowValue (ownProductWeight t u v f x) r =
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) * hSum t r (phi u k) (phi v k) x := by
  rw [rowValue_eq_pair, hr, pair_ownProductWeight t ht]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [hSum, phi_eq_frob, chiWeight_map]

theorem rowValue_rawWeight (hr : packs.callVars + 6 ≤ r.length) (u v : E) (f : List E) :
    rowValue (rawWeight packs u v f) r =
      ∑ k ∈ range f.length, f.getD k 0 * rawSum packs r (phi u k) (phi v k) fun i ↦ K.powTwoPow (unit i) k := by
  rw [rowValue_eq_pair, pair_rawWeight packs (Nat.pow_le_pow_right two_pos hr)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [rawSum, phi_eq_frob, rawBitWeight_map]
  refine congrArg (_ * ·) (sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_)
  ring

end Own

/-! ## The nested row point and its selector -/

section Views

variable {s : Packs} {t : Table}

/-- The pulled-back word is exactly the one the prover scatters, in every column. -/
theorem pull_packWord (c : Trace) {e j l z : ℕ} (he : e < t.nestedPacks) (hj : j < 24)
    (hl : l < 25) (hz : z < 64) :
    packWord t.nestedTable (t.pull c) e j l z =
      c (t.column (l % 5) + t.nestedWord e (z + 64 * plane j (l / 5))) := by
  have hs := Nat.lt_of_le_of_lt (Nat.zero_le e) he
  have hn := virtual_count hs
  have he' : e < t.nestedTable.count := hn.symm ▸ he
  have hrow := row_lt t.nestedTable le_rfl he' hj (show l / 5 < 5 by omega) hz
  have he'' : e < 2 ^ t.nestedTable.pageLog := he'
  let q := z + 64 * plane j (l / 5)
  have hw : t.nestedTable.row e j (l / 5) z = e + t.nestedPacks * q := by
    rw [Table.row, Table.word, Nat.mod_eq_of_lt he'', Nat.div_eq_of_lt he'',
      zero_mul, add_zero, mul_comm _ (2 ^ t.nestedTable.pageLog), ← hn]; rfl
  change t.pull c (t.start + l % 5 * 2 ^ t.nestedTable.rowVars + t.nestedTable.row e j (l / 5) z) = _
  rw [pull_get t c _ hrow, hw,
    (split_address he q).1, (split_address he q).2]

theorem view_pageLog {a : Table} {c c' : Trace} (h : (a, c') ∈ s.views c) : a.pageLog ≤ a.log := by
  obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp h
  have hb := pageLog_le s t ht
  unfold Table.views at ha
  split at ha
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
    rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hb
    · exact le_rfl
  · simp only [List.mem_singleton, Prod.mk.injEq] at ha
    rwa [ha.1]

theorem placed_lt (ht : t ∈ s.tables) {p j y z : ℕ} (hp : p < t.capacity)
    (hj : j < 24) (hy : y < 5) (hz : z < 64) : t.placed p j y z < 2 ^ t.rowVars := by
  rw [Table.placed, Table.address]
  split
  · exact row_lt t (pageLog_le s t ht) (by assumption) hj hy hz
  · unfold Table.capacity at hp
    have he : p - t.count < t.nestedPacks := by omega
    exact (nested_bounds (nested_page ht (by omega)) he (lt_trans (used_row hj hy hz) (by decide))).2

theorem length_point (hs : 0 < t.nestedPacks) {r : List E} (hr : r.length = t.rowVars) :
    (t.point r).length = t.nestedTable.rowVars := by
  have hl := (nested_size hs).1
  simp only [Table.point, Table.nestedTable, List.length_append,
    List.length_take, List.length_drop, hr, Table.rowVars]
  omega

/-- Swapping the four group bits and the nine bit/round bits leaves only the top selector. -/
theorem eqAt_blocks (a g b d : List E) (hg : g.length = 4) (hb : b.length = 9)
    {e j z : ℕ} (he : e < 2 ^ a.length) (hj : j < 16) (hz : z < 512) :
    eqAt ((a ++ g) ++ (b ++ d)) (e + 2 ^ a.length * j + 2 ^ (a ++ g).length * (7680 + z)) =
      eqAt d 15 * eqAt (a ++ b ++ g) (e + 2 ^ a.length * (z + 512 * j)) := by
  have hp : e + 2 ^ a.length * j < 2 ^ (a ++ g).length := by
    rw [List.length_append, pow_add, hg]
    calc
      _ < 2 ^ a.length * (j + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  have hbit : z < 2 ^ b.length := by rw [hb]; exact hz
  have hindex : 7680 + z = z + 2 ^ b.length * 15 := by rw [hb]; omega
  rw [eqAt_append _ _ hp, eqAt_append _ _ he, hindex, eqAt_append _ _ hbit, List.append_assoc a b g,
    eqAt_append _ _ he, show 512 = 2 ^ b.length by rw [hb]; rfl, eqAt_append _ _ hbit]
  ac_rfl

theorem eqAt_nested_word (hp : t.pageLog = t.log) {r : List E} (hr : r.length = t.rowVars)
    {e q : ℕ} (he : e < t.nestedPacks) (hq : q < 8192) :
    eqAt r (t.nestedWord e q) = selector t r * eqAt (t.point r) (e + t.nestedPacks * q) := by
  obtain ⟨hl, hs, _⟩ := nested_size (Nat.lt_of_le_of_lt (Nat.zero_le e) he)
  let a := (r.take t.log).take (t.log - 4)
  let g := (r.take t.log).drop (t.log - 4)
  let b := (r.drop t.log).take 9
  let d := (r.drop t.log).drop 9
  have hlen : r.length = t.log + 13 := hr
  have ha : a.length = t.log - 4 := by simp [a, hlen]
  have hg : g.length = 4 := by simp [g, hlen]; omega
  have hb : b.length = 9 := by simp [b, hlen]
  have hlow : a ++ g = r.take t.log := List.take_append_drop _ _
  have hhigh : b ++ d = r.drop t.log := List.take_append_drop _ _
  have hpow : 2 ^ (a ++ g).length = t.count := by
    rw [hlow, List.length_take, min_eq_left (by omega)]; rfl
  have hrow : (a ++ g) ++ (b ++ d) = r := by rw [hlow, hhigh, List.take_append_drop]
  have h := eqAt_blocks a g b d hg hb (e := e) (j := q / 512) (z := q % 512)
    (by rw [ha, ← hs]; exact he) (by omega) (by omega)
  rw [hrow, hpow, ha, ← hs, Nat.mod_add_div] at h
  rw [nested_word hp he hq]
  exact h

/-- The selector is the product of the four group coordinates. -/
theorem nestedSelector_eq (t : Table) {r : List E} (hr : r.length = t.rowVars) :
    selector t r = ((r.drop t.log).drop 10).foldl (· * ·) ((r.drop t.log).getD 9 0) := by
  let rest := r.drop t.log
  have hd : (rest.drop 9).length = 4 := by simp [rest, hr, Table.rowVars]
  have htail : rest.drop 10 = (rest.drop 9).drop 1 := by simp only [List.drop_drop]
  have hhead : rest.getD 9 0 = (rest.drop 9).getD 0 0 := by
    simp [List.getD_eq_getElem?_getD]
  change eqAt (rest.drop 9) 15 = (rest.drop 10).foldl (· * ·) (rest.getD 9 0)
  rw [htail, hhead]
  generalize rest.drop 9 = l at hd ⊢
  match l, hd with
  | [x, y, z, w], _ => simp [eqAt_eq_prod, prod_range_succ, Nat.testBit]

theorem virtual_bound (hs : 0 < t.nestedPacks) {i : ℕ} (hi : i < 2 ^ t.nestedTable.rowVars) :
    i / t.nestedPacks < 8192 := by
  rw [Nat.div_lt_iff_lt_mul hs, (nested_size hs).2.1, mul_comm]
  rw [Table.nestedTable, Table.rowVars, pow_add] at hi
  exact hi

theorem pair_scatter (hp : t.pageLog = t.log) (hs : 0 < t.nestedPacks) (T w : ℕ → E) :
    pair (2 ^ t.rowVars) T (scatter t w) =
      pair (2 ^ t.nestedTable.rowVars) (fun i ↦ T (t.nestedWord (i % t.nestedPacks) (i / t.nestedPacks))) w := by
  unfold scatter
  rw [pair_sum]
  unfold pair
  refine sum_congr rfl fun i hi ↦ ?_
  have hw := (nested_bounds hp (Nat.mod_lt i hs) (virtual_bound hs (mem_range.mp hi))).2
  exact (pair_ite _ _ hw _).trans (mul_comm _ _)

theorem rowValue_scatter (hp : t.pageLog = t.log) (hs : 0 < t.nestedPacks) {r : List E}
    (hr : r.length = t.rowVars) (w : ℕ → E) :
    rowValue (scatter t w) r = selector t r * rowValue w (t.point r) := by
  rw [rowValue_eq_pair, hr, pair_scatter hp hs, rowValue_eq_pair, length_point hs hr, pair, pair, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eqAt_nested_word hp hr (Nat.mod_lt i hs) (virtual_bound hs (mem_range.mp hi)), Nat.mod_add_div, mul_assoc]

theorem rowValue_dense (hp : t.pageLog = t.log) (hs : 0 < t.nestedPacks) {r : List E}
    (hr : r.length = t.rowVars) (w : Table → ℕ → E) :
    rowValue (dense t w) r = rowValue (w t) r + selector t r * rowValue (w t.nestedTable) (t.point r) := by
  rw [← rowValue_scatter hp hs hr]
  simp only [dense, hs, ↓reduceIte, rowValue_eq_pair, pair_add]

def atPages (t : Table) (r : List E) (F : Table → List E → E) : E :=
  F t r + if 0 < t.nestedPacks then selector t r * F t.nestedTable (t.point r) else 0

theorem rowValue_pages (ht : t ∈ s.tables) {r : List E} (hr : r.length = t.rowVars)
    (w : Table → ℕ → E) (F : Table → List E → E)
    (h : ∀ a : Table, ∀ b, a.pageLog ≤ a.log → b.length = a.rowVars → rowValue (w a) b = F a b) :
    rowValue (dense t w) r = atPages t r F := by
  have hb := h t r (pageLog_le s _ ht) hr
  by_cases hs : 0 < t.nestedPacks
  · rw [rowValue_dense (nested_page ht hs) hs hr, hb, h t.nestedTable _ le_rfl (length_point hs hr),
      atPages, ite_eq_left hs]
  · simp only [dense, atPages, hs, ↓reduceIte, add_zero, hb]

theorem rowValue_linearWeight (ht : t ∈ s.tables) {r : List E} (hr : r.length = t.rowVars) (u v : E) (x : ℕ) :
    rowValue (linearWeight t u v x) r = atPages t r fun a b ↦
      hSum a b u v x + hSum a b u v ((x + 3) % 5) + ownSum a b u v x :=
  rowValue_pages ht hr (fun a ↦ ownLinearWeight a u v x) _
    (fun a b ha hb ↦ rowValue_ownLinearWeight a b ha hb u v x)

theorem rowValue_productWeight (ht : t ∈ s.tables) {r : List E} (hr : r.length = t.rowVars)
    (u v : E) (f : List E) (x : ℕ) :
    rowValue (productWeight t u v f x) r = atPages t r fun a b ↦
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) * hSum a b (phi u k) (phi v k) x :=
  rowValue_pages ht hr (fun a ↦ ownProductWeight a u v f x) _
    (fun a b ha hb ↦ rowValue_ownProductWeight a b ha hb u v f x)

theorem terminal_base (a : Table) (ha : a.pageLog ≤ a.log) {r : List E} (hr : r.length = a.rowVars)
    (u v : E) (f : List E) {x : ℕ} (hx : x < 5) :
    (ownTerminal a u v f r).linear x = rowValue (ownLinearWeight a u v x) r ∧
    (ownTerminal a u v f r).product x = rowValue (ownProductWeight a u v f x) r := by
  constructor
  · rw [rowValue_ownLinearWeight a r ha hr]
    exact conjugate_linear a r ha hr u v hx
  · rw [rowValue_ownProductWeight a r ha hr]
    simp only [ownTerminal, foldl_add_range, zero_add]
    exact sum_congr rfl fun k _ ↦ by rw [conjugate_product a r ha hr _ _ hx]

theorem terminal_table (ht : t ∈ s.tables) {r : List E} (hr : r.length = t.rowVars)
    (u v : E) (f : List E) {x : ℕ} (hx : x < 5) :
    (terminal t u v f r).linear x = rowValue (linearWeight t u v x) r ∧
    (terminal t u v f r).product x = rowValue (productWeight t u v f x) r := by
  have own := terminal_base t (pageLog_le s _ ht) hr u v f hx
  by_cases hs : 0 < t.nestedPacks
  · have hp := nested_page ht hs
    have extra := terminal_base t.nestedTable le_rfl (length_point hs hr) u v f hx
    simp only [terminal, hs, ↓reduceIte, linearWeight, productWeight, rowValue_dense hp hs hr,
      own.1, own.2, extra.1, extra.2, and_self]
  · simp only [terminal, hs, ↓reduceIte, linearWeight, productWeight, dense]
    exact own

/-! ## Pairing at physical addresses -/

namespace Direct

def read (t : Table) (T : ℕ → E) (i : ℕ) := T (t.nestedWord (i % t.nestedPacks) (i / t.nestedPacks))

theorem read_row (T : ℕ → E) {e : ℕ} (he : e < t.nestedPacks) (j y z : ℕ) :
    read t T (t.nestedTable.row e j y z) = T (t.placed (t.count + e) j y z) := by
  have hn := virtual_count (t := t) (by omega)
  have he' : e < 2 ^ t.nestedTable.pageLog := show e < t.nestedTable.count from hn.symm ▸ he
  let q := z + 64 * plane j y
  have hw : t.nestedTable.row e j y z = e + t.nestedPacks * q := by
    rw [Table.row, Table.word, Nat.mod_eq_of_lt he', Nat.div_eq_of_lt he',
      zero_mul, add_zero, mul_comm _ (2 ^ t.nestedTable.pageLog), ← hn]; rfl
  rw [read, hw, (split_address he q).1, (split_address he q).2, Table.placed, Table.address,
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

def page (a : Table) (T : ℕ → E) (F : ℕ → (ℕ → ℕ → ℕ → E) → E) : E :=
  ∑ p ∈ range a.count, F (a.first + p) fun j y z ↦ T (a.row p j y z)

/-- Factor the address change once for both kinds of weights. -/
theorem sum_placed (t : Table) (T : ℕ → E) (F : ℕ → (ℕ → ℕ → ℕ → E) → E) :
    (∑ p ∈ range t.capacity, F (t.first + p) fun j y z ↦ T (t.placed p j y z)) =
      page t T F + if 0 < t.nestedPacks then page t.nestedTable (read t T) F else 0 := by
  rw [Table.capacity, sum_range_add]
  refine congrArg₂ (· + · : E → E → E) (sum_congr rfl fun p hp ↦ ?_) ?_
  · simp only [Table.placed, Table.address, show p < t.count from mem_range.mp hp, ↓reduceIte]
    rfl
  · split_ifs with hs
    · rw [page, virtual_count hs]
      refine sum_congr rfl fun e he ↦ ?_
      simp only [read_row T (mem_range.mp he), ← add_assoc]
      rfl
    · rw [Nat.eq_zero_of_not_pos hs, range_zero, sum_empty]

def lin (u v : E) (x p : ℕ) (T : ℕ → ℕ → ℕ → E) :=
  ∑ j ∈ range 24,
    ((∑ y ∈ range 5, ∑ z ∈ range 64,
      (chiWeight u v p j (x + 5 * y) z + chiWeight u v p j ((x + 3) % 5 + 5 * y) z) * T j y z) +
    ∑ l ∈ range 25, ∑ z ∈ range 64, if keccakPi l % 5 = x then
      wt u v p j l z * T j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64) else 0)

def prod (u v : E) (x k p : ℕ) (T : ℕ → ℕ → ℕ → E) :=
  ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
    phi (chiWeight u v p j (x + 5 * y) z) k * T j y z

end Direct

open Direct

theorem pair_linearWeight (ht : t ∈ s.tables) (T : ℕ → E) (u v : E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (linearWeight t u v x) =
      ∑ p ∈ range t.capacity, lin u v x (t.first + p) fun j y z ↦ T (t.placed p j y z) := by
  rw [sum_placed, linearWeight, dense]
  have hb := pair_ownLinearWeight t (pageLog_le s t ht) T u v x
  split_ifs with hs
  · rw [pair_add, pair_scatter (nested_page ht hs) hs]
    exact congrArg₂ (· + · : E → E → E) hb
      (pair_ownLinearWeight t.nestedTable le_rfl (Direct.read t T) u v x)
  · rw [add_zero]
    exact hb

theorem pair_productWeight (ht : t ∈ s.tables) (T : ℕ → E) (u v : E) (f : List E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (productWeight t u v f x) =
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
        ∑ p ∈ range t.capacity, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
          phi (chiWeight u v (t.first + p) j (x + 5 * y) z) k * T (t.placed p j y z) := by
  change _ = ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
    ∑ p ∈ range t.capacity, Direct.prod u v x k (t.first + p) fun j y z ↦ T (t.placed p j y z)
  simp only [sum_placed, productWeight, dense]
  have hb := pair_ownProductWeight t (pageLog_le s t ht) T u v f x
  by_cases hs : 0 < t.nestedPacks
  · simp only [hs, ↓reduceIte, mul_add, sum_add_distrib]
    rw [pair_add, pair_scatter (nested_page ht hs) hs]
    exact congrArg₂ (· + · : E → E → E) hb
      (pair_ownProductWeight t.nestedTable le_rfl (Direct.read t T) u v f x)
  · simp only [hs, ↓reduceIte, add_zero]
    exact hb

end Views

/-- **The factored terminal is the dense weights' extensions.** -/
theorem terminalEq (packs : Packs) : TerminalEq packs := by
  intro u v f r
  refine ⟨fun _ ht hr _ hx ↦ terminal_table ht hr u v f hx, fun hr ↦ ?_⟩
  rw [rowValue_rawWeight packs r hr]
  simp only [rawTerminal, foldl_add_range, zero_add, rawConjugate_eq packs r hr]

end Pi1.Proof

end
