module

public import Pi1.Proof.Terminal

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

/-- `Σ_(row<n) T(row) w(row)`, a weight `w` read against a table `T`. -/
def pair (n : ℕ) (T w : ℕ → E) : E := ∑ row ∈ range n, T row * w row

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

variable (packs : Packs) (t : Table)

/-- **The linear weight against a table** is its equations' weights at the words' rows. -/
theorem pair_linearWeight (ht : t.pageLog ≤ t.log) (T : ℕ → E) (u v : E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (linearWeight t u v x) =
      ∑ p ∈ range t.count, ∑ j ∈ range 24,
        ((∑ y ∈ range 5, ∑ z ∈ range 64,
          (chiWeight u v (t.first + p) j (x + 5 * y) z + chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z) *
            T (t.row p j y z)) +
        ∑ l ∈ range 25, ∑ z ∈ range 64, if keccakPi l % 5 = x then
          wt u v (t.first + p) j l z * T (t.row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64)) else 0) := by
  unfold linearWeight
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
theorem pair_productWeight (ht : t.pageLog ≤ t.log) (T : ℕ → E) (u v : E) (f : List E) (x : ℕ) :
    pair (2 ^ t.rowVars) T (productWeight t u v f x) =
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
        ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
          phi (chiWeight u v (t.first + p) j (x + 5 * y) z) k * T (t.row p j y z) := by
  unfold productWeight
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

theorem rowValue_linearWeight (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (x : ℕ) :
    rowValue (linearWeight t u v x) r =
      hSum t r u v x + hSum t r u v ((x + 3) % 5) + ownSum t r u v x := by
  rw [rowValue_eq_pair, hr, pair_linearWeight t ht, hSum, hSum, ownSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun y _ ↦ ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ add_mul _ _ _

theorem rowValue_productWeight (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (f : List E)
    (x : ℕ) :
    rowValue (productWeight t u v f x) r =
      ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) * hSum t r (phi u k) (phi v k) x := by
  rw [rowValue_eq_pair, hr, pair_productWeight t ht]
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

/-- **The factored terminal is the dense weights' extensions.** -/
theorem terminalEq : TerminalEq packs := by
  intro u v f r
  refine ⟨fun t htm hr x hx ↦ ⟨?_, ?_⟩, fun hr ↦ ?_⟩
  · rw [rowValue_linearWeight t r (pageLog_le packs t htm) hr]
    simp only [terminal]
    exact conjugate_linear t r (pageLog_le packs t htm) hr u v hx
  · rw [rowValue_productWeight t r (pageLog_le packs t htm) hr]
    simp only [terminal, foldl_add_range, zero_add]
    exact sum_congr rfl fun k _ ↦ by rw [conjugate_product t r (pageLog_le packs t htm) hr _ _ hx]
  · rw [rowValue_rawWeight packs r hr]
    simp only [rawTerminal, foldl_add_range, zero_add]
    exact sum_congr rfl fun k _ ↦ by rw [rawConjugate_eq packs r hr]

end Pi1.Proof

end
