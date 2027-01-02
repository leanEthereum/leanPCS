module

public import Spec.Pi1.Prover.Weights
public import Pi1.Proof.Eq
public import Pi1.Proof.Fold
public import LeanVM.ToMathlib.Array

/-!
# Scatters as sums, and the Spec prover's weights at `u = 1`

The Spec prover fills its tables by folds that add a weight to one entry (`Array.modify`) or write one entry
(`Array.set!`). A fold whose step adds `δ k` to the value that an array holds ends at the sum of the `δ k`
(`foldl_scatter`). The raw table writes its rows in increasing order, so each row holds the weight of its own lane,
pack and call (`foldl_raw`, `sum_raw_rows`).

`Weights.new v` holds the model's weights at `u = 1` (`chiAt_new`, `raw_new`, `rawForms_new`). The model's weight of
pack `p` is `u^p` times its weight at `u = 1` (`chiWeight_one`, `rawBitWeight_one`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Arrays of functions -/

/-- The array of the first `n` values of `F`. -/
def arrayOf {α : Type} (n : ℕ) (F : ℕ → α) : Array α := Array.ofFn (n := n) fun i ↦ F i

theorem arrayOf_getD {α : Type} {n i : ℕ} (F : ℕ → α) (d : α) (hi : i < n) : (arrayOf n F).getD i d = F i := by
  simp [arrayOf, Array.getD_eq_getD_getElem?, hi]

theorem replicate_eq {α : Type} (n : ℕ) (a : α) : Array.replicate n a = arrayOf n fun _ ↦ a := by
  ext <;> simp [arrayOf]

theorem ofFn_add_arrayOf (n : ℕ) (F : ℕ → E) (G : Fin n → E) :
    (Array.ofFn fun k ↦ (arrayOf n F).getD k 0 + G k) =
      arrayOf n (F + fun i ↦ if h : i < n then G ⟨i, h⟩ else 0) := by
  unfold arrayOf
  congr 1
  funext k
  simp [Array.getD_eq_getD_getElem?]

/-- The tables of `F`, `m` columns of `n` rows. -/
def tablesOf (m n : ℕ) (F : ℕ → ℕ → E) : Array (Array E) := arrayOf m fun x ↦ arrayOf n (F x)

/-- The weight `a` at column `x'` and row `row'`, zero at the other entries. -/
def single (x' row' : ℕ) (a : E) (x row : ℕ) : E := if x' = x ∧ row' = row then a else 0

theorem replicate_tablesOf (m n : ℕ) : Array.replicate m (Array.replicate n (0 : E)) = tablesOf m n 0 := by
  rw [replicate_eq, replicate_eq]; rfl

theorem tablesOf_getD {m n x row : ℕ} (F : ℕ → ℕ → E) (hx : x < m) (hrow : row < n) :
    ((tablesOf m n F).getD x #[]).getD row 0 = F x row := by
  rw [tablesOf, arrayOf_getD _ _ hx, arrayOf_getD _ _ hrow]

theorem modify_tablesOf (m n : ℕ) (F : ℕ → ℕ → E) (x' row' : ℕ) (a : E) :
    (tablesOf m n F).modify x' (·.modify row' (· + a)) = tablesOf m n (F + single x' row' a) := by
  simp only [tablesOf, arrayOf]
  ext i h1 h2 j h3 h4
  · simp
  · simp only [Array.getElem_modify, Array.getElem_ofFn]; split_ifs <;> simp
  · simp only [Array.getElem_modify, Array.getElem_ofFn, Pi.add_apply, single]
    split_ifs <;> simp_all [Array.getElem_modify, add_ite]

theorem sum_single {m x : ℕ} (hx : x < m) (row' row : ℕ) (A : ℕ → E) :
    ∑ x' ∈ range m, single x' row' (A x') x row = if row' = row then A x else 0 := by
  simp only [single, ite_and]
  rw [sum_ite_eq']
  simp [hx]

/-! ## Folds -/

/-- **A scatter is a sum.** A fold whose step adds `δ k` to the value that an array holds ends at the sum. -/
theorem foldl_scatter {T M : Type} [AddCommMonoid M] (rep : M → T) (step : T → ℕ → T) (δ : ℕ → M)
    (h : ∀ a k, step (rep a) k = rep (a + δ k)) :
    ∀ (n : ℕ) (a : M), (List.range n).foldl step (rep a) = rep (a + ∑ k ∈ range n, δ k)
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_scatter rep step δ h n, List.foldl_cons, List.foldl_nil, h,
      sum_range_succ, add_assoc]

/-- A fold whose step takes `S k` to `S (k + 1)` for each `k < n` ends at `S n`. -/
theorem foldl_range_step {T : Type} (S : ℕ → T) (step : T → ℕ → T) :
    ∀ n, (∀ k < n, step (S k) k = S (k + 1)) → (List.range n).foldl step (S 0) = S n
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append, foldl_range_step S step n fun k hk ↦ h k (by omega), List.foldl_cons,
      List.foldl_nil, h n (by omega)]

/-! ## The rows of the raw lanes -/

/-- An array that holds `G` below `R` holds `G` below `R + 1` after it writes `G R` at `R`. -/
theorem set_arrayOf (N R : ℕ) (G : ℕ → E) {a : E} (ha : G R = a) :
    (arrayOf N fun r ↦ if r < R then G r else 0).set! R a = arrayOf N fun r ↦ if r < R + 1 then G r else 0 := by
  ext i h1 h2
  · simp [arrayOf]
  · simp only [arrayOf, Array.set!_eq_setIfInBounds] at h2 ⊢
    rw [Array.getElem_setIfInBounds (by simpa using h2), Array.getElem_ofFn, Array.getElem_ofFn]
    dsimp only
    split_ifs <;> first | omega | (subst_vars; rfl)

/-- Row `l · calls + 16 p + i` of the raw lanes gives back `l`, `p` and `i`. -/
theorem raw_decode {calls C l p i : ℕ} (hc : calls = 16 * C) (hp : p < C) (hi : i < 16) :
    (l * calls + 16 * p + i) / calls = l ∧ (l * calls + 16 * p + i) % calls / 16 = p ∧
      (l * calls + 16 * p + i) % 16 = i := by
  subst hc
  have h16 : 16 * p + i < 16 * C := by omega
  rw [show l * (16 * C) + 16 * p + i = 16 * p + i + 16 * C * l by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16, mul_assoc, Nat.add_mul_mod_self_left]
  omega

theorem raw_row_iff {calls C l p i row : ℕ} (hc : calls = 16 * C) (hp : p < C) (hi : i < 16) :
    l * calls + 16 * p + i = row ↔ p = row % calls / 16 ∧ i = row % 16 ∧ l = row / calls := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := raw_decode (l := l) hc hp hi
    exact ⟨h2.symm, h3.symm, h1.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have h1 := Nat.div_add_mod' row calls
    have h2 := Nat.mod_mod_of_dvd row (show 16 ∣ calls from ⟨C, hc⟩)
    omega

/-- The sum over the raw rows that are `row` is the term of the lane, pack and call of `row`. -/
theorem sum_raw_rows {calls C : ℕ} (hc : calls = 16 * C) (hC : 0 < C) (row : ℕ) (X : ℕ → ℕ → ℕ → E) :
    ∑ p ∈ range C, ∑ i ∈ range 16, ∑ l ∈ range 50, (if l * calls + 16 * p + i = row then X p i l else 0) =
      if row < 50 * calls then X (row % calls / 16) (row % 16) (row / calls) else 0 := by
  have h : ∀ p ∈ range C, ∀ i ∈ range 16, ∀ l ∈ range 50,
      (if l * calls + 16 * p + i = row then X p i l else 0) =
        if p = row % calls / 16 ∧ i = row % 16 ∧ l = row / calls then X p i l else 0 :=
    fun p hp i hi l _ ↦ if_congr (raw_row_iff hc (mem_range.mp hp) (mem_range.mp hi)) rfl rfl
  have hP : row % calls / 16 < C := by have := Nat.mod_lt row (show 0 < calls by omega); omega
  rw [sum_congr rfl fun p hp ↦ sum_congr rfl fun i hi ↦ sum_congr rfl (h p hp i hi)]
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_range, hP,
    Nat.mod_lt row (show 0 < 16 by omega), Nat.div_lt_iff_lt_mul (show 0 < calls by omega), ↓reduceIte]

/-- **The raw table's writes.** Row `l · calls + 16 p + i` gets `A l p i`, in the order of the rows. -/
theorem foldl_raw {calls C : ℕ} (hc : calls = 16 * C) (N : ℕ) (A : ℕ → ℕ → ℕ → E) :
    (List.range 50).foldl (fun acc l ↦ (List.range C).foldl (fun acc p ↦ (List.range 16).foldl
      (fun t i ↦ t.set! (l * calls + 16 * p + i) (A l p i)) acc) acc) (Array.replicate N 0) =
      arrayOf N fun r ↦ if r < 50 * calls then A (r / calls) (r % calls / 16) (r % 16) else 0 := by
  let T (R : ℕ) : Array E := arrayOf N fun r ↦ if r < R then A (r / calls) (r % calls / 16) (r % 16) else 0
  have hi : ∀ l, ∀ p < C, (List.range 16).foldl (fun t i ↦ t.set! (l * calls + 16 * p + i) (A l p i))
      (T (l * calls + 16 * p)) = T (l * calls + 16 * (p + 1)) := fun l p hp ↦ by
    rw [show 16 * (p + 1) = 16 * p + 16 by ring, ← add_assoc]
    refine foldl_range_step (fun i ↦ T (l * calls + 16 * p + i)) _ 16 fun i hi ↦ set_arrayOf _ _ _ ?_
    obtain ⟨h1, h2, h3⟩ := raw_decode (l := l) hc hp hi
    rw [h1, h2, h3]
  have hp : ∀ l, (List.range C).foldl (fun acc p ↦ (List.range 16).foldl
      (fun t i ↦ t.set! (l * calls + 16 * p + i) (A l p i)) acc) (T (l * calls)) = T ((l + 1) * calls) := fun l ↦ by
    rw [show (l + 1) * calls = l * calls + 16 * C by rw [hc]; ring]
    refine foldl_range_step (fun p ↦ T (l * calls + 16 * p)) _ C fun p hp ↦ ?_
    exact hi l p hp
  have h0 : Array.replicate N (0 : E) = T (0 * calls) := by
    rw [replicate_eq]
    simp [T]
  rw [h0]
  refine foldl_range_step (fun l ↦ T (l * calls)) _ 50 fun l _ ↦ ?_
  exact hp l

/-! ## Powers and conjugates -/

theorem foldl_push (g : E → E) (y : E) : ∀ n : ℕ,
    (List.range n).foldl (fun (acc, y) _ ↦ (acc.push y, g y)) ((#[] : Array E), y) =
      (arrayOf n fun i ↦ g^[i] y, g^[n] y)
  | 0 => by simp [arrayOf]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_push g y n]
    simp [arrayOf, Array.ofFn_succ, Function.iterate_succ_apply']

theorem powersOf_getD (x : E) {n i : ℕ} (hi : i < n) : (Prover.powersOf x n).getD i 0 = x ^ i := by
  rw [Prover.powersOf, foldl_push (· * x), arrayOf_getD _ _ hi, mul_right_iterate_apply, one_mul]

theorem iterate_square : ∀ (i : ℕ) (a : E), (fun y ↦ y * y)^[i] a = phi a i
  | 0, _ => rfl
  | i + 1, a => iterate_square i (a * a)

theorem conjugates_getD (a : E) {n i : ℕ} (hi : i < n) : (Prover.conjugates a n).getD i 0 = phi a i := by
  rw [Prover.conjugates, foldl_push (fun y ↦ y * y), arrayOf_getD _ _ hi, iterate_square]

theorem phi_mul (a b : E) (k : ℕ) : phi (a * b) k = phi a k * phi b k := by
  simp only [phi_eq, mul_pow]

/-! ## The weight of a pack -/

theorem wt_one (u v : E) (p j l z : ℕ) : wt u v p j l z = u ^ p * wt 1 v 0 j l z := by
  simp [wt]

theorem chiWeight_one (u v : E) (p j l z : ℕ) : chiWeight u v p j l z = u ^ p * chiWeight 1 v 0 j l z := by
  unfold chiWeight thetaT
  split_ifs <;> simp only [wt_one u v p, mul_add, mul_sum]

theorem rawBitWeight_one (u v : E) (p l z : ℕ) : rawBitWeight u v p l z = u ^ p * rawBitWeight 1 v 0 l z := by
  unfold rawBitWeight thetaT
  split_ifs <;> simp only [wt_one u v p, mul_add, mul_sum]

/-- A raw lane's form of pack `p` is `φ^k(u^p)` times its form at `u = 1`. -/
theorem rawForm_one (u v : E) (p l k : ℕ) :
    ∑ z ∈ range 64, ofK (mu z) * phi (rawBitWeight u v p l z) k =
      phi (u ^ p) k * ∑ z ∈ range 64, ofK (mu z) * phi (rawBitWeight 1 v 0 l z) k := by
  rw [mul_sum]
  exact sum_congr rfl fun z _ ↦ by rw [rawBitWeight_one, phi_mul, mul_left_comm]

/-! ## The weights at `u = 1` -/

variable (v : E)

theorem power_getD {j l z : ℕ} (h : l + 25 * z + 1600 * j < 1600 * 25) :
    (Prover.powersOf v (1600 * 25)).getD (l + 25 * z + 1600 * j) 0 = wt 1 v 0 j l z := by
  rw [powersOf_getD _ h, wt, one_pow, one_mul]

theorem wt_new {j l z : ℕ} (h : l + 25 * z + 1600 * j < 1600 * 25) :
    (Prover.Weights.new v).wt j l z = wt 1 v 0 j l z := by
  simp only [Prover.Weights.wt, Prover.Weights.new]
  exact power_getD v h

/-- `θᵀ` of the powers of `v` is the model's `θᵀ` at `u = 1`. -/
theorem thetaT_power {j l z : ℕ} (hj : j < 25) (hl : l < 25) (hz : z < 64) :
    Prover.thetaT (Prover.Weights.wt ⟨Prover.powersOf v (1600 * 25), #[], #[]⟩ j) l z = thetaT (wt 1 v 0 j) l z := by
  have h : ∀ l' < 25, ∀ z' < 64,
      Prover.Weights.wt ⟨Prover.powersOf v (1600 * 25), #[], #[]⟩ j l' z' = wt 1 v 0 j l' z' := fun l' hl' z' hz' ↦ by
    simp only [Prover.Weights.wt]
    exact power_getD v (j := j) (l := l') (z := z') (by omega)
  simp only [Prover.thetaT, thetaT, sum_eq, h l hl z hz]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun y hy ↦ h _ ?_ _ hz))
    (sum_congr rfl fun y hy ↦ h _ ?_ _ (Nat.mod_lt _ (by norm_num))) <;> simp only [mem_range] at hy <;> omega

theorem chiAt_new {j l z : ℕ} (hj : j < 24) (hl : l < 25) (hz : z < 64) :
    (Prover.Weights.new v).chiAt j l z = chiWeight 1 v 0 j l z := by
  simp only [Prover.Weights.chiAt, Prover.Weights.new, Prover.Weights.wt,
    Array.getD_ofFn _ (by omega : (25 * j + l) * 64 + z < 24 * 25 * 64),
    show ((25 * j + l) * 64 + z) / 64 / 25 = j by omega, show ((25 * j + l) * 64 + z) / 64 % 25 = l by omega,
    show ((25 * j + l) * 64 + z) % 64 = z by omega]
  rw [chiWeight]
  split_ifs
  · exact thetaT_power v (j := j + 1) (by omega) hl hz
  · exact power_getD v (j := 24) (l := l) (z := z) (by omega)

theorem raw_new {l z : ℕ} (hl : l < 50) (hz : z < 64) :
    (Prover.Weights.new v).raw.getD (64 * l + z) 0 = rawBitWeight 1 v 0 l z := by
  simp only [Prover.Weights.new, Prover.Weights.wt, Array.getD_ofFn _ (by omega : 64 * l + z < 50 * 64),
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
  rw [rawBitWeight]
  split_ifs
  · exact thetaT_power v (j := 0) (by omega) (by omega) hz
  · exact power_getD v (j := 24) (l := l - 25) (z := z) (by omega)

theorem rawForms_new {l k : ℕ} (hl : l < 50) (hk : k < 64) :
    ((Prover.Weights.new v).rawForms.getD l #[]).getD k 0 =
      ∑ z ∈ range 64, ofK (mu z) * phi (rawBitWeight 1 v 0 l z) k := by
  rw [Prover.Weights.rawForms]
  simp only [Array.getD_ofFn _ hl, replicate_eq]
  rw [foldl_scatter (arrayOf 64)]
  case h => intro a z; exact ofFn_add_arrayOf 64 a _
  simp only [arrayOf_getD _ _ hk, Pi.add_apply, Finset.sum_apply, hk, ↓reduceDIte, zero_add]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [conjugates_getD _ hk, raw_new v hl (mem_range.mp hz)]

end Pi1.Proof.Honest

end
