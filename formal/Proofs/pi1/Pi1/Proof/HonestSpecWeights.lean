module

public import Pi1.Proof.HonestSpecBasic
public import Pi1.Proof.Parts.Phases
public import Pi1.Proof.Frobenius
public import Pi1.Proof.HonestSpecWeightsScatter
public import Pi1.Proof.PagesLayout

/-!
# The Spec prover's χ weights are the model's

The Spec prover scatters each equation's weight to the row it reads (`Prover.linearTables`, `Prover.productTables`,
`Prover.rawTable`), and the model gathers them for each row (`linearWeight`, `productWeight`, `rawWeight`). The two
are the same on each row of each table of `B` and of the raw lanes (`linearTables_eq`, `productTables_eq`,
`rawTable_eq`). The Spec prover's twists (`Prover.terms`) are the model's bundle (`terms_eq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

namespace Direct

variable {s : Packs} {t : Table}

theorem delta {n row : ℕ} (hr : row < n) (w : ℕ → E) :
    pair n (fun i ↦ if i = row then 1 else 0) w = w row := by
  simp [pair, ite_mul, hr]

theorem linear_eq (ht : t ∈ s.tables) (u v : E) (x : ℕ) {row : ℕ} (hr : row < 2 ^ t.rowVars) :
    linearWeight t u v x row =
  ∑ p ∈ range t.capacity, ∑ j ∈ range 24,
    ((∑ l ∈ range 25, ∑ z ∈ range 64,
        if keccakPi l % 5 = x ∧ t.placed p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64) = row then
          wt u v (t.first + p) j l z else 0) +
      ∑ y ∈ range 5, ∑ z ∈ range 64,
        if t.placed p j y z = row then
          chiWeight u v (t.first + p) j (x + 5 * y) z + chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z
        else 0) := by
  rw [← delta hr (linearWeight t u v x), pair_linearWeight ht]
  unfold Pi1.Proof.Direct.lin
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [add_comm]
  simp only [mul_ite, mul_one, mul_zero, ite_and]

theorem product_eq (ht : t ∈ s.tables) (u v : E) (f : List E) (x : ℕ) {row : ℕ} (hr : row < 2 ^ t.rowVars) :
    productWeight t u v f x row =
  ∑ k ∈ range f.length, f.getD k 0 * ofK (dualDecode k) *
    ∑ p ∈ range t.capacity, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
      if t.placed p j y z = row then phi (chiWeight u v (t.first + p) j (x + 5 * y) z) k else 0 := by
  rw [← delta hr (productWeight t u v f x), pair_productWeight ht]
  simp only [mul_ite, mul_one, mul_zero]

end Direct

namespace Honest

private theorem zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n <;> simp [hi]

/-- A fold over the tables and their tables of weights that adds `H` twist by twist. -/
private theorem foldl_zip_getD {α β : Type} (H : α × β → Array E) (f : α → β) {k : ℕ} (hk : k < 64) :
    ∀ (l : List α) (init : Array E), ((l.zip (l.map f)).foldl
      (fun acc ab ↦ Array.ofFn (n := 64) fun i ↦ acc.getD i 0 + (H ab).getD i 0) init).getD k 0 =
        init.getD k 0 + (l.map fun a ↦ (H (a, f a)).getD k 0).sum
  | [], _ => by simp
  | a :: l, init => by
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, foldl_zip_getD H f hk l, Array.getD_ofFn _ hk _,
      List.map_cons, List.sum_cons, add_assoc]

variable (packs : Packs) (u v : E) {t : Table} (ht : t ∈ packs.tables) (hv : packs.overflow → 3 ≤ packs.log)
include ht hv

theorem linearTables_eq {x row : ℕ} (hx : x < 5) (hrow : row < 2 ^ t.rowVars) :
    ((Prover.linearTables packs u (Prover.Weights.new v) t).getD x #[]).getD row 0 = linearWeight t u v x row := by
  unfold Prover.linearTables
  simp only [replicate_tablesOf]
  rw [foldl_scatter (tablesOf 5 _)]
  case h =>
    intro a p
    rw [foldl_scatter (tablesOf 5 _)]
    case h =>
      intro a j
      rw [foldl_scatter (tablesOf 5 _)]
      case h =>
        intro a l
        rw [foldl_scatter (tablesOf 5 _)]
        case h => intro a z; exact modify_tablesOf _ _ _ _ _ _
      rw [foldl_scatter (tablesOf 5 _), add_assoc]
      case h =>
        intro a y
        rw [foldl_scatter (tablesOf 5 _)]
        case h =>
          intro a z
          rw [foldl_scatter (tablesOf 5 _)]
          case h => intro a x; exact modify_tablesOf _ _ _ _ _ _
  rw [tablesOf_getD _ hx hrow, Direct.linear_eq ht u v x hrow]
  simp only [Table.placed, Finset.sum_apply, Pi.add_apply, Pi.zero_apply, zero_add]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun j hj ↦ congrArg₂ (· + · : E → E → E)
    (sum_congr rfl fun l hl ↦ sum_congr rfl fun z hz ↦ ?_) (sum_congr rfl fun y hy ↦ sum_congr rfl fun z hz ↦ ?_)
  · simp only [mem_range] at hp hj hl hz
    rw [single, powersOf_getD u (first_add_lt ht hv hp), wt_new v (by omega), ← wt_one]
  · simp only [mem_range] at hp hj hy hz
    rw [sum_single hx, powersOf_getD u (first_add_lt ht hv hp), chiAt_new v hj (by omega) hz,
      chiAt_new v hj (by omega) hz, mul_add,
      ← chiWeight_one, ← chiWeight_one]

theorem productTables_eq (f : List E) {x row : ℕ} (hx : x < 5) (hrow : row < 2 ^ t.rowVars) :
    ((Prover.productTables packs u (Prover.Weights.new v) t f).getD x #[]).getD row 0 =
      productWeight t u v f x row := by
  unfold Prover.productTables
  simp only [replicate_tablesOf]
  rw [foldl_scatter (tablesOf 5 _)]
  case h =>
    intro a j
    rw [foldl_scatter (tablesOf 5 _)]
    case h =>
      intro a l
      rw [foldl_scatter (tablesOf 5 _)]
      case h =>
        intro a z
        rw [foldl_scatter (tablesOf 5 _)]
        case h => intro a p; exact modify_tablesOf _ _ _ _ _ _
  rw [tablesOf_getD _ hx hrow, Direct.product_eq ht u v f x hrow]
  simp only [zero_add, Finset.sum_apply, foldl_add_range, sum_range_25, mul_sum]
  conv_rhs => rw [sum_comm]; enter [2, p]; rw [sum_comm3]
  conv_rhs => rw [sum_comm3]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun y hy ↦ ?_
  rw [sum_eq_single x]
  rotate_left
  · intro x' hx' hne
    refine sum_eq_zero fun z _ ↦ sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ ?_
    simp only [mem_range] at hx'
    omega
  · simp [hx]
  refine sum_congr rfl fun z hz ↦ sum_congr rfl fun p hp ↦ ?_
  simp only [mem_range] at hj hy hz hp
  rw [show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega, single]
  have hP := first_add_lt ht hv hp
  simp only [Table.placed]
  by_cases hR : t.address p (z + 64 * plane j y) = row
  · rw [ite_eq_left ⟨rfl, hR⟩]
    simp only [hR, ↓reduceIte]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    simp only [Array.getD_ofFn _ hP _, Array.getD_ofFn _ hk _]
    rw [conjugates_getD _ hk, conjugates_getD _ hk, powersOf_getD u hP, chiAt_new v hj (by omega) hz,
      mul_assoc (f.getD k 0 * ofK (dualDecode k)), ← phi_mul, ← chiWeight_one]
  · rw [ite_eq_right fun h ↦ hR h.2]
    simp only [hR, ↓reduceIte, mul_zero, sum_const_zero]

omit ht hv in
/-- The raw weights for at most `64` factors. The Spec prover's tables of the units and of the lanes' forms hold `64`
twists. -/
theorem rawTable_eq (f : List E) (hf : f.length ≤ 64) {vars row : ℕ} (hrow : row < 2 ^ vars) :
    (Prover.rawTable packs u (Prover.Weights.new v) f vars).getD row 0 = rawWeight packs u v f row := by
  have hc : packs.calls = 16 * packs.count := by simp only [Packs.calls, Packs.count, pack]
  simp only [Prover.rawTable, List.foldl_flatMap, List.foldl_map]
  rw [foldl_raw hc, arrayOf_getD _ _ hrow, rawWeight]
  simp only [sum_raw_rows hc (Nat.two_pow_pos packs.log) row]
  by_cases h50 : row < 50 * packs.calls
  · have hP : row % packs.calls / 16 < packs.count := by
      have := Nat.mod_lt row (show 0 < packs.calls by omega); omega
    have hI : row % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hL : row / packs.calls < 50 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h50
    simp only [h50, ↓reduceIte, foldl_add_range, zero_add]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk64 : k < 64 := by simp only [mem_range] at hk; omega
    simp only [Array.getD_ofFn _ hI _, Array.getD_ofFn _ hk64 _]
    rw [conjugates_getD _ (mem_range.mp hk), powersOf_getD u hP, rawForms_new v hL hk64, rawForm_one u v]
    ring
  · simp only [h50, ↓reduceIte, mul_zero, sum_const_zero]

omit ht in
/-- **The Spec prover's twists are the bundle's.** -/
theorem terms_eq (W1 : Array K) {k : ℕ} (hk : k < 64) :
    (Prover.terms packs u (Prover.Weights.new v) W1
      (packs.tables.map (Prover.linearTables packs u (Prover.Weights.new v)))).getD k 0 =
      bundle packs (fun x ↦ W1.getD x 0) u v k := by
  rw [show bundle packs (fun x ↦ W1.getD x 0) u v k = rowSum packs u v (unitFactors k) (fun x ↦ W1.getD x 0) from rfl,
    rowSum, Prover.terms]
  dsimp only
  simp only [foldl_zip_getD _ _ hk]
  rw [add_comm]
  refine congrArg₂ (· + · : E → E → E) (congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)) ?_
  · have hP {p : ℕ} (hp : p < t.capacity) := first_add_lt ht hv hp
    rw [Array.getD_ofFn _ hk _, tableSum]
    refine congrArg₂ (· + · : E → E → E) ?_ ?_
    · rw [unitFactors_getD k (by norm_num)]
      simp only [foldl_add_range, zero_add]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, one_mul]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [pair]
        refine sum_congr rfl fun row hrow ↦ ?_
        rw [scale_eq, linearTables_eq packs u v ht hv (mem_range.mp hx) (mem_range.mp hrow), slotWord]
        rfl
      · simp only [hk0, Ne.symm hk0, ↓reduceIte, zero_mul]
    · rw [replicate_eq, foldl_scatter (arrayOf 64)]
      case h =>
        intro a j
        rw [foldl_scatter (arrayOf 64)]
        case h =>
          intro a l
          rw [foldl_scatter (arrayOf 64)]
          case h => intro a z; exact ofFn_add_arrayOf 64 a _
      simp only [arrayOf_getD _ _ hk, Pi.add_apply, Finset.sum_apply, hk, ↓reduceDIte, zero_add, zipIdx_map_range,
        List.foldl_map, foldl_add_range, pair_productWeight ht, mul_assoc,
        sum_unitFactors k hk]
      simp only [mul_sum, sum_range_25]
      conv_rhs => enter [2, x]; rw [sum_comm3]
      conv_rhs => rw [sum_comm3]; enter [2, j, 2, y]; rw [sum_comm]
      refine sum_congr rfl fun j hj ↦ sum_congr rfl fun y hy ↦ sum_congr rfl fun x hx ↦ sum_congr rfl fun z hz ↦
        sum_congr rfl fun p hp ↦ ?_
      simp only [mem_range] at hj hy hx hz hp
      simp only [Array.getD_ofFn _ (hP hp) _]
      rw [show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega, scale_eq, ofK_mul,
        conjugates_getD _ hk, conjugates_getD _ hk, powersOf_getD u (hP hp), chiAt_new v hj (by omega) hz,
        chiWeight_one u v, phi_mul]
      simp only [slotWord, Table.placed]
      ring
  · rw [Array.getD_ofFn _ hk _,
      pair_rawWeight packs (rawRows_eq packs).ge, sum_unitFactors k hk]
    simp only [foldl_add_range, zero_add]
    rw [sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun l hl ↦ ?_
    simp only [mem_range] at hp hi hl
    simp only [Array.getD_ofFn _ hi _, Array.getD_ofFn _ hk _, Array.getD_ofFn _ hp _]
    rw [scale_eq, ofK_mul, conjugates_getD _ hk, powersOf_getD u hp, rawForms_new v hl hk, rawForm_one u v, rawWord]
    ring_nf

end Honest

end Pi1.Proof

end
