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

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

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

-- From the scratch theorem K4.Direct.linearTables_eq (SPARE-LEAN/Spare.lean).
set_option warningAsError false in
theorem linearTables_eq {x row : ℕ} (hx : x < 5) (hrow : row < 2 ^ t.rowVars) :
    ((Prover.linearTables packs u (Prover.Weights.new v) t).getD x #[]).getD row 0 = linearWeight t u v x row := by sorry  -- STUBBED_PROOF

-- From the scratch theorem K4.Direct.productTables_eq (SPARE-LEAN/Spare.lean).
set_option warningAsError false in
theorem productTables_eq (f : List E) {x row : ℕ} (hx : x < 5) (hrow : row < 2 ^ t.rowVars) :
    ((Prover.productTables packs u (Prover.Weights.new v) t f).getD x #[]).getD row 0 =
      productWeight t u v f x row := by sorry  -- STUBBED_PROOF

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
-- From the scratch theorem K4.Direct.terms_eq (SPARE-LEAN/Spare.lean).
set_option warningAsError false in
/-- **The Spec prover's twists are the bundle's.** -/
theorem terms_eq (W1 : Array K) {k : ℕ} (hk : k < 64) :
    (Prover.terms packs u (Prover.Weights.new v) W1
      (packs.tables.map (Prover.linearTables packs u (Prover.Weights.new v)))).getD k 0 =
      bundle packs (fun x ↦ W1.getD x 0) u v k := by sorry  -- STUBBED_PROOF

end Pi1.Proof.Honest

end
