-- New here: the bytecode's leaf quotient is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Memory

/-!
# The bytecode's leaf quotient

`bytecodeLeafQuotient lb slots final rNovel` divides **`bcNum`** `= R · D_fin + D_init` by `w_lb`: `R` the heap
block's polynomial, `D_fin` and `D_init` the instruction tuple's fingerprint (`bcPrintP`, `Bus::bytecode` on the
slots' polynomials) with slot `2` the final counts' column and `1`. At `ω_i` it is zero when the heap's leaf `i` is
`D_init / D_fin` (`HeapFacts.leaf`). **`bytecodeLeafQuotient_exact`**, **`bytecodeLeafQuotient_honest`** (`c2Of`'s
arguments).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover Spec.KeccakVm
open Base.Novel (nov natDegree_nov_lt)
open Base.Novel (getD_ofFn)

/-! ## The instruction tuple's fingerprint -/

theorem bytecodePrint_eq_sum (w : Array E) (β : E) (slot : ℕ → E) :
    bytecodePrint w β slot = β + ∑ s ∈ range 16, w.getD s 0 * slot s :=
  foldl_range_add (fun s ↦ w.getD s 0 * slot s) 16 β

/-- **`Bus::bytecode` on polynomials**: `β + Σ_s w_s S_s`. -/
noncomputable def bcPrintP (w : Array E) (β : E) (S : ℕ → E[X]) : E[X] := C β + ∑ s ∈ range 16, C (w.getD s 0) * S s

/-- `bcPrintP` evaluates to `bytecodePrint` of the evaluated slots. -/
theorem bcPrintP_eval (w : Array E) (β : E) (S : ℕ → E[X]) (x : E) :
    (bcPrintP w β S).eval x = bytecodePrint w β fun s ↦ (S s).eval x := by
  rw [bytecodePrint_eq_sum]
  simp only [bcPrintP, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul]

theorem bcPrintP_natDegree {w : Array E} {β : E} {S : ℕ → E[X]} {n : ℕ} (hn : 0 < n)
    (hS : ∀ s, (S s).natDegree < n) : (bcPrintP w β S).natDegree < n := by
  unfold bcPrintP
  refine natDegree_lt_add (natDegree_C_lt _ hn) ?_
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨hn, fun s _ ↦ natDegree_C_mul_lt (hS s)⟩

/-! ## The numerator -/

/-- The slots' polynomials, slot `2` given. -/
noncomputable def slotPolys (lb : ℕ) (slots : ℕ → Array K) (two : E[X]) (s : ℕ) : E[X] :=
  if s = 2 then two else memPoly lb (slots s)

/-- **The bytecode's leaf numerator** `R · D_fin + D_init`. -/
noncomputable def bcNum (lb : ℕ) (slots : ℕ → Array K) (final : Array K) (R : E[X]) (w : Array E) (β : E) : E[X] :=
  R * bcPrintP w β (slotPolys lb slots (memPoly lb final)) + bcPrintP w β (slotPolys lb slots 1)

theorem bcNum_natDegree {lb : ℕ} (slots : ℕ → Array K) (final : Array K) {R : E[X]} (hR : R.natDegree < 2 ^ lb)
    (w : Array E) (β : E) : (bcNum lb slots final R w β).natDegree < 2 ^ lb - 1 + 2 ^ lb := by
  have hp : 0 < 2 ^ lb := by positivity
  have hfin := bcPrintP_natDegree (w := w) (β := β) (S := slotPolys lb slots (memPoly lb final)) hp fun s ↦ by
    unfold slotPolys; split_ifs <;> exact natDegree_memPoly_lt _ _
  have hinit := bcPrintP_natDegree (w := w) (β := β) (S := slotPolys lb slots 1) hp fun s ↦ by
    unfold slotPolys; split_ifs
    · rw [natDegree_one]; exact hp
    · exact natDegree_memPoly_lt _ _
  unfold bcNum
  refine natDegree_lt_add ((natDegree_mul_le).trans_lt ?_) (by omega)
  omega

/-! ## The piece -/

/-- `bytecodeLeafQuotient`'s piece. -/
def bcPiece (lb : ℕ) (slots : ℕ → Array K) (final : Array K) (rNovel : Array E) (weights : Array E) (beta : E)
    (first p : ℕ) : Array E :=
  let vals := (List.range 16).map fun s ↦ if s = 2 then #[] else valuesOnK lb (slots s) first p
  let fin := valuesOnK lb final first p
  let rv := valuesOnE lb rNovel first p
  Array.ofFn (n := 2 ^ p) fun i ↦
    let slot := fun (count : E) (s : Nat) ↦ if s = 2 then count else ofK ((vals.getD s #[]).getD i.val 0)
    (rv.getD i.val 0 * bytecodePrint weights beta (slot (ofK (fin.getD i.val 0))) +
      bytecodePrint weights beta (slot 1)) * wInv lb (first + i.val)

theorem bytecodeLeafQuotient_eq (lb : ℕ) (slots : ℕ → Array K) (final : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    bytecodeLeafQuotient lb slots final rNovel weights beta count =
      prefixQuotient lb count (bcPiece lb slots final rNovel weights beta) := rfl

/-- `bytecodePrint` reads its 16 slots only. -/
theorem bytecodePrint_congr (w : Array E) (β : E) {f g : ℕ → E} (h : ∀ s < 16, f s = g s) :
    bytecodePrint w β f = bytecodePrint w β g := by
  rw [bytecodePrint_eq_sum, bytecodePrint_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun s hs ↦ by rw [h s (Finset.mem_range.mp hs)]

/-- **The pieces are the numerator's values over `w_lb`.** -/
theorem bcPiece_spec {lb : ℕ} (hlb : lb ≤ basisSize) {slots : ℕ → Array K} (hsz : ∀ s < 16, (slots s).size = 2 ^ lb)
    {final : Array K} (hfin : final.size = 2 ^ lb) {heap : Array E} {pos : ℕ} (hpos : pos + 2 ^ lb ≤ heap.size)
    (w : Array E) (β : E) {first p : ℕ} (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    (bcPiece lb slots final (coefficientsE lb 0 (heap.extract pos (pos + 2 ^ lb))) w β first p).size = 2 ^ p ∧
      ∀ i < 2 ^ p, (bcPiece lb slots final (coefficientsE lb 0 (heap.extract pos (pos + 2 ^ lb))) w β first p).getD
        i 0 = (bcNum lb slots final (blockPoly lb heap pos) w β).eval (ofK (point (first + i))) *
          wInv lb (first + i) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  unfold bcPiece
  rw [getD_ofFn _ hi]
  simp only
  have hslot : ∀ (two : E[X]) (count : E), two.eval (ofK (point (first + i))) = count →
      ∀ s < 16, (if s = 2 then count else
        ofK ((((List.range 16).map fun s ↦ if s = 2 then #[] else valuesOnK lb (slots s) first p).getD s #[]).getD
          i 0)) = (slotPolys lb slots two s).eval (ofK (point (first + i))) := by
    intro two count htwo s hs
    unfold slotPolys
    split_ifs with h2
    · exact htwo.symm
    · rw [getD_map_of_lt _ _ 0 #[] (by simpa using hs), List.getD_eq_getElem?_getD, List.getElem?_range hs]
      simp only [Option.getD_some, if_neg h2]
      exact ofK_valuesOnK hlb _ (hsz s hs) hdiv hlt hi
  rw [bytecodePrint_congr w β (hslot _ _ (ofK_valuesOnK hlb _ hfin hdiv hlt hi).symm),
    bytecodePrint_congr w β (hslot 1 1 Polynomial.eval_one), blockPoly_valuesOnE hlb hpos hdiv hlt hi]
  unfold bcNum
  rw [Polynomial.eval_add, Polynomial.eval_mul, bcPrintP_eval, bcPrintP_eval]

/-! ## Exactness -/

/-- **The bytecode's leaf quotient is exact** when its numerator vanishes on `V_lb`. -/
theorem bytecodeLeafQuotient_exact {lb : ℕ} (hlb : 2 ≤ lb) (hlb30 : lb ≤ 30) {slots : ℕ → Array K}
    (hsz : ∀ s < 16, (slots s).size = 2 ^ lb) {final : Array K} (hfin : final.size = 2 ^ lb) {heap : Array E}
    {pos : ℕ} (hpos : pos + 2 ^ lb ≤ heap.size) (w : Array E) (β : E)
    (hvan : ∀ j < 2 ^ lb, (bcNum lb slots final (blockPoly lb heap pos) w β).eval (ofK (point j)) = 0) :
    ∃ q : ℕ → E, (∀ a, 2 ^ lb - 1 ≤ a → q a = 0) ∧
      bcNum lb slots final (blockPoly lb heap pos) w β = nov 0 basisSize q * digitPoly lb ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract pos (pos + 2 ^ lb))) w β
          (2 ^ lb - 1)).novel = Array.ofFn (n := T (prefixSizes (2 ^ lb - 1) (lb - 2))) (fun a ↦ q a.val) ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract pos (pos + 2 ^ lb))) w β
          (2 ^ lb - 1)).holds = true ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract pos (pos + 2 ^ lb))) w β
          (2 ^ lb - 1)).fits = true := by
  have h30 : 2 ^ lb ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlb30
  have hlb36 : lb ≤ basisSize := by unfold basisSize; omega
  rw [bytecodeLeafQuotient_eq]
  exact prefixQuotient_exact (r := lb) (d := lb) (by omega) le_rfl
    (by have : (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 32 := by norm_num
        omega)
    hvan (bcNum_natDegree slots final (natDegree_blockPoly_lt lb heap pos) w β)
    (fun first p _ hdiv _ hlt ↦ bcPiece_spec hlb36 hsz hfin hpos w β hdiv hlt)

/-! ## On the honest trace -/

/-- The honest slots' columns (`c2Of`'s `slots`). -/
def honestSlots (lb : ℕ) (program : Spec.KeccakVm.Program) : Array (Array K) :=
  Array.ofFn (n := 16) fun s ↦ novelK lb (Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlotOf program.tuples s.val i.val)

/-- Honest slot `s < 16` is `novelK` of the program's slot `s`. -/
theorem honestSlots_getD (lb : ℕ) (program : Spec.KeccakVm.Program) {s : ℕ} (hs : s < 16) :
    (honestSlots lb program).getD s #[] =
      novelK lb (Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlotOf program.tuples s i.val) := by
  unfold honestSlots; rw [getD_ofFn _ hs]

/-- **The bytecode's leaf numerator vanishes on `V_lb`** at a bytecode block of a heap with its facts. -/
theorem bcNum_vanishes {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .bytecode) (hbr : b.r = trace.shape.logBytecode)
    (hlb : trace.shape.logBytecode ≤ basisSize) :
    ∀ j < 2 ^ trace.shape.logBytecode, (bcNum trace.shape.logBytecode
      ((honestSlots trace.shape.logBytecode program).getD · #[]) (novelK trace.shape.logBytecode trace.bytecodeFinal)
        (blockPoly trace.shape.logBytecode heap b.position) weights beta).eval (ofK (point j)) = 0 := by
  intro j hj
  have hpos : b.position + 2 ^ trace.shape.logBytecode ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  set lb := trace.shape.logBytecode
  have hslot : ∀ (two : E[X]) (count : K), two.eval (ofK (point j)) = ofK count → ∀ s < 16,
      (slotPolys lb ((honestSlots lb program).getD · #[]) two s).eval (ofK (point j)) =
        ofK (if s = 2 then count else tupleSlotOf program.tuples s j) := by
    intro two count htwo s hs
    unfold slotPolys
    split_ifs with h2
    · exact htwo
    · dsimp only
      rw [honestSlots_getD lb program hs, memPoly_novelK hlb _ hj, getD_ofFn _ hj]
  have hleaf := hH.leaf b hb j (by rw [hbr]; exact hj)
  rw [hleaves] at hleaf
  unfold bcNum
  rw [Polynomial.eval_add, Polynomial.eval_mul, bcPrintP_eval, bcPrintP_eval, blockPoly_eval hlb hpos hj,
    bytecodePrint_congr weights beta (hslot _ (trace.bytecodeFinal.getD j 0) (memPoly_novelK hlb _ hj)),
    bytecodePrint_congr weights beta (hslot 1 1 (by rw [Polynomial.eval_one, ofK_one']))]
  exact add_eq_zero_of_eq hleaf

/-- **The bytecode's leaf quotient on the honest trace** (`c2Of`'s arguments, a bytecode block of the heap): exact, its
check holds, it fits. -/
theorem bytecodeLeafQuotient_honest {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .bytecode) (hbr : b.r = trace.shape.logBytecode)
    (hlb : 2 ≤ trace.shape.logBytecode) (hlb30 : trace.shape.logBytecode ≤ 30) :
    let lb := trace.shape.logBytecode
    let slots := ((honestSlots lb program).getD · #[])
    let final := novelK lb trace.bytecodeFinal
    ∃ q : ℕ → E, (∀ a, 2 ^ lb - 1 ≤ a → q a = 0) ∧
      bcNum lb slots final (blockPoly lb heap b.position) weights beta = nov 0 basisSize q * digitPoly lb ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract b.position (b.position + 2 ^ lb)))
          weights beta (2 ^ lb - 1)).novel =
        Array.ofFn (n := T (prefixSizes (2 ^ lb - 1) (lb - 2))) (fun a ↦ q a.val) ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract b.position (b.position + 2 ^ lb)))
          weights beta (2 ^ lb - 1)).holds = true ∧
      (bytecodeLeafQuotient lb slots final (coefficientsE lb 0 (heap.extract b.position (b.position + 2 ^ lb)))
          weights beta (2 ^ lb - 1)).fits = true := by
  have hpos : b.position + 2 ^ trace.shape.logBytecode ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  intro lb slots final
  have hlb36 : lb ≤ basisSize := by unfold basisSize; omega
  exact bytecodeLeafQuotient_exact hlb hlb30 (fun s hs ↦ by
      show ((honestSlots lb program).getD s #[]).size = _
      rw [honestSlots_getD lb program hs, novelK_size]) (novelK_size _ _) hpos weights beta
    (bcNum_vanishes hH hb hleaves hbr hlb36)

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.bytecodeLeafQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.bytecodeLeafQuotient_exact

/-- info: 'Pi1.Complete.Core.Quot.bytecodeLeafQuotient_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.bytecodeLeafQuotient_honest
