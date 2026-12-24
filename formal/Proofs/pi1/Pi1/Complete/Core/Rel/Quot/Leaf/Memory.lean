-- New here: the memory's leaf quotient is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Common
public import Pi1.Complete.Core.Rel.Heap

/-!
# The memory's leaf quotient

`memoryLeafQuotient lm memory address rNovel` divides **`memNum`** `= R · D_fin + D_init` by `w_lm`: `R` the heap
block's polynomial, `D_fin` and `D_init` the memory tuple's fingerprint (`memPrintP`, `Bus::memory` on the columns'
polynomials) at the final counts' column and at count `1`. At `ω_i`, `i < 2^lm`, it is `R(ω_i) D_fin(ω_i) + D_init(ω_i)`,
zero when the heap's leaf `i` is `D_init / D_fin` (`HeapFacts.leaf`). **`memoryLeafQuotient_exact`**: then the
quotient is exact and fits its count `2^lm − 1`; **`memoryLeafQuotient_honest`**: on `c2Of`'s arguments.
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

/-! ## The memory tuple's fingerprint -/

theorem memoryPrint_three (w : Array E) (β a c l0 l1 l2 : E) :
    memoryPrint w β a c [l0, l1, l2] = β + w.getD 0 0 * sepMem + w.getD 1 0 * a + w.getD 2 0 * c +
      w.getD 3 0 * l0 + w.getD 4 0 * l1 + w.getD 5 0 * l2 := rfl

/-- **`Bus::memory` on polynomials**: `β + w_0 SEP_MEM + w_1 A + w_2 C + Σ_k w_(3+k) L_k`. -/
noncomputable def memPrintP (w : Array E) (β : E) (A Cnt L0 L1 L2 : E[X]) : E[X] :=
  C (β + w.getD 0 0 * sepMem) + C (w.getD 1 0) * A + C (w.getD 2 0) * Cnt + C (w.getD 3 0) * L0 +
    C (w.getD 4 0) * L1 + C (w.getD 5 0) * L2

/-- `memPrintP` evaluates to `memoryPrint` of the evaluations. -/
theorem memPrintP_eval (w : Array E) (β : E) (A Cnt L0 L1 L2 : E[X]) (x : E) :
    (memPrintP w β A Cnt L0 L1 L2).eval x =
      memoryPrint w β (A.eval x) (Cnt.eval x) [L0.eval x, L1.eval x, L2.eval x] := by
  rw [memoryPrint_three]
  simp only [memPrintP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

theorem memPrintP_natDegree {w : Array E} {β : E} {A Cnt L0 L1 L2 : E[X]} {n : ℕ} (hn : 0 < n)
    (hA : A.natDegree < n) (hC : Cnt.natDegree < n) (h0 : L0.natDegree < n) (h1 : L1.natDegree < n)
    (h2 : L2.natDegree < n) : (memPrintP w β A Cnt L0 L1 L2).natDegree < n := by
  unfold memPrintP
  refine natDegree_lt_add (natDegree_lt_add (natDegree_lt_add (natDegree_lt_add (natDegree_lt_add
    (natDegree_C_lt _ hn) (natDegree_C_mul_lt hA)) (natDegree_C_mul_lt hC)) (natDegree_C_mul_lt h0))
    (natDegree_C_mul_lt h1)) (natDegree_C_mul_lt h2)

/-! ## The numerator -/

/-- **The memory's leaf numerator** `R · D_fin + D_init`. -/
noncomputable def memNum (lm : ℕ) (memory : List (Array K)) (address : Array K) (R : E[X]) (w : Array E) (β : E) :
    E[X] :=
  R * memPrintP w β (memPoly lm address) (memPoly lm (memory.getD 3 #[])) (memPoly lm (memory.getD 0 #[]))
      (memPoly lm (memory.getD 1 #[])) (memPoly lm (memory.getD 2 #[])) +
    memPrintP w β (memPoly lm address) 1 (memPoly lm (memory.getD 0 #[])) (memPoly lm (memory.getD 1 #[]))
      (memPoly lm (memory.getD 2 #[]))

theorem memNum_natDegree {lm : ℕ} (memory : List (Array K)) (address : Array K) {R : E[X]}
    (hR : R.natDegree < 2 ^ lm) (w : Array E) (β : E) :
    (memNum lm memory address R w β).natDegree < 2 ^ lm - 1 + 2 ^ lm := by
  have hp : 0 < 2 ^ lm := by positivity
  have hfin := memPrintP_natDegree (w := w) (β := β) hp (natDegree_memPoly_lt lm address)
    (natDegree_memPoly_lt lm (memory.getD 3 #[])) (natDegree_memPoly_lt lm (memory.getD 0 #[]))
    (natDegree_memPoly_lt lm (memory.getD 1 #[])) (natDegree_memPoly_lt lm (memory.getD 2 #[]))
  have hinit := memPrintP_natDegree (w := w) (β := β) (Cnt := 1) hp (natDegree_memPoly_lt lm address)
    (by rw [natDegree_one]; exact hp) (natDegree_memPoly_lt lm (memory.getD 0 #[]))
    (natDegree_memPoly_lt lm (memory.getD 1 #[])) (natDegree_memPoly_lt lm (memory.getD 2 #[]))
  unfold memNum
  refine natDegree_lt_add ((natDegree_mul_le).trans_lt ?_) (by omega)
  omega

/-! ## The piece -/

/-- `memoryLeafQuotient`'s piece. -/
def memPiece (lm : ℕ) (memory : List (Array K)) (address : Array K) (rNovel : Array E) (weights : Array E)
    (beta : E) (first p : ℕ) : Array E :=
  let mem := memory.map fun c ↦ valuesOnK lm c first p
  let addr := valuesOnK lm address first p
  let rv := valuesOnE lm rNovel first p
  Array.ofFn (n := 2 ^ p) fun i ↦
    let m := fun k ↦ ofK ((mem.getD k #[]).getD i.val 0)
    let a := ofK (addr.getD i.val 0)
    let limbs := [m 0, m 1, m 2]
    (rv.getD i.val 0 * memoryPrint weights beta a (m 3) limbs + memoryPrint weights beta a 1 limbs) *
      wInv lm (first + i.val)

theorem memoryLeafQuotient_eq (lm : ℕ) (memory : List (Array K)) (address : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    memoryLeafQuotient lm memory address rNovel weights beta count =
      prefixQuotient lm count (memPiece lm memory address rNovel weights beta) := rfl

/-- In range, `getD` of a mapped list is `f` of `getD`. -/
theorem getD_map_of_lt {α β : Type} (l : List α) (f : α → β) (d : α) (d' : β) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d' = f (l.getD k d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- **The pieces are the numerator's values over `w_lm`.** -/
theorem memPiece_spec {lm : ℕ} (hlm : lm ≤ basisSize) {memory : List (Array K)} (hlen : memory.length = 4)
    (hsz : ∀ k < 4, (memory.getD k #[]).size = 2 ^ lm) {address : Array K} (haddr : address.size = 2 ^ lm)
    {heap : Array E} {pos : ℕ} (hpos : pos + 2 ^ lm ≤ heap.size) (w : Array E) (β : E) {first p : ℕ}
    (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    (memPiece lm memory address (coefficientsE lm 0 (heap.extract pos (pos + 2 ^ lm))) w β first p).size = 2 ^ p ∧
      ∀ i < 2 ^ p, (memPiece lm memory address (coefficientsE lm 0 (heap.extract pos (pos + 2 ^ lm))) w β first p).getD
        i 0 = (memNum lm memory address (blockPoly lm heap pos) w β).eval (ofK (point (first + i))) *
          wInv lm (first + i) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  unfold memPiece
  rw [getD_ofFn _ hi]
  simp only
  have hm : ∀ k < 4, ofK (((memory.map fun c ↦ valuesOnK lm c first p).getD k #[]).getD i 0) =
      (memPoly lm (memory.getD k #[])).eval (ofK (point (first + i))) := by
    intro k hk
    rw [getD_map_of_lt memory _ #[] #[] (by omega), ofK_valuesOnK hlm _ (hsz k hk) hdiv hlt hi]
  rw [hm 0 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num), hm 3 (by norm_num),
    ofK_valuesOnK hlm _ haddr hdiv hlt hi, blockPoly_valuesOnE hlm hpos hdiv hlt hi]
  unfold memNum
  rw [Polynomial.eval_add, Polynomial.eval_mul, memPrintP_eval, memPrintP_eval, Polynomial.eval_one]

/-! ## Exactness -/

/-- **The memory's leaf quotient is exact** when its numerator vanishes on `V_lm`: the `Q` with
`memNum = Q · w_lm`, `Q`'s coefficients `q` zero from `2^lm − 1` on; its check holds, it fits. -/
theorem memoryLeafQuotient_exact {lm : ℕ} (hlm : 2 ≤ lm) (hlm30 : lm ≤ 30) {memory : List (Array K)}
    (hlen : memory.length = 4) (hsz : ∀ k < 4, (memory.getD k #[]).size = 2 ^ lm) {address : Array K}
    (haddr : address.size = 2 ^ lm) {heap : Array E} {pos : ℕ} (hpos : pos + 2 ^ lm ≤ heap.size) (w : Array E) (β : E)
    (hvan : ∀ j < 2 ^ lm, (memNum lm memory address (blockPoly lm heap pos) w β).eval (ofK (point j)) = 0) :
    ∃ q : ℕ → E, (∀ a, 2 ^ lm - 1 ≤ a → q a = 0) ∧
      memNum lm memory address (blockPoly lm heap pos) w β = nov 0 basisSize q * digitPoly lm ∧
      (memoryLeafQuotient lm memory address (coefficientsE lm 0 (heap.extract pos (pos + 2 ^ lm))) w β
          (2 ^ lm - 1)).novel = Array.ofFn (n := T (prefixSizes (2 ^ lm - 1) (lm - 2))) (fun a ↦ q a.val) ∧
      (memoryLeafQuotient lm memory address (coefficientsE lm 0 (heap.extract pos (pos + 2 ^ lm))) w β
          (2 ^ lm - 1)).holds = true ∧
      (memoryLeafQuotient lm memory address (coefficientsE lm 0 (heap.extract pos (pos + 2 ^ lm))) w β
          (2 ^ lm - 1)).fits = true := by
  have h30 : 2 ^ lm ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlm30
  have hlm36 : lm ≤ basisSize := by unfold basisSize; omega
  rw [memoryLeafQuotient_eq]
  exact prefixQuotient_exact (r := lm) (d := lm) (by omega) le_rfl
    (by have : (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 32 := by norm_num
        omega)
    hvan (memNum_natDegree memory address (natDegree_blockPoly_lt lm heap pos) w β)
    (fun first p _ hdiv _ hlt ↦ memPiece_spec hlm36 hlen hsz haddr hpos w β hdiv hlt)

/-! ## On the honest trace -/

/-- The honest memory columns (`c2Of`'s `memory`). -/
def honestMemory (trace : Trace) : List (Array K) :=
  (List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])

/-- The honest addresses' column (`c2Of`'s `address`). -/
def honestAddress (lm : ℕ) : Array K := novelK lm (Array.ofFn (n := 2 ^ lm) fun i ↦ Spec.KeccakVm.gk i.val)

theorem honestMemory_length (trace : Trace) : (honestMemory trace).length = 4 := by simp [honestMemory]

/-- Honest memory column `k < 4` is `novelK` of the trace's memory column. -/
theorem honestMemory_getD (trace : Trace) {k : ℕ} (hk : k < 4) :
    (honestMemory trace).getD k #[] = novelK trace.shape.logMemory (trace.memory.getD k #[]) := by
  unfold honestMemory
  rw [getD_map_of_lt _ _ 0 #[] (by simpa using hk), List.getD_eq_getElem?_getD, List.getElem?_range hk]
  rfl

/-- **The memory's leaf numerator vanishes on `V_lm`** at a memory block of a heap with its facts. -/
theorem memNum_vanishes {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .memory) (hbr : b.r = trace.shape.logMemory)
    (hlm : trace.shape.logMemory ≤ basisSize) :
    ∀ j < 2 ^ trace.shape.logMemory, (memNum trace.shape.logMemory (honestMemory trace)
      (honestAddress trace.shape.logMemory) (blockPoly trace.shape.logMemory heap b.position) weights beta).eval
        (ofK (point j)) = 0 := by
  intro j hj
  have hpos : b.position + 2 ^ trace.shape.logMemory ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  set lm := trace.shape.logMemory
  have hcol : ∀ k < 4, (memPoly lm ((honestMemory trace).getD k #[])).eval (ofK (point j)) =
      ofK (trace.memoryCell k j) := by
    intro k hk
    rw [honestMemory_getD trace hk, memPoly_novelK hlm _ hj]
    rfl
  have haddr : (memPoly lm (honestAddress lm)).eval (ofK (point j)) = ofK (Spec.KeccakVm.gk j) := by
    rw [honestAddress, memPoly_novelK hlm _ hj, getD_ofFn _ hj]
  have hleaf := hH.leaf b hb j (by rw [hbr]; exact hj)
  rw [hleaves] at hleaf
  unfold memNum
  rw [Polynomial.eval_add, Polynomial.eval_mul, memPrintP_eval, memPrintP_eval, Polynomial.eval_one, hcol 0 (by norm_num), hcol 1 (by norm_num),
    hcol 2 (by norm_num), hcol 3 (by norm_num), haddr, blockPoly_eval hlm hpos hj]
  apply add_eq_zero_of_eq
  exact hleaf

/-- **The memory's leaf quotient on the honest trace** (`c2Of`'s arguments, a memory block of the heap): exact, its
check holds, it fits. -/
theorem memoryLeafQuotient_honest {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) {b : Spec.Pi1.Block}
    (hb : b ∈ trace.shape.heap.blocks) (hleaves : b.leaves = .memory) (hbr : b.r = trace.shape.logMemory)
    (hlm : 2 ≤ trace.shape.logMemory) (hlm30 : trace.shape.logMemory ≤ 30) :
    let lm := trace.shape.logMemory
    ∃ q : ℕ → E, (∀ a, 2 ^ lm - 1 ≤ a → q a = 0) ∧
      memNum lm (honestMemory trace) (honestAddress lm) (blockPoly lm heap b.position) weights beta =
        nov 0 basisSize q * digitPoly lm ∧
      (memoryLeafQuotient lm (honestMemory trace) (honestAddress lm)
          (coefficientsE lm 0 (heap.extract b.position (b.position + 2 ^ lm))) weights beta (2 ^ lm - 1)).novel =
        Array.ofFn (n := T (prefixSizes (2 ^ lm - 1) (lm - 2))) (fun a ↦ q a.val) ∧
      (memoryLeafQuotient lm (honestMemory trace) (honestAddress lm)
          (coefficientsE lm 0 (heap.extract b.position (b.position + 2 ^ lm))) weights beta (2 ^ lm - 1)).holds =
        true ∧
      (memoryLeafQuotient lm (honestMemory trace) (honestAddress lm)
          (coefficientsE lm 0 (heap.extract b.position (b.position + 2 ^ lm))) weights beta (2 ^ lm - 1)).fits =
        true := by
  have hpos : b.position + 2 ^ trace.shape.logMemory ≤ heap.size := by
    rw [hH.size, ← hbr]; exact (hH.leafLevel b hb).2
  intro lm
  have hlm36 : lm ≤ basisSize := by unfold basisSize; omega
  exact memoryLeafQuotient_exact hlm hlm30 (honestMemory_length trace)
    (fun k hk ↦ by rw [honestMemory_getD trace hk, novelK_size]) (novelK_size _ _) hpos weights beta
    (memNum_vanishes hH hb hleaves hbr hlm36)

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.memoryLeafQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.memoryLeafQuotient_exact

/-- info: 'Pi1.Complete.Core.Quot.memoryLeafQuotient_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.memoryLeafQuotient_honest
