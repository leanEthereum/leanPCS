-- New here: `Q_W`'s public part is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Prefix
public import Pi1.Complete.Core.Rel.TraceFacts

/-!
# `Q_W`'s public part

`publicQuotient lm memory gs lines` divides `N = Σ_k g_k (M_k + I_k)` by `w_1` (`M_k` memory limb `k`'s polynomial,
`I_k(x) = low_k + x (low_k + high_k)` the public input's line): `N` vanishes at `ω_0 = 0` and `ω_1 = 1` when the memory
holds the public input in cells `0` and `1` (**`publicQuotient_exact`**), so the quotient is exact and fits its count
`2^lm − 2`. **`publicQuotient_honest`**: on a placed trace with its facts (`TraceFacts`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov natDegree_nov_lt)
open Membership.Completeness.Honest (getD_ofFn)

/-- A `K` column's polynomial over `E` from its `2^lm` novel coefficients. -/
noncomputable def memPoly (lm : ℕ) (col : Array K) : E[X] := nov 0 lm fun j ↦ ofK (col.getD j 0)

/-- **The public part's numerator**: `Σ_k g_k (M_k + low_k + X (low_k + high_k))`, in the prover's order. -/
noncomputable def pubNum (lm : ℕ) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) : E[X] :=
  (gs.zip lines).zipIdx.foldl (fun acc ((g, (low, high)), k) ↦
    acc + C g * (memPoly lm (memory.getD k #[]) + C (ofK low) + X * C (ofK (low + high)))) 0

theorem memPoly_eval (lm : ℕ) (col : Array K) (x : K) :
    (memPoly lm col).eval (ofK x) = ofK ((nov 0 lm fun j ↦ col.getD j 0).eval x) := by
  have h := Membership.Completeness.Honest.map_nov lm (fun j ↦ col.getD j 0)
  simp only [algebraMap_apply_eq_ofK] at h
  unfold memPoly
  rw [← h, Membership.Completeness.Honest.map_eval_ofK]

theorem foldl_eval_pub (lm : ℕ) (memory : List (Array K)) (x : K) (m : ℕ → K)
    (hm : ∀ k, (memPoly lm (memory.getD k #[])).eval (ofK x) = ofK (m k)) :
    ∀ (l : List ((E × (K × K)) × ℕ)) (acc : E[X]),
      (l.foldl (fun acc ((g, (low, high)), k) ↦
        acc + C g * (memPoly lm (memory.getD k #[]) + C (ofK low) + X * C (ofK (low + high)))) acc).eval (ofK x) =
      l.foldl (fun acc ((g, (low, high)), k) ↦ acc + g * ofK (m k + low + x * (low + high))) (acc.eval (ofK x))
  | [], acc => rfl
  | ((g, (low, high)), k) :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_eval_pub lm memory x m hm l]
    congr 1
    show _ = eval (ofK x) acc + g * ofK (m k + low + x * (low + high))
    rw [eval_add, eval_mul, eval_C, eval_add, eval_add, eval_mul, eval_C, eval_C, eval_X, hm k]
    simp only [FlockSound.Uni.tx_ofK_add, ofK_mul']

theorem natDegree_lt_add {a b : E[X]} {n : ℕ} (ha : a.natDegree < n) (hb : b.natDegree < n) : (a + b).natDegree < n :=
  (natDegree_add_le a b).trans_lt (max_lt ha hb)

theorem pubNum_natDegree {lm : ℕ} (hlm : 1 ≤ lm) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) :
    (pubNum lm memory gs lines).natDegree < 2 ^ lm := by
  have h2 : 2 ≤ 2 ^ lm := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
  unfold pubNum
  suffices h : ∀ (l : List ((E × (K × K)) × ℕ)) (acc : E[X]), acc.natDegree < 2 ^ lm →
      (l.foldl (fun acc ((g, (low, high)), k) ↦
        acc + C g * (memPoly lm (memory.getD k #[]) + C (ofK low) + X * C (ofK (low + high)))) acc).natDegree <
        2 ^ lm from h _ 0 (by rw [natDegree_zero]; positivity)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e l ih =>
    intro acc hacc
    obtain ⟨⟨g, low, high⟩, k⟩ := e
    rw [List.foldl_cons]
    apply ih
    refine natDegree_lt_add hacc ((natDegree_C_mul_le _ _).trans_lt ?_)
    refine natDegree_lt_add (natDegree_lt_add (natDegree_nov_lt _ _) (by rw [natDegree_C]; positivity)) ?_
    refine (natDegree_mul_le).trans_lt ?_
    rw [natDegree_X, natDegree_C]
    omega

/-- A sum of `g · ofK 0` terms is zero. -/
theorem foldl_pub_zero (x : K) (m : ℕ → K) :
    ∀ (l : List ((E × (K × K)) × ℕ)), (∀ e ∈ l, m e.2 + e.1.2.1 + x * (e.1.2.1 + e.1.2.2) = 0) → ∀ acc : E,
      l.foldl (fun acc ((g, (low, high)), k) ↦ acc + g * ofK (m k + low + x * (low + high))) acc = acc
  | [], _, acc => rfl
  | ((g, (low, high)), k) :: l, h, acc => by
    rw [List.foldl_cons]
    have h0 := h ((g, (low, high)), k) (by simp)
    simp only at h0
    show List.foldl _ (acc + g * ofK (m k + low + x * (low + high))) l = acc
    rw [h0, ofK_zero', mul_zero, add_zero]
    exact foldl_pub_zero x m l (fun e he ↦ h e (by simp [he])) acc

/-- `publicQuotient`'s piece. -/
def pubPiece (lm : ℕ) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) (first p : ℕ) : Array E :=
  let mem := memory.map fun c ↦ valuesOnK lm c first p
  Array.ofFn (n := 2 ^ p) fun i ↦
    let j := first + i.val
    let x := pointK j
    let sum := (gs.zip lines).zipIdx.foldl (fun acc ((g, (low, high)), k) ↦
      acc + g * ofK ((mem.getD k #[]).getD i.val 0 + low + x * (low + high))) 0
    sum * wInv 1 j

theorem publicQuotient_eq (lm : ℕ) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) :
    publicQuotient lm memory gs lines = prefixQuotient lm (2 ^ lm - 2) (pubPiece lm memory gs lines) := rfl

/-- An element of the public sum vanishes at `ω_0`, `ω_1`. -/
theorem elem_zero {lm : ℕ} {memory : List (Array K)} {gs : List E} {lines : List (K × K)}
    (hlines : ∀ k < (gs.zip lines).length, ∀ j < 2,
      (nov 0 lm fun i ↦ (memory.getD k #[]).getD i 0).eval (point j) =
        if j = 0 then (lines.getD k (0, 0)).1 else (lines.getD k (0, 0)).2)
    (j : ℕ) (hj : j < 2 ^ 1) (e : (E × (K × K)) × ℕ) (he : e ∈ (gs.zip lines).zipIdx) :
    (nov 0 lm fun i ↦ (memory.getD e.2 #[]).getD i 0).eval (point j) + e.1.2.1 +
      point j * (e.1.2.1 + e.1.2.2) = 0 := by
  have hk : e.2 < (gs.zip lines).length := by have := (List.mem_zipIdx he).2.1; simpa using this
  have hel : (gs.zip lines)[e.2] = e.1 := (List.mem_zipIdx he).2.2.symm
  rw [List.getElem_zip] at hel
  have hl : lines.getD e.2 (0, 0) = e.1.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [List.length_zip] at hk; omega)]
    simp only [Option.getD_some]
    rw [← hel]
  rw [hlines e.2 hk j (by simpa using hj), hl]
  have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
  rcases hj' with rfl | rfl
  · simp only [↓reduceIte, Membership.Claims.point_zero, zero_mul, add_zero, CharTwo.add_self_eq_zero]
  · simp only [one_ne_zero, ↓reduceIte, Membership.Completeness.Honest.point_one, one_mul]
    rw [show e.1.2.2 + e.1.2.1 + (e.1.2.1 + e.1.2.2) = (e.1.2.2 + e.1.2.2) + (e.1.2.1 + e.1.2.1) by ring,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- `N` vanishes at `ω_0` and `ω_1` when the memory holds the lines there. -/
theorem pubNum_vanishes {lm : ℕ} {memory : List (Array K)} {gs : List E} {lines : List (K × K)}
    (hlines : ∀ k < (gs.zip lines).length, ∀ j < 2,
      (nov 0 lm fun i ↦ (memory.getD k #[]).getD i 0).eval (point j) =
        if j = 0 then (lines.getD k (0, 0)).1 else (lines.getD k (0, 0)).2) :
    ∀ j < 2 ^ 1, (pubNum lm memory gs lines).eval (ofK (point j)) = 0 := by
  intro j hj
  unfold pubNum
  rw [foldl_eval_pub lm memory (point j) _ (fun k ↦ memPoly_eval lm _ (point j)), eval_zero]
  exact foldl_pub_zero (point j) (fun k ↦ (nov 0 lm fun i ↦ (memory.getD k #[]).getD i 0).eval (point j)) _
    (fun e he ↦ elem_zero hlines j hj e he) 0

/-- The pieces are `N`'s values over `w_1`. -/
theorem pubPiece_spec {lm : ℕ} {memory : List (Array K)} {gs : List E} {lines : List (K × K)}
    (hlm31 : lm ≤ 30) (hsize : ∀ k < memory.length, (memory.getD k #[]).size = 2 ^ lm)
    {first p : ℕ} (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    (pubPiece lm memory gs lines first p).size = 2 ^ p ∧ ∀ i < 2 ^ p,
      (pubPiece lm memory gs lines first p).getD i 0 =
        (pubNum lm memory gs lines).eval (ofK (point (first + i))) * wInv 1 (first + i) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  unfold pubPiece
  rw [getD_ofFn _ hi]
  simp only
  congr 1
  unfold pubNum
  rw [foldl_eval_pub lm memory (point (first + i))
    (fun k ↦ ((memory.map fun c ↦ valuesOnK lm c first p).getD k #[]).getD i 0) ?_, eval_zero]
  · rfl
  · intro k
    rw [memPoly_eval]
    congr 1
    by_cases hk : k < memory.length
    · have hs := hsize k hk
      have hmap : (memory.map fun c ↦ valuesOnK lm c first p).getD k #[] = valuesOnK lm (memory.getD k #[]) first p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hk]; rfl
      rw [hmap, valuesOnK_getD (by unfold basisSize; omega) _ hs hdiv hlt hi]
    · have hn1 : (memory.map fun c ↦ valuesOnK lm c first p).getD k #[] = #[] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_map]; omega)]; rfl
      have hn2 : memory.getD k #[] = #[] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hn1, hn2]
      have : (nov 0 lm fun j ↦ (#[] : Array K).getD j 0) = 0 := by
        rw [show (fun j ↦ (#[] : Array K).getD j 0) = fun _ ↦ 0 from funext fun j ↦ rfl]
        exact Membership.Completeness.Novel.nov_zero_fun lm
      rw [this, eval_zero]
      rfl

/-- **`Q_W`'s public part is exact**: the memory's limbs hold the lines' `low_k` at `ω_0` and `high_k` at `ω_1`. -/
theorem publicQuotient_exact {lm : ℕ} {memory : List (Array K)} {gs : List E} {lines : List (K × K)}
    (hlm : 1 ≤ lm) (hlm30 : lm ≤ 30) (hsize : ∀ k < memory.length, (memory.getD k #[]).size = 2 ^ lm)
    (hlines : ∀ k < (gs.zip lines).length, ∀ j < 2,
      (nov 0 lm fun i ↦ (memory.getD k #[]).getD i 0).eval (point j) =
        if j = 0 then (lines.getD k (0, 0)).1 else (lines.getD k (0, 0)).2) :
    ∃ q : ℕ → E, (∀ a, 2 ^ lm - 2 ≤ a → q a = 0) ∧
      pubNum lm memory gs lines = nov 0 basisSize q * digitPoly 1 ∧
      (publicQuotient lm memory gs lines).novel =
        Array.ofFn (n := T (prefixSizes (2 ^ lm - 2) (lm - 2))) (fun a ↦ q a.val) ∧
      (publicQuotient lm memory gs lines).holds = true ∧ (publicQuotient lm memory gs lines).fits = true := by
  have h2 : 2 ≤ 2 ^ lm := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
  have h30 : 2 ^ lm ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlm30
  have hdeg := pubNum_natDegree hlm memory gs lines
  rw [publicQuotient_eq]
  exact prefixQuotient_exact (r := lm) (d := 1) (count := 2 ^ lm - 2) (piece := pubPiece lm memory gs lines)
    (N := pubNum lm memory gs lines) (by omega) hlm
    (by have : (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 32 := by norm_num
        omega)
    (pubNum_vanishes hlines) (by rw [pow_one]; omega)
    (fun first p _ hdiv _ hlt ↦ pubPiece_spec hlm30 hsize hdiv hlt)

/-! ## On the honest trace -/

theorem novelK_size (m : ℕ) (values : Array K) : (novelK m values).size = 2 ^ m := by
  unfold novelK Spec.Pi1.novelCoefficients
  rw [Membership.Claims.Ntt.coefficients_size, Array.size_ofFn]

/-- **A column's novel coefficients interpolate it**: their polynomial at `ω_j` is the column's value `j`. -/
theorem novelK_eval {m : ℕ} (hm : m ≤ basisSize) (values : Array K) {j : ℕ} (hj : j < 2 ^ m) :
    (nov 0 m fun i ↦ (novelK m values).getD i 0).eval (point j) = values.getD j 0 := by
  have h := Membership.Completeness.Honest.nov_coefficients_K hm 0
    (Array.ofFn (n := 2 ^ m) fun i ↦ values.getD i.val 0) Array.size_ofFn hj
  rw [zero_add, getD_ofFn _ hj] at h
  exact h

/-- **`Q_W`'s public part on a placed trace with its facts** (`c2Of`'s arguments): exact, its check holds, it fits. -/
theorem publicQuotient_honest {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) (hlm30 : trace.shape.logMemory ≤ 30) (gs : List E) :
    let lm := trace.shape.logMemory
    let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
    let words := (List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)
    let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
      (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
    ∃ q : ℕ → E, (∀ a, 2 ^ lm - 2 ≤ a → q a = 0) ∧
      pubNum lm (memory.take 3) gs lines = nov 0 basisSize q * digitPoly 1 ∧
      (publicQuotient lm (memory.take 3) gs lines).novel =
        Array.ofFn (n := T (prefixSizes (2 ^ lm - 2) (lm - 2))) (fun a ↦ q a.val) ∧
      (publicQuotient lm (memory.take 3) gs lines).holds = true ∧
      (publicQuotient lm (memory.take 3) gs lines).fits = true := by
  intro lm memory words lines
  have hv := hF.valid
  unfold Spec.Pi1.Shape.validate at hv
  have hlm : 1 ≤ lm := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
  have hmem : ∀ k < 3, (memory.take 3).getD k #[] = novelK lm (trace.memory.getD k #[]) := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  have hlen : (memory.take 3).length = 3 := by simp [memory]
  refine publicQuotient_exact hlm hlm30 (fun k hk ↦ ?_) (fun k hk j hj ↦ ?_)
  · rw [hlen] at hk; rw [hmem k hk, novelK_size]
  · have hk3 : k < 3 := by
      have : (gs.zip lines).length ≤ 3 := by simp [lines, List.length_zip]
      omega
    have hjm : j < 2 ^ lm := by
      have : 2 ≤ 2 ^ lm := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
      omega
    rw [hmem k hk3, novelK_eval (by unfold basisSize; omega) _ hjm]
    have hpub := hF.publicLines
    have hpi := hF.publicInput_eq
    have hw : ∀ k < 4, words.getD k 0 = Spec.Pi1.beWord ((publicInput.drop (8 * k)).take 8) := by
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, hpi]
      rfl
    have hcell : ∀ i, (trace.memory.getD k #[]).getD i 0 = trace.memoryCell k i := fun i ↦ rfl
    rw [hcell]
    interval_cases k <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [lines, ↓reduceIte, one_ne_zero, List.getD_cons_zero, List.getD_cons_succ]
    · rw [(hpub 0 (by norm_num)).1, hw 0 (by norm_num)]
    · rw [(hpub 0 (by norm_num)).2, hw 2 (by norm_num)]
    · rw [(hpub 1 (by norm_num)).1, hw 1 (by norm_num)]
    · rw [(hpub 1 (by norm_num)).2, hw 3 (by norm_num)]
    · exact hF.publicLine2.1
    · exact hF.publicLine2.2

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.publicQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.publicQuotient_exact

/-- info: 'Pi1.Complete.Core.Quot.publicQuotient_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.publicQuotient_honest
