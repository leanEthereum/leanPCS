-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`): `MaskWUniform GW`, `MaskTUniform GT` and the
-- out-of-domain points' bad mass.
import ZK5End.MaskUniformAlg
import ZK5End.StepRevealMass
import ZK.PcsSpan
import ZK.PcsExtract
import Bridge.Ntt

/-!
# The masks' out-of-domain answers are uniform at good points

* **The coins** (`prEvent_wordsDist`): `wordsDist n` gives every `v : K^n` the mass `c64^n` (the words are uniform,
  `K.ofLane` a bijection); `prEvent_mapM_card` counts any event of `n` uniform draws.
* **A surjective affine map pushes the uniform measure to the uniform one** (`prEvent_affine`): at `c + L m`, `L`
  onto `E`, the fibres are translates of `ker L`, so every value has one mass, which is `eDist`'s.
* **The answers are affine in the masks** (`revG5_oodW_eq`, `revG5_oodT_eq`): the prover's `W` (`T`) answer is
  `c + ansLin wLayout z mW` (`ansLin tLayout z mT`), `c` read from the padding rows' words alone (`MaskHA.embed`,
  `MaskKer.embed` are `haLayout 26`'s, `kerLayout`'s tables, `Statement5`'s `embed_eq_table`).
* **`maskWUniform`**, **`maskTUniform`**: `MaskWUniform GW`, `MaskTUniform GT` (`StepRevealMass`), by
  `ansW_surjective`, `ansT_surjective`.
* **The bad mass** (`prEvent_not_GW`, `prEvent_not_GT`): `n` uniform elements miss `GW` (`GT`) with probability at
  most `3 · 2^-128` (`2^-192 + 2 · 2^64 · 2^-192`; `4 · 2^-192 + 2 · 2^64 · 2^-192`), by `prEvent_coord`.
* **`revealMass5_good`**: `RevealMass5 δ (Good5 GW GT)` from `ValuesClose δ` alone.
-/

namespace V5z.MaskUniform

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (coinsOf eDist cwDist c64 prEvent_cwDist prEvent_eDist evalDistEq_of_const
  prEvent_mapM_const iidE prEvent_coord prEvent_eDist_exists length_of_mem_iidE κE)
open scoped ENNReal

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

noncomputable section

/-! ## Uniform draws -/

theorem length_of_mem_support_mapM {δ α : Type} (X : ProbComp α) :
    ∀ (l : List δ) (rs : List α), rs ∈ support (l.mapM fun _ ↦ X) → rs.length = l.length
  | [], rs, h => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
    simp [h]
  | d :: l, rs, h => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨a, -, as, has, rfl⟩ := h
    simp [length_of_mem_support_mapM X l as has]

/-- **An event of `n` draws of constant mass `k`**: `k^n` times its count over `Fin n → α`. -/
theorem prEvent_mapM_card {α : Type} [Fintype α] (X : ProbComp α) (k : ℝ≥0∞)
    (hX : ∀ a, Pr{let y ← X}[y = a] = k) (n : ℕ) (Q : List α → Prop) [DecidablePred Q] :
    Pr{let z ← (List.range n).mapM fun _ ↦ X}[Q z] =
      k ^ n * ((Finset.univ.filter fun f : Fin n → α ↦ Q (List.ofFn f)).card : ℝ≥0∞) := by
  classical
  rw [prEvent_eq_tsum_ite]
  have hsupp : Function.support (fun z ↦ if Q z then Pr{let y ← (List.range n).mapM fun _ ↦ X}[y = z] else 0) ⊆
      Set.range (List.ofFn (n := n) (α := α)) := by
    intro z hz
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    obtain ⟨-, hz⟩ := hz
    have hs : z ∈ support ((List.range n).mapM fun _ ↦ X) := by
      by_contra hns
      exact hz ((prEvent_eq_zero_iff _ _).2 fun x hx h ↦ hns (h ▸ hx))
    have hl : z.length = n := by simpa using length_of_mem_support_mapM X _ z hs
    refine ⟨fun i ↦ z[i.val]'(by omega), ?_⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp
  rw [← (List.ofFn_injective (n := n) (α := α)).tsum_eq hsupp, tsum_fintype]
  have hm : ∀ f : Fin n → α, Pr{let y ← (List.range n).mapM fun _ ↦ X}[y = List.ofFn f] = k ^ n := by
    intro f
    rw [prEvent_mapM_const X _ _ (by simp)]
    simp [hX, List.prod_ofFn, Finset.prod_const]
  simp only [hm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem wordsDist_eq (n : ℕ) : wordsDist n =
    (fun w : List UInt64 ↦ fun j : Fin n ↦ K.ofLane (w.getD j.val 0)) <$> (List.range n).mapM fun _ ↦ cwDist := by
  simp only [wordsDist, sampleWords, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, map_eq_bind_pure_comp]
  rfl

/-- **The mask words are uniform**: every `v : K^n` has mass `c64^n`. -/
theorem prEvent_wordsDist (n : ℕ) (v : Fin n → K) : Pr{let x ← wordsDist n}[x = v] = c64 ^ n := by
  classical
  rw [wordsDist_eq, prEvent_map, prEvent_mapM_card _ c64 prEvent_cwDist]
  have h1 : (Finset.univ.filter fun f : Fin n → UInt64 ↦
      (fun j : Fin n ↦ K.ofLane ((List.ofFn f).getD j.val 0)) = v) = {fun j ↦ (v j).lane} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hg : ∀ j : Fin n, (List.ofFn f).getD j.val 0 = f j := fun j ↦ by
      simp [List.getD_eq_getElem?_getD]
    simp only [hg]
    constructor
    · intro h
      funext j
      have := congrFun h j
      rw [← this]
      rfl
    · intro h
      subst h
      rfl
  rw [h1, Finset.card_singleton, Nat.cast_one, mul_one]

/-- **A surjective affine map of the mask words is uniform on `E`.** -/
theorem prEvent_affine {N : ℕ} (L : (Fin N → K) →ₗ[K] E) (hL : Function.Surjective L) (c a : E) :
    Pr{let m ← wordsDist N}[c + L m = a] = Pr{let y ← eDist}[y = a] := by
  classical
  have hmass : ∀ b, Pr{let m ← wordsDist N}[c + L m = b] =
      c64 ^ N * ((Finset.univ.filter fun m ↦ c + L m = b).card : ℝ≥0∞) := by
    intro b
    rw [prEvent_eq_tsum_ite, tsum_fintype]
    simp only [prEvent_wordsDist]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ b, (Finset.univ.filter fun m ↦ c + L m = b).card =
      (Finset.univ.filter fun m ↦ c + L m = c).card := by
    intro b
    obtain ⟨s, hs⟩ := hL (b - c)
    refine Finset.card_equiv (Equiv.addRight (-s)) fun m ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, map_add, map_neg, hs]
    constructor <;> intro h <;> linear_combination h
  have h := evalDistEq_of_const ((fun m ↦ c + L m) <$> wordsDist N) eDist
    (c64 ^ N * ((Finset.univ.filter fun m ↦ c + L m = c).card : ℝ≥0∞)) (c64 * (c64 * c64))
    (fun y ↦ by rw [prEvent_map, hmass, hcard]) prEvent_eDist
  rw [← prEvent_map (wordsDist N) (fun m ↦ c + L m) (· = a)]
  exact (evalDistEq_iff_forall_prEvent_eq_output).1 h a

/-! ## The answers are affine in the masks -/

theorem padCells_congr (c : HalfCircuit) (cells : Array K) {r r' : RunCoins} (h : r.pad = r'.pad) :
    padCells c cells r = padCells c cells r' := by
  simp only [padCells, h]

theorem colsOf_congr (c : HalfCircuit) (cells : Array K) {r r' : RunCoins} (h : r.pad = r'.pad) :
    colsOf c cells r = colsOf c cells r' := by
  simp only [colsOf, padCells_congr c cells h]

theorem pad_ofCoins5 (p) (mW mW' : Fin wLayout.maskDim → K) (mT mT' : Fin tLayout.maskDim → K) :
    (RunCoins.ofCoins5 ⟨p, mW, mT⟩).pad = (RunCoins.ofCoins5 ⟨p, mW', mT'⟩).pad := rfl

theorem size_colsOf (cells : Array K) (r : RunCoins) :
    (colsOf circuit5 cells r).1.size = 2 ^ 23 ∧ (colsOf circuit5 cells r).2.size = 2 ^ 23 := by
  simp only [colsOf, columnCoeffs, Bridge.Ntt.coefficients_size, Array.size_ofFn, cellVars_circuit5]
  exact ⟨trivial, trivial⟩

theorem toArray_getD {n : ℕ} (t : Table n) (v : ℕ) (hv : v < 2 ^ n) : t.toArray.getD v 0 = t ⟨v, hv⟩ := by
  simp [Table.toArray, Array.getD_eq_getD_getElem?, hv]

/-- **`W`'s embedding is `haLayout 26`'s table.** -/
theorem embed_eq_toArray (data : Array K) (hsize : data.size = 2 ^ 24) (r : Fin wLayout.maskDim → K) :
    MaskHA.embed data (haMaskWord 26 r) = ((haLayout 26).table (fun j ↦ data.getD j.val 0) r).toArray := by
  refine Bridge.Ntt.array_ext_getD_K ?_ fun v hv ↦ ?_
  · simp [MaskHA.embed, Table.toArray, hsize]; rfl
  · have hv' : v < 2 ^ 26 := by simpa [MaskHA.embed, hsize] using hv
    rw [MaskHA.embed_eq_table 26 (by norm_num) data hsize r ⟨v, hv'⟩]
    exact (toArray_getD _ v hv').symm

/-- **`T`'s embedding is `kerLayout`'s table.** -/
theorem kerEmbed_eq_toArray (dt : MaskKer.TData) (r : Fin tLayout.maskDim → K) (p) (mW) :
    MaskKer.embed 24 dt (RunCoins.ofCoins5 ⟨p, mW, r⟩) = (kerLayout.table dt.vec r).toArray := by
  have e : MaskKer.embed 24 dt (RunCoins.ofCoins5 ⟨p, mW, r⟩) = MaskKer.embed 24 dt (RunCoins.ofMaskT r) := rfl
  rw [e]
  refine Bridge.Ntt.array_ext_getD_K ?_ fun v hv ↦ ?_
  · simp [MaskKer.embed, Table.toArray]; rfl
  · have hv' : v < 2 ^ 28 := by simpa [MaskKer.embed] using hv
    rw [MaskKer.embed_eq_table dt r ⟨v, hv'⟩]
    exact (toArray_getD _ v hv').symm

theorem tableEval_table (L : V5zCore.Layout) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) :
    tableEval (L.table D r).toArray z = tableEval (L.dataOf D).toArray z + ansLin L z r :=
  V5z.Solve.tableEval_add _ _ z

/-- `W`'s answer, at any circuit, through coins with the same padding words. -/
theorem revAns5_oodW_eq (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (r r0 : RunCoins)
    (hp : r.pad = r0.pad) (z : List E) :
    revAns5 c stmt cells₀ r (.oodW z) =
      tableEval (MaskHA.embed ((colsOf c cells₀ r0).1 ++ (colsOf c cells₀ r0).2) r.maskW) z := by
  simp only [revAns5, witnessTable5, colsOf_congr c cells₀ hp]

/-- `T`'s answer, at any circuit, through coins with the same padding words, where `tableData` goes on. -/
theorem revAns5_oodT_eq (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (r r0 : RunCoins)
    (hp : r.pad = r0.pad) (α : E) (z : List E) (dt : MaskKer.TData)
    (hdt : tableData (2 ^ (c.cellVars - 1))
      (quotientRaw c stmt (padCells c cells₀ r0) (colsOf c cells₀ r0).1 (colsOf c cells₀ r0).2
        (hCoeffs c (padCells c cells₀ r0) α) α).1
      (quotientRaw c stmt (padCells c cells₀ r0) (colsOf c cells₀ r0).1 (colsOf c cells₀ r0).2
        (hCoeffs c (padCells c cells₀ r0) α) α).2
      (hCoeffs c (padCells c cells₀ r0) α) (bTop c) = some dt) :
    revAns5 c stmt cells₀ r (.oodT α z) = tableEval (MaskKer.embed c.cellVars dt r) z := by
  simp only [revAns5, colsOf_congr c cells₀ hp, padCells_congr c cells₀ hp, hdt]

/-- Where `denom5 α ≠ 0`, `tableData` goes on, at any circuit. -/
theorem exists_tableData (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (r0 : RunCoins) (α : E)
    (hd : denom5 c stmt α ≠ 0) :
    ∃ dt, tableData (2 ^ (c.cellVars - 1))
      (quotientRaw c stmt (padCells c cells₀ r0) (colsOf c cells₀ r0).1 (colsOf c cells₀ r0).2
        (hCoeffs c (padCells c cells₀ r0) α) α).1
      (quotientRaw c stmt (padCells c cells₀ r0) (colsOf c cells₀ r0).1 (colsOf c cells₀ r0).2
        (hCoeffs c (padCells c cells₀ r0) α) α).2
      (hCoeffs c (padCells c cells₀ r0) α) (bTop c) = some dt :=
  Option.ne_none_iff_exists'.1 fun h ↦ hd ((tableData_none_iff_denom5 c stmt _ _ _ _ α).1 h)

theorem revG5_eq (stmt : Statement) (w : Secret) (coins : Coins5) (q : Rev5) :
    revG5 stmt w coins q = revAns5 circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins) q := rfl

theorem maskW_ofCoins5 (coins : Coins5) : (RunCoins.ofCoins5 coins).maskW = haMaskWord 26 coins.maskW := rfl

/-- **`W`'s answer is affine in `W`'s masks**, its constant read from the padding rows' words. -/
theorem revG5_oodW_eq (stmt : Statement) (w : Secret) (p) (mW) (mT) (z : List E) :
    revG5 stmt w ⟨p, mW, mT⟩ (.oodW z) =
      tableEval (wLayout.dataOf (fun j ↦ ((colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨p, 0, 0⟩)).1 ++
        (colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨p, 0, 0⟩)).2).getD j.val 0)).toArray z +
      ansLin wLayout z mW := by
  have hsz := size_colsOf (cells5 w) (RunCoins.ofCoins5 ⟨p, 0, 0⟩)
  rw [revG5_eq, revAns5_oodW_eq circuit5 stmt (cells5 w) _ _ (pad_ofCoins5 p mW 0 mT 0) z, maskW_ofCoins5,
    embed_eq_toArray _ (by rw [Array.size_append, hsz.1, hsz.2]; norm_num) mW]
  exact tableEval_table wLayout _ mW z

/-- **`T`'s answer is affine in `T`'s masks** where the prover goes on (`denom5 α ≠ 0`), its constant read from the
padding rows' words. -/
theorem revG5_oodT_eq (stmt : Statement) (w : Secret) (p) (α : E) (hd : denom5 circuit5 stmt α ≠ 0) :
    ∃ dt : MaskKer.TData, ∀ mW mT z, revG5 stmt w ⟨p, mW, mT⟩ (.oodT α z) =
      tableEval (tLayout.dataOf dt.vec).toArray z + ansLin tLayout z mT := by
  obtain ⟨dt, hdt⟩ := exists_tableData circuit5 stmt (cells5 w) (RunCoins.ofCoins5 ⟨p, 0, 0⟩) α hd
  refine ⟨dt, fun mW mT z ↦ ?_⟩
  rw [revG5_eq, revAns5_oodT_eq circuit5 stmt (cells5 w) _ _ (pad_ofCoins5 p mW 0 mT 0) α z dt hdt,
    cellVars_circuit5, kerEmbed_eq_toArray dt mT p mW]
  exact tableEval_table tLayout _ mT z

/-! ## `MaskWUniform GW`, `MaskTUniform GT` -/

/-- **`W`'s answer is uniform over `W`'s masks at the points of `GW`**, whatever the other coins. -/
theorem maskWUniform : MaskWUniform GW := by
  intro stmt w _ z hz p mT a
  simp only [revG5_oodW_eq]
  exact prEvent_affine _ (ansW_surjective hz) _ a

/-- **`T`'s answer is uniform over `T`'s masks at the points of `GT`** (where the prover goes on), whatever the other
coins. -/
theorem maskTUniform : MaskTUniform GT := by
  intro stmt w _ α z hd hz p mW a
  obtain ⟨dt, hdt⟩ := revG5_oodT_eq stmt w p α hd
  simp only [hdt mW _ z]
  exact prEvent_affine _ (ansT_surjective hz) _ a

/-- **`RevealMass5` at the good points from `ValuesClose` alone.** -/
theorem revealMass5_good {δ : ℝ≥0∞} (hV : ValuesClose δ) : RevealMass5 δ (Good5 GW GT) :=
  revealMass5_of maskWUniform maskTUniform hV

/-- **`StepReveal` with the masks' parts discharged**: from `ValuesClose δ` and `PhaseGood5 εph (Good5 GW GT)`. -/
theorem stepReveal_masks {δ εph : ℝ≥0∞} (hV : ValuesClose δ) (hp : PhaseGood5 εph (Good5 GW GT)) :
    StepReveal fun _ ↦ δ + εph :=
  stepReveal_parts maskWUniform maskTUniform hV hp

/-- **v5z is zero knowledge over plain WHIR, `MaskWUniform`, `MaskTUniform` discharged**: the hypotheses left are
`StepW`, `StepT`, `ValuesClose εRevealBad` and `PhaseGood5 εph (Good5 GW GT)`. -/
theorem zeroKnowledge_plain_masks {QpW QpT : ℕ} {εph : ℝ≥0∞}
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hV : ValuesClose εRevealBad) (hp : PhaseGood5 εph (Good5 GW GT)) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) + (εRevealBad + εph)) :=
  zeroKnowledge_plain_parts hWs hTs maskWUniform maskTUniform hV hp

/-! ## The bad mass of uniform out-of-domain points -/

theorem prEvent_inK (n i : ℕ) (hi : i < n) :
    Pr{let z ← iidE n}[z.getD i 0 ∈ Set.range (algebraMap K E)] ≤ 2 ^ 64 * κE := by
  rw [prEvent_coord n i hi (· ∈ Set.range (algebraMap K E))]
  refine (prEvent_mono _ _ (fun x ↦ ∃ a : K, x = algebraMap K E a) fun x ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩).trans ?_
  refine (prEvent_eDist_exists (fun a : K ↦ algebraMap K E a)).trans (le_of_eq ?_)
  rw [BF64.card_bf64]
  norm_num

theorem prEvent_coord_eq (n i : ℕ) (hi : i < n) (v : E) : Pr{let z ← iidE n}[z.getD i 0 = v] = κE := by
  rw [prEvent_coord n i hi (· = v), prEvent_eDist]

theorem prEvent_length_ne (n : ℕ) : Pr{let z ← iidE n}[z.length ≠ n] = 0 :=
  (prEvent_eq_zero_iff _ _).2 fun z hz h ↦ h (length_of_mem_iidE n z hz)

theorem c64_eq : c64 = ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  rw [c64]
  congr 1
  norm_num

theorem κE_le : κE ≤ c64 * c64 := by
  calc κE = c64 * (c64 * c64) := rfl
    _ ≤ 1 * (c64 * c64) := mul_le_mul' (by rw [c64_eq]; exact ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num)))
        le_rfl
    _ = c64 * c64 := one_mul _

theorem two64_κE : (2 : ℝ≥0∞) ^ 64 * κE = c64 * c64 := by
  rw [κE, ← mul_assoc, c64_eq, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem c64_sq : c64 * c64 = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [c64_eq, ← ENNReal.mul_inv (by simp) (by simp), ← pow_add]

/-- **`n = 26` uniform elements miss `GW`** with probability at most `3 · 2^-128`
(`2^-192 + 2 · 2^64 · 2^-192`). -/
theorem prEvent_not_GW : Pr{let z ← iidE 26}[¬ GW z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  have himp : ∀ z : List E, ¬ GW z → (z.length ≠ 26 ∨ z.getD 20 0 = 0) ∨
      (z.getD 0 0 ∈ Set.range (algebraMap K E) ∨ z.getD 1 0 ∈ Set.range (algebraMap K E)) := by
    intro z hz
    unfold GW at hz
    tauto
  calc Pr{let z ← iidE 26}[¬ GW z]
      ≤ Pr{let z ← iidE 26}[(z.length ≠ 26 ∨ z.getD 20 0 = 0) ∨
          (z.getD 0 0 ∈ Set.range (algebraMap K E) ∨ z.getD 1 0 ∈ Set.range (algebraMap K E))] :=
        prEvent_mono _ _ _ himp
    _ ≤ (0 + κE) + (2 ^ 64 * κE + 2 ^ 64 * κE) := by
        refine (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
          (le_of_eq (prEvent_length_ne 26)) (le_of_eq (prEvent_coord_eq 26 20 (by norm_num) 0))))
          ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_inK 26 0 (by norm_num))
          (prEvent_inK 26 1 (by norm_num)))))
    _ ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
        rw [zero_add, two64_κE, ← c64_sq]
        calc κE + (c64 * c64 + c64 * c64) ≤ c64 * c64 + (c64 * c64 + c64 * c64) := add_le_add κE_le le_rfl
          _ = 3 * (c64 * c64) := by ring

/-- **`n = 28` uniform elements miss `GT`** with probability at most `3 · 2^-128`
(`4 · 2^-192 + 2 · 2^64 · 2^-192`). -/
theorem prEvent_not_GT : Pr{let z ← iidE 28}[¬ GT z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  have himp : ∀ z : List E, ¬ GT z → ((z.length ≠ 28 ∨ z.getD 22 0 = 0) ∨
      (z.getD 25 0 = 1 ∨ (z.getD 26 0 = 1 ∨ z.getD 27 0 = 1))) ∨
      (z.getD 0 0 ∈ Set.range (algebraMap K E) ∨ z.getD 1 0 ∈ Set.range (algebraMap K E)) := by
    intro z hz
    unfold GT at hz
    tauto
  have hκ : ∀ i (hi : i < 28) (v : E), Pr{let z ← iidE 28}[z.getD i 0 = v] ≤ κE :=
    fun i hi v ↦ le_of_eq (prEvent_coord_eq 28 i hi v)
  calc Pr{let z ← iidE 28}[¬ GT z]
      ≤ Pr{let z ← iidE 28}[((z.length ≠ 28 ∨ z.getD 22 0 = 0) ∨
          (z.getD 25 0 = 1 ∨ (z.getD 26 0 = 1 ∨ z.getD 27 0 = 1))) ∨
          (z.getD 0 0 ∈ Set.range (algebraMap K E) ∨ z.getD 1 0 ∈ Set.range (algebraMap K E))] :=
        prEvent_mono _ _ _ himp
    _ ≤ ((0 + κE) + (κE + (κE + κE))) + (2 ^ 64 * κE + 2 ^ 64 * κE) := by
        refine (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
          ((prEvent_or_le _ _ _).trans (add_le_add (le_of_eq (prEvent_length_ne 28)) (hκ 22 (by norm_num) 0)))
          ((prEvent_or_le _ _ _).trans (add_le_add (hκ 25 (by norm_num) 1) ((prEvent_or_le _ _ _).trans
            (add_le_add (hκ 26 (by norm_num) 1) (hκ 27 (by norm_num) 1)))))))
          ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_inK 28 0 (by norm_num))
          (prEvent_inK 28 1 (by norm_num)))))
    _ ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
        rw [zero_add, two64_κE, ← c64_sq]
        have h4 : κE + (κE + (κE + κE)) ≤ c64 * c64 := by
          calc κE + (κE + (κE + κE)) = 4 * c64 * (c64 * c64) := by rw [κE]; ring
            _ ≤ 1 * (c64 * c64) := by
                refine mul_le_mul' ?_ le_rfl
                calc 4 * c64 ≤ 2 ^ 64 * c64 := mul_le_mul' (by norm_num) le_rfl
                  _ = 1 := by rw [c64_eq, ENNReal.mul_inv_cancel (by simp) (by simp)]
            _ = c64 * c64 := one_mul _
        calc κE + (κE + (κE + κE)) + (c64 * c64 + c64 * c64) ≤ c64 * c64 + (c64 * c64 + c64 * c64) :=
              add_le_add h4 le_rfl
          _ = 3 * (c64 * c64) := by ring

end

end V5z.MaskUniform
