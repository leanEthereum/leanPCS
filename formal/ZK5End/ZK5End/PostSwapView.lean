-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3, `PostSwap`): `PostClasses` from a prover whose output law is
-- a function of the level-0 view at its coins, by WP-F's counting (`Layout.card_firstBlock`).
import ZK5End.PostSwap
import PlainZkTable.LeafErr
import PlainZkTable.RepresentRun
import PlainZkTable.Theorems

/-!
# `PostClasses` from view classes: `postClasses_of_view`

`PostClasses`' unpredictability asks, on each class of the prover's outputs (the masks of the fibre weighted by
`μm m · Pr[prover(m) = x]`), that each unopened leaf's first block take any value on at most `p` of the weight.
WP-F's counting gives it at `p = pBlock = 2^-1088` when that weight is a function of the **level-0 view**
(`V5zCore.view`) at some coins with (V5) at the unopened leaves (`BlockFree`):

* **`sum_start_le_of_view`**: for a function `h` of the masks constant on the view's classes at coins with
  `BlockFree` at leaf `i`, `∑_{start of leaf i = y} h ≤ pBlock · ∑ h` (each view class splits evenly over the
  `|K|^17` first blocks, `card_firstBlock`).
* **`ViewClasses L good rev δ`**: at every data, commitment rest with `Surj`, answer and good short claim, a set `B`
  of the prover's outputs of mass at most `δ`, off which the opened rows are constant on each class and the class's
  weight is a function of the view at coins with (V5) at the unopened leaves (the fibre too: the commitment's
  out-of-domain answer is one of the view's answers).
* **`postClasses_of_view`**: `ViewClasses L good rev δ → PostClasses L good rev pBlock δ` (`L.n ≤ 64`); with
  `postSwap_W`, `postSwap_T`: **`postSwap_W_view`**, **`postSwap_T_view`**.

`ViewClasses` is PlainZkTable's `ProverFacts` (`full`: tables with one view at the run's coins have the same run;
`reveal`: an output shows the opened rows) for the prover's run from a simulator state, with the bad coins
(`BadStar`) as `B`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

open MerkleHide MerkleHide.KeccakLeaf

variable (L : V5zCore.Layout)

/-! ### The counting -/

/-- **`|K^17| = 2^1088`**, as `Nat.card` (no instance to match). -/
theorem nat_card_block : ((Nat.card (Fin 17 → K) : ℕ) : ℝ≥0∞) = 2 ^ 1088 := by
  have hk := PlainZkTable.card_block
  rwa [Fintype.card_eq_nat_card] at hk

/-- **A sum over a set `S` (of `A`'s members) of a function constant on `T` (of `B`'s)** is `2^-1088` of the sum
over `T`, when `|A| · k = |B|` and `k = 2^1088`. -/
theorem count_aux {Ω : Type} (h : Ω → ℝ≥0∞) (S T A B : Finset Ω) (k : ℕ) (hk : (k : ℝ≥0∞) = 2 ^ 1088)
    (hAB : A.card * k = B.card) (h0 : ℝ≥0∞) (hSA : ∀ m, m ∈ S ↔ m ∈ A) (hTB : ∀ m, m ∈ T ↔ m ∈ B)
    (hT : ∀ m ∈ T, h m = h0) (hS : ∀ m ∈ S, m ∈ T) :
    ∑ m ∈ S, h m = PlainZkTable.pBlock * ∑ m ∈ T, h m := by
  have eS : S = A := Finset.ext hSA
  have eT : T = B := Finset.ext hTB
  rw [Finset.sum_congr rfl fun m hm ↦ hT m (hS m hm), Finset.sum_congr rfl hT, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, eS, eT, ← hAB, Nat.cast_mul, hk, PlainZkTable.pBlock]
  have h2 : (2 ^ 1088 : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 ^ 1088 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [show ∀ a b : ℝ≥0∞, (2 ^ 1088 : ℝ≥0∞)⁻¹ * (a * 2 ^ 1088 * b) = a * b * ((2 ^ 1088)⁻¹ * 2 ^ 1088) by
    intro a b; ring, ENNReal.inv_mul_cancel h2 h2', mul_one]

set_option exponentiation.threshold 2000 in
open Classical in
/-- **A view-class function's first block is unpredictable**: at coins with (V5) at leaf `i`, at most `pBlock` of
the total of a function constant on the view's classes starts leaf `i`'s chain at a given state. -/
theorem sum_start_le_of_view (hn : L.n ≤ 64) {mq nq : ℕ} (c : OpenCoins L.n mq nq) (pt : Fin L.dv → E)
    (i : Fin (PlainZkTable.nLeaves L)) (hB : L.BlockFree c pt i.val) (D' : Fin L.dataDim → K)
    (h : (Fin L.maskDim → K) → ℝ≥0∞)
    (hh : ∀ m m', view c (L.point pt) (L.table D' m) = view c (L.point pt) (L.table D' m') → h m = h m')
    (y : KeccakState) :
    ∑ m with keccakChain.start (rowW L (L.table D' m).toArray i) = y, h m ≤
      PlainZkTable.pBlock * ∑ m, h m := by
  set vw : (Fin L.maskDim → K) → View L.n mq nq := fun m ↦ view c (L.point pt) (L.table D' m)
  have hstart : ∀ m, keccakChain.start (rowW L (L.table D' m).toArray i) =
      firstState (firstBlock (L.table D' m) i.val) := fun m ↦ by
    rw [rowW, PlainZkTable.stackWordFast_rowOf L hn, PlainZkTable.start_rowOf]
  by_cases hy : ∃ β, firstState β = y
  · obtain ⟨β, rfl⟩ := hy
    have hfilt : (Finset.univ.filter fun m ↦ keccakChain.start (rowW L (L.table D' m).toArray i) = firstState β) =
        Finset.univ.filter fun m ↦ firstBlock (L.table D' m) i.val = β := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstart, firstState_injective.eq_iff]
    rw [hfilt]
    -- class by class
    have key : ∀ v ∈ Finset.univ.image vw,
        ∑ m ∈ (Finset.univ.filter fun m ↦ firstBlock (L.table D' m) i.val = β) with vw m = v, h m =
          PlainZkTable.pBlock * ∑ m ∈ Finset.univ with vw m = v, h m := by
      intro v hv
      obtain ⟨m₀, -, rfl⟩ := Finset.mem_image.1 hv
      have hc := L.card_firstBlock c pt i.val hB D' (vw m₀) β
      rw [Fintype.card_eq_nat_card] at hc
      refine count_aux h _ _ _ _ _ nat_card_block hc (h m₀) (fun m ↦ ?_) (fun m ↦ ?_)
        (fun m hm ↦ hh m m₀ (Finset.mem_filter.1 hm).2) (fun m hm ↦ ?_)
      · simp only [V5z.Coupling.fiber, Finset.mem_filter, Finset.mem_univ, true_and, vw]
        exact and_comm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, vw]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.2
    refine le_of_eq ?_
    calc ∑ m ∈ Finset.univ.filter (fun m ↦ firstBlock (L.table D' m) i.val = β), h m
        = ∑ v ∈ Finset.univ.image vw,
            ∑ m ∈ (Finset.univ.filter fun m ↦ firstBlock (L.table D' m) i.val = β) with vw m = v, h m :=
          (Finset.sum_fiberwise_of_maps_to (fun m _ ↦ Finset.mem_image_of_mem vw (Finset.mem_univ m)) _).symm
      _ = ∑ v ∈ Finset.univ.image vw, PlainZkTable.pBlock * ∑ m ∈ Finset.univ with vw m = v, h m :=
          Finset.sum_congr rfl key
      _ = PlainZkTable.pBlock * ∑ m, h m := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
            (fun m _ ↦ Finset.mem_image_of_mem vw (Finset.mem_univ m))]
  · have : (Finset.univ.filter fun m ↦ keccakChain.start (rowW L (L.table D' m).toArray i) = y) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hm
      rw [hstart] at hm
      exact hy ⟨_, hm⟩
    rw [this, Finset.sum_empty]
    exact zero_le

/-! ### The classes from the view -/

open Classical in
/-- **The prover's output classes are view classes**: at every data `D'`, commitment rest `q` with `Surj`, answer
`o`, good claim of at most `L.n` coordinates and state `s`, a set `B` of the prover's outputs of mass at most `δ`
over the fibre, off which the opened rows are constant on each class, and the output's probability and the fibre
are functions of the level-0 view at some coins with (V5) at every unopened leaf. -/
def ViewClasses (good : List E → Prop) (rev : RevF L) (δ : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (q : List (Array Digest) × Digest × List E) (o : E) (claim : Claim) (s : SimState),
    Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    ∃ B : Option Compile.Proof × SimState → Prop,
      (∑ m ∈ fib L D' q.2.2 o, μm L m * Pr{let x ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[B x] ≤
        δ * ∑ m ∈ fib L D' q.2.2 o, μm L m) ∧
      (∀ x, ¬ B x → ∀ i ∈ rev q.1.toArray (⟨q.2.1, o⟩, claim) x.1, ∀ m ∈ fib L D' q.2.2 o, ∀ m' ∈ fib L D' q.2.2 o,
        Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[y = x] ≠ 0 →
        Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m'}[y = x] ≠ 0 →
        rowW L (L.table D' m).toArray i = rowW L (L.table D' m').toArray i) ∧
      (∀ x, ¬ B x → ∃ (mq nq : ℕ) (c : OpenCoins L.n mq nq) (pt : Fin L.dv → E),
        (∀ i : Fin (PlainZkTable.nLeaves L), i ∉ rev q.1.toArray (⟨q.2.1, o⟩, claim) x.1 → L.BlockFree c pt i.val) ∧
        ∀ m m', view c (L.point pt) (L.table D' m) = view c (L.point pt) (L.table D' m') →
          (m ∈ fib L D' q.2.2 o ↔ m' ∈ fib L D' q.2.2 o) ∧
          Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[y = x] =
            Pr{let y ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m'}[y = x])

open Classical in
/-- **`PostClasses` at `pBlock` from view classes.** -/
theorem postClasses_of_view (hn : L.n ≤ 64) (good : List E → Prop) (rev : RevF L) (δ : ℝ≥0∞)
    (hv : ViewClasses L good rev δ) : PostClasses L good rev PlainZkTable.pBlock δ := by
  intro D' q o claim s hs hg hl
  obtain ⟨B, hB, hrows, hview⟩ := hv D' q o claim s hs hg hl
  refine ⟨B, hB, hrows, fun x hx i hi y ↦ ?_⟩
  obtain ⟨mq, nq, c, pt, hfree, hcl⟩ := hview x hx
  set F := fib L D' q.2.2 o
  set g : (Fin L.maskDim → K) → ℝ≥0∞ := fun m ↦ Pr{let z ← proverRun L D' q.1 ⟨q.2.1, o⟩ claim s m}[z = x]
  set H : (Fin L.maskDim → K) → ℝ≥0∞ := fun m ↦ if m ∈ F then μm L m * g m else 0
  have hH : ∀ m m', view c (L.point pt) (L.table D' m) = view c (L.point pt) (L.table D' m') → H m = H m' := by
    intro m m' he
    obtain ⟨hF, hgm⟩ := hcl m m' he
    simp only [H]
    by_cases hm : m ∈ F
    · rw [if_pos hm, if_pos (hF.1 hm), μm_const L m m']
      exact congrArg _ hgm
    · rw [if_neg hm, if_neg fun h ↦ hm (hF.2 h)]
  have e1 : ∑ m ∈ F with keccakChain.start (rowW L (L.table D' m).toArray i) = y, μm L m * g m =
      ∑ m with keccakChain.start (rowW L (L.table D' m).toArray i) = y, H m := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_subset (Finset.subset_univ F) (fun m _ hm ↦ by simp only [H, if_neg hm, ite_self])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [H, if_pos hm]
  have e2 : ∑ m ∈ F, μm L m * g m = ∑ m, H m := by
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun m _ hm ↦ by simp only [H, if_neg hm])]
    exact Finset.sum_congr rfl fun m hm ↦ by simp only [H, if_pos hm]
  rw [e1, e2]
  exact sum_start_le_of_view L hn c pt i (hfree i hi) D' H hH y

/-- **`PostSwap` at `W` from view classes**: `ε₂ = Q · εPostW + δ`. -/
theorem postSwap_W_view {σ : Type} (rev : RevF wLayout) (δ : ℝ≥0∞) (hv : ViewClasses wLayout goodW rev δ)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q : ℕ)
    (hQ : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Q) :
    PostSwap wLayout goodW rev post (Q * εPostW + δ) :=
  postSwap_W rev δ (postClasses_of_view wLayout (by rw [V5zCore.wLayout_n]; norm_num) goodW rev δ hv) post Q hQ

/-- **`PostSwap` at `T` from view classes**: `ε₂ = Q · εPostT + δ`. -/
theorem postSwap_T_view {σ : Type} (rev : RevF tLayout) (δ : ℝ≥0∞) (hv : ViewClasses tLayout goodT rev δ)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q : ℕ)
    (hQ : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Q) :
    PostSwap tLayout goodT rev post (Q * εPostT + δ) :=
  postSwap_T rev δ (postClasses_of_view tLayout (by rw [V5zCore.tLayout_n]; norm_num) goodT rev δ hv) post Q hQ

end

end V5z.StepWT

/-- info: 'V5z.StepWT.postClasses_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postClasses_of_view

/-- info: 'V5z.StepWT.postSwap_W_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postSwap_W_view

/-- info: 'V5z.StepWT.postSwap_T_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.postSwap_T_view
