-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the birthday bound on the simulated leaf digests, `badRev`'s
-- commitment part. The chain answers' law is `ProverSwap`'s (`ysDist_eq`, `prEvent_ysL`).
import ZK5End.AdaptCutRevOpen
import ZK5End.ProverSwap
import ZK5End.AdaptCutBadR

/-!
# The simulated leaf digests are distinct: `prNotDistinct0_simCommitPre`

`badRev`'s first part, `¬ Distinct0 (height μ) w.levels.toArray`, is a collision among the level-0 digests of the
simulated commitment `w`. Its level 0 is the chain answers' digests (`levelsM_cons`, `commitRest_cons`), each the
first four lanes of a uniform state (`ysDist`, `prEvent_ysL`), so two leaves' digests agree with probability
`2^1344 / 2^1600 = 2^-256` (`card_coll`: the state at one leaf split off, `splitEq`), and over the `N²` pairs
(`card_notInj_le`):

  **`prNotDistinct0_simCommitPre`**: `Pr[¬ Distinct0 (height μ) w.levels.toArray] ≤ (2^height μ)² · 2^-256`,

from every state; at `W` `2^-214`, at `T` `2^-210` (`prNotDistinct0_W`, `prNotDistinct0_T`). These discharge
`AdaptCutBadR`'s `εR`: **`cutSwapR_W_birthday`**, **`cutSwapR_T_birthday`**.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Counting collisions -/

section Count

variable {ι κ S Dg : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S]
  [Inhabited S] [DecidableEq Dg]

/-- The entry `(b, k)` set to `x`. -/
def upd (b : ι) (k : κ) (y : ι → κ → S) (x : S) : ι → κ → S :=
  Function.update y b (Function.update (y b) k x)

theorem upd_apply (b : ι) (k : κ) (y : ι → κ → S) (x : S) (i : ι) (j : κ) :
    upd b k y x i j = if i = b ∧ j = k then x else y i j := by
  unfold upd
  by_cases hi : i = b
  · subst hi
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  · simp [hi]

/-- **The entry `(b, k)` split off.** -/
def splitEq (b : ι) (k : κ) : (ι → κ → S) ≃ S × {z : ι → κ → S // z b k = default} where
  toFun y := (y b k, ⟨upd b k y default, by simp [upd_apply]⟩)
  invFun p := upd b k p.2.1 p.1
  left_inv y := by
    funext i j
    simp only [upd_apply]
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1; rfl
    · rfl
  right_inv p := by
    obtain ⟨x, z, hz⟩ := p
    refine Prod.ext (by simp [upd_apply]) (Subtype.ext ?_)
    funext i j
    simp only [upd_apply]
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1; exact hz.symm
    · rfl

/-- **Two entries' outputs collide on `m / |S|` of the functions**, every output's fibre of size `m`. -/
theorem card_coll (out : S → Dg) (m : ℕ) (hm : ∀ d, (Finset.univ.filter fun x ↦ out x = d).card = m) (a b : ι)
    (hab : a ≠ b) (k : κ) :
    (Finset.univ.filter fun y : ι → κ → S ↦ out (y a k) = out (y b k)).card * Fintype.card S =
      m * Fintype.card (ι → κ → S) := by
  have hY : Fintype.card (ι → κ → S) = Fintype.card S * Fintype.card {z : ι → κ → S // z b k = default} := by
    rw [Fintype.card_congr (splitEq b k), Fintype.card_prod]
  have hc : (Finset.univ.filter fun y : ι → κ → S ↦ out (y a k) = out (y b k)).card =
      (Finset.univ.filter fun p : S × {z : ι → κ → S // z b k = default} ↦ out p.1 = out (p.2.1 a k)).card := by
    refine Finset.card_equiv (splitEq b k) fun y ↦ ?_
    have e : upd b k y default a k = y a k := by simp [upd_apply, hab]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitEq, Equiv.coe_fn_mk, e]
    exact eq_comm
  have hs : (Finset.univ.filter fun p : S × {z : ι → κ → S // z b k = default} ↦ out p.1 = out (p.2.1 a k)).card =
      m * Fintype.card {z : ι → κ → S // z b k = default} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    have hin : ∀ z : {z : ι → κ → S // z b k = default},
        (∑ x : S, if out x = out (z.1 a k) then 1 else 0) = m := fun z ↦ by
      rw [← Finset.card_filter, hm]
    simp only [hin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hc, hs, hY]
  ring

/-- **Some two entries collide** on at most `|ι|² m / |S|` of the functions. -/
theorem card_notInj_le (out : S → Dg) (m : ℕ) (hm : ∀ d, (Finset.univ.filter fun x ↦ out x = d).card = m)
    (k : κ) :
    (Finset.univ.filter fun y : ι → κ → S ↦ ¬ Function.Injective fun i ↦ out (y i k)).card * Fintype.card S ≤
      Fintype.card ι ^ 2 * m * Fintype.card (ι → κ → S) := by
  classical
  set P : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hsub : (Finset.univ.filter fun y : ι → κ → S ↦ ¬ Function.Injective fun i ↦ out (y i k)) ⊆
      P.biUnion fun p ↦ Finset.univ.filter fun y : ι → κ → S ↦ out (y p.1 k) = out (y p.2 k) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hy
    obtain ⟨a, b, hab, hne⟩ := hy
    exact Finset.mem_biUnion.2 ⟨(a, b), by simp [P, hne], by simp [hab]⟩
  have hP : P.card ≤ Fintype.card ι ^ 2 := by
    calc P.card ≤ (Finset.univ : Finset (ι × ι)).card := Finset.card_filter_le _ _
      _ = Fintype.card ι ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  calc (Finset.univ.filter fun y : ι → κ → S ↦ ¬ Function.Injective fun i ↦ out (y i k)).card * Fintype.card S
      ≤ (∑ p ∈ P, (Finset.univ.filter fun y : ι → κ → S ↦ out (y p.1 k) = out (y p.2 k)).card) *
          Fintype.card S := by
        gcongr
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ p ∈ P, m * Fintype.card (ι → κ → S) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ card_coll out m hm p.1 p.2 ?_ k
        simpa [P] using hp
    _ = P.card * (m * Fintype.card (ι → κ → S)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card ι ^ 2 * (m * Fintype.card (ι → κ → S)) := by gcongr
    _ = _ := by ring

end Count

/-! ### The chain answers' digests -/

theorem distinct0_congr (H : ℕ) {lv lv' : Array (Array Digest)} (h : lv.getD 0 #[] = lv'.getD 0 #[]) :
    Distinct0 H lv ↔ Distinct0 H lv' := by
  unfold Distinct0
  rw [h]

open Classical in
/-- **The chain answers' law as a sum over `Ys`**, for events of the array. -/
theorem prEvent_ysDist (N : ℕ) (P : Array (Array KeccakState) → Prop) :
    Pr{let x ← ysDist N}[P x] =
      ∑ y : ProverSwap.Y4 N, ProverSwap.cY N * (if P (ProverSwap.toArr (ProverSwap.ofYsL y)) then 1 else 0) := by
  have e : Pr{let x ← ysDist N}[P x] =
      ∑' ys, Pr{let x ← ysDist N}[x = ys] * (if P ys then 1 else 0) := by
    have h := prEvent_bind_eq_tsum (ysDist N) pure P
    rw [bind_pure] at h
    rw [h]
    refine tsum_congr fun ys ↦ ?_
    rw [prEvent_pure]
  rw [e, ProverSwap.ysDist_eq, PcsQuotient.EndToEnd.tsum_map]
  simp_rw [ProverSwap.prEvent_ysL]
  have hsupp : Function.support (fun l : List (List KeccakState) ↦
      (if l.length = N ∧ ∀ r ∈ l, r.length = 4 then ProverSwap.cY N else 0) *
        (if P (ProverSwap.toArr l) then 1 else 0)) ⊆ Set.range (ProverSwap.ofYsL (N := N)) := by
    intro l hl
    by_cases h : l.length = N ∧ ∀ r ∈ l, r.length = 4
    · exact ⟨ProverSwap.yOfL N l, ProverSwap.ofYsL_yOfL N l h⟩
    · exact absurd (by simp [h]) hl
  rw [← (ProverSwap.ofYsL_injective N).tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ite_cond_eq_true _ _ (eq_true (ProverSwap.shaped_ofYsL y))]

/-- The digests of the chain answers of `y`. -/
theorem digestsOf_toArr {N : ℕ} (y : ProverSwap.Y4 N) :
    V5z.StepWT.digestsOf (ProverSwap.toArr (ProverSwap.ofYsL y)) =
      (List.ofFn fun i ↦ keccakChain.out (y i (Fin.last 3))).toArray := by
  simp only [V5z.StepWT.digestsOf, ProverSwap.toArr, ProverSwap.ofYsL, List.map_ofFn, List.map_toArray]
  congr 1

/-- **Distinct digests are an injective digest map.** -/
theorem distinct0_toArr (H : ℕ) (y : ProverSwap.Y4 (2 ^ H)) :
    Distinct0 H #[V5z.StepWT.digestsOf (ProverSwap.toArr (ProverSwap.ofYsL y))] ↔
      Function.Injective fun i ↦ keccakChain.out (y i (Fin.last 3)) := by
  have hg : ∀ a (ha : a < 2 ^ H), ((#[V5z.StepWT.digestsOf (ProverSwap.toArr (ProverSwap.ofYsL y))] : Array (Array Digest)).getD
      0 #[]).getD a default = keccakChain.out (y ⟨a, ha⟩ (Fin.last 3)) := fun a ha ↦ by
    rw [digestsOf_toArr]
    simp [Array.getD_eq_getD_getElem?, ha]
  constructor
  · intro hD i j hij
    exact Fin.ext (hD _ _ i.isLt j.isLt (by rw [hg _ i.isLt, hg _ j.isLt]; exact hij))
  · intro hI a b ha hb hab
    rw [hg _ ha, hg _ hb] at hab
    exact congrArg Fin.val (hI hab)

theorem cY_mul_card (N : ℕ) [Fintype KeccakState] :
    ProverSwap.cY N * (Fintype.card (Fin N → Fin 4 → KeccakState) : ℝ≥0∞) = 1 := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_keccakState, ProverSwap.cY,
    PcsQuotient.EndToEnd.c64_eq]
  push_cast
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
  have e : (((2 : ℝ≥0∞) ^ 64) ^ 25) ^ 4 = (2 ^ 1600) ^ 4 := by
    simp only [← pow_mul]
  rw [e]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- **A collision among `N = 2^H` uniform chain answers' digests**: at most `N² · 2^-256`. -/
theorem prNotDistinct0_ysDist (H : ℕ) :
    Pr{let x ← ysDist (2 ^ H)}[¬ Distinct0 H #[V5z.StepWT.digestsOf x]] ≤ ((2 ^ H : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 256)⁻¹ := by
  classical
  rw [prEvent_ysDist]
  simp_rw [distinct0_toArr]
  rw [← Finset.mul_sum, Finset.sum_boole]
  set N := 2 ^ H
  have hcount := card_notInj_le (ι := Fin N) (κ := Fin 4) (S := KeccakState) keccakChain.out (2 ^ 1344)
    card_out_fibre (Fin.last 3)
  rw [card_keccakState, Fintype.card_fin] at hcount
  set cnt := (Finset.univ.filter fun y : Fin N → Fin 4 → KeccakState ↦
      ¬ Function.Injective fun i ↦ keccakChain.out (y i (Fin.last 3))).card
  set cY4 := Fintype.card (Fin N → Fin 4 → KeccakState)
  have hnat : cnt * 2 ^ 256 ≤ N ^ 2 * cY4 := by
    have h3 : cnt * 2 ^ 256 * 2 ^ 1344 ≤ N ^ 2 * cY4 * 2 ^ 1344 := by
      calc cnt * 2 ^ 256 * 2 ^ 1344 = cnt * 2 ^ 1600 := by rw [mul_assoc, ← pow_add]
        _ ≤ N ^ 2 * 2 ^ 1344 * cY4 := hcount
        _ = N ^ 2 * cY4 * 2 ^ 1344 := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have hc : (cnt : ℝ≥0∞) * 2 ^ 256 ≤ (N : ℝ≥0∞) ^ 2 * cY4 := by exact_mod_cast hnat
  have hc'' : (cnt : ℝ≥0∞) ≤ (N : ℝ≥0∞) ^ 2 * cY4 * (2 ^ 256)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (by left; positivity) (by left; simp)).2 hc
  calc ProverSwap.cY N * ((Finset.univ.filter fun y : ProverSwap.Y4 N ↦
        ¬ Function.Injective fun i ↦ keccakChain.out (y i (Fin.last 3))).card : ℝ≥0∞)
      ≤ ProverSwap.cY N * ((N : ℝ≥0∞) ^ 2 * Fintype.card (Fin N → Fin 4 → KeccakState) * (2 ^ 256)⁻¹) := by
        gcongr
    _ = (N : ℝ≥0∞) ^ 2 * (2 ^ 256)⁻¹ * (ProverSwap.cY N * Fintype.card (Fin N → Fin 4 → KeccakState)) := by ring
    _ = _ := by rw [cY_mul_card, mul_one]

/-! ### The simulated commitment's level 0 -/

/-- **A tree's levels begin with its leaves.** -/
theorem levelsM_cons {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState) :
    ∀ (k : ℕ) (dg : Array Digest), ∃ T : m (List (Array Digest)), levelsM F k dg = (fun r ↦ dg :: r) <$> T
  | 0, dg => ⟨pure [], by simp [levelsM]⟩
  | k + 1, dg => ⟨parentsM F dg (2 ^ k) >>= levelsM F k, by
      simp [levelsM]⟩

/-- **The commitment's rest begins with its leaf digests.** -/
theorem commitRest_cons (μ : ℕ) (dg : Array Digest) :
    ∃ R : StateT SimState ProbComp (List (Array Digest) × Digest × List E),
      commitRest μ dg = (fun r ↦ (dg :: r.1, r.2)) <$> R := by
  obtain ⟨T, hT⟩ := levelsM_cons simPerm (height μ) dg
  refine ⟨T >>= fun rest ↦ do
    let root : Digest := ((dg :: rest).toArray.getD (height μ) #[]).getD 0 default
    let z ← oodPointWith simPerm μ root
    return (rest, root, z), ?_⟩
  simp only [commitRest, hT, bind_map_left, map_bind, map_pure]

/-- **A collision among the simulated leaf digests**, from every state: at most `(2^height μ)² · 2^-256`. -/
theorem prNotDistinct0_simCommitPre (μ : ℕ) (s : SimState) :
    Pr{let x ← (simCommitPre μ).run s}[¬ Distinct0 (height μ) x.1.levels.toArray] ≤
      ((2 ^ height μ : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 256)⁻¹ := by
  rw [simCommitPre_split, StateT.run_bind, indep_sampleYs _ s, bind_map_left]
  refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun ys ↦ ¬ Distinct0 (height μ) #[V5z.StepWT.digestsOf ys]) _
    (ε := 1) (fun _ _ ↦ prEvent_le_one _) ?_).trans ?_
  · intro ys hys
    obtain ⟨R, hR⟩ := commitRest_cons μ (V5z.StepWT.digestsOf ys)
    have e : (commitRest μ (V5z.StepWT.digestsOf ys) >>= fun q ↦ pure (mkPre ys q)) =
        (fun r ↦ mkPre ys (V5z.StepWT.digestsOf ys :: r.1, r.2)) <$> R := by
      rw [hR, bind_map_left, map_eq_bind_pure_comp]
      rfl
    rw [e, StateT.run_map, prEvent_map]
    refine (prEvent_eq_zero_iff _ _).2 fun x _ hx ↦ hx ?_
    exact (distinct0_congr (height μ) (by simp)).2 (not_not.1 hys)
  · rw [mul_one]
    exact prNotDistinct0_ysDist (height μ)

/-- **At `W`** (`2^21` leaves): `2^-214`. -/
theorem prNotDistinct0_W (s : SimState) :
    Pr{let x ← (simCommitPre wLayout.n).run s}[¬ Distinct0 (treeH wLayout) x.1.levels.toArray] ≤
      (2 ^ 214 : ℝ≥0∞)⁻¹ := by
  refine (prNotDistinct0_simCommitPre wLayout.n s).trans (le_of_eq ?_)
  rw [show height wLayout.n = 21 from rfl,
    show (((2 ^ 21 : ℕ) : ℝ≥0∞)) ^ 2 = 2 ^ 42 by norm_num, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 42 * 2 ^ 214 by rw [← pow_add],
    ENNReal.mul_inv (by left; positivity) (by left; simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- **At `T`** (`2^23` leaves): `2^-210`. -/
theorem prNotDistinct0_T (s : SimState) :
    Pr{let x ← (simCommitPre tLayout.n).run s}[¬ Distinct0 (treeH tLayout) x.1.levels.toArray] ≤
      (2 ^ 210 : ℝ≥0∞)⁻¹ := by
  refine (prNotDistinct0_simCommitPre tLayout.n s).trans (le_of_eq ?_)
  rw [show height tLayout.n = 23 from rfl,
    show (((2 ^ 23 : ℕ) : ℝ≥0∞)) ^ 2 = 2 ^ 46 by norm_num, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 46 * 2 ^ 210 by rw [← pow_add],
    ENNReal.mul_inv (by left; positivity) (by left; simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-! ### C1 ≈ C2 at `revOpen` with the birthday bound -/

/-- **C1 ≈ C2 at `W`, the leaves the proof shows**, the level-0 digests' collision bounded: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre`. -/
theorem cutSwapR_W_birthday
    (hS : ShiftBadStar wLayout PlainZkTable.N2W nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb wLayout false goodW (revOpen wLayout) D mid post E₀)
      (adaptHyb wLayout true goodW (revOpen wLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 214 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  cutSwapR_W_closed hS hC hP D mid post Q Qpre E₀ hE hQ (prNotDistinct0_W (E₀, []))

/-- **C1 ≈ C2 at `T`, the leaves the proof shows**, the level-0 digests' collision bounded: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-210) + 3 · 2^-128 + εzT Qpre`. -/
theorem cutSwapR_T_birthday
    (hS : ShiftBadStar tLayout PlainZkTable.N2T nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb tLayout false goodT (revOpen tLayout) D mid post E₀)
      (adaptHyb tLayout true goodT (revOpen tLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 210 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  cutSwapR_T_closed hS hC hP D mid post Q Qpre E₀ hE hQ (prNotDistinct0_T (E₀, []))

end

end V5z.StepWT

/-- info: 'V5z.StepWT.prNotDistinct0_simCommitPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prNotDistinct0_simCommitPre

/-- info: 'V5z.StepWT.prNotDistinct0_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prNotDistinct0_W

/-- info: 'V5z.StepWT.prNotDistinct0_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prNotDistinct0_T

/-- info: 'V5z.StepWT.cutSwapR_W_birthday' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_W_birthday

/-- info: 'V5z.StepWT.cutSwapR_T_birthday' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_T_birthday
