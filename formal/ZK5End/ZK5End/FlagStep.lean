-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagStep`): the bad claim's probability in the simulated world, by WP-H's Merkle hybrid of the
-- commitment (`formal/MerkleHide`, `ZK5End.MerkleTagged`), with no hypothesis on the coins.
import ZK5End.FlagRun
import PlainZkTable.PrefixWhir

/-!
# `FlagStep`, proved

**`flagStep`**: for a layout of `6 ≤ n ≤ 64` variables whose masks move every leaf's first block freely
(`hsurj`, (V5) at some coins: `blockFreeW`, `blockFreeT`) and whose leaves' first blocks pairwise collide with
probability `2^-1088` (`hpair`: `pairShift_W`, `pairShift_T`), `FlagStep L good (εFlag L) Qpre` holds for every `good`
and `Qpre`:

  `Pr[flagAt true] ≤ Pr[flagAt false] + εFlag L (Q + Qpre)`,

`εFlag L Q = leafBound N + N Q 2^-1088 + 8 N Q / 2^1600 + (Q + qpc n) · hybBeta(N, 3, 2^-896, 2^1344)`, `N` the
leaves. The proof: both events are the bad claim read off WP-H's real and hybrid games of the commitment
(`FlagRun.lean`), which are close as distributions **with the mask** (`real_close_hybW`): the leaves' collisions
from `E₀` (`expect_leafErr_E₀`) plus `Q · β`, at unpredictability `|E| / |K|^17 = 2^-896`: the commitment reveals
one answer of the table, one element of `E`, and the masks move each first block freely (`sum_start_le`). No bad
coins, no freeze: the out-of-domain point may be anything.

**`flagStep_W`**, **`flagStep_T`**: at `wLayout` and `tLayout`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (as₀ qpc nLeaves rowOf sampP PairShift pBlock leafBound)
open MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.FlagStep

noncomputable section

variable (L : V5zCore.Layout)

/-! ## The first block on a fibre of an affine map -/

/-- The uniform mask's weights. -/
theorem prEvent_uniform_mask [SampleableType (Fin L.maskDim → K)] (ω : Fin L.maskDim → K) :
    Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] =
      (Fintype.card (Fin L.maskDim → K) : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have : (Finset.univ.filter fun w : Fin L.maskDim → K ↦ w = ω) = {ω} := by
    ext w; simp
  rw [this, Finset.card_singleton, Nat.cast_one, one_div]

/-- **The first block on a fibre of an affine map**: if translations keep `A`'s fibres, at most `|V| 2^-1088` of a
fibre's masks start leaf `i`'s chain at any state, the masks moving the block freely (`hsurj`). -/
theorem sum_start_le [SampleableType (Fin L.maskDim → K)] {V : Type} [Fintype V] [DecidableEq V]
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (D : Fin L.dataDim → K) (A : (Fin L.maskDim → K) → V)
    (hA : ∀ ω ω' δ, A ω = A ω' → A (ω + δ) = A (ω' + δ)) (i : Fin (nLeaves L)) (ω₀ : Fin L.maskDim → K)
    (x : KeccakState) :
    ∑ ω with A ω = A ω₀ ∧ keccakChain.start (rowOf L D ω i) = x,
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] ≤
      (Fintype.card V * pBlock) * ∑ ω with A ω = A ω₀, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] := by
  set u : ℝ≥0∞ := (Fintype.card (Fin L.maskDim → K) : ℝ≥0∞)⁻¹
  simp only [prEvent_uniform_mask L, Finset.sum_const, nsmul_eq_mul]
  by_cases hx : ∃ β, firstState β = x
  · obtain ⟨β, rfl⟩ := hx
    have hs : (Finset.univ.filter fun ω ↦ A ω = A ω₀ ∧ keccakChain.start (rowOf L D ω i) = firstState β) =
        Finset.univ.filter fun ω ↦ A ω = A ω₀ ∧ firstBlock (L.table D ω) i.val = β := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V5zCore.PlainZkTable.start_rowOf,
        firstState_injective.eq_iff]
    rw [hs]
    have key := card_fiber_block A hA (fun ω ↦ firstBlock (L.table D ω) i.val)
      (fun δ ↦ firstBlock (L.maskOf δ) i.val)
      (fun ω δ ↦ by rw [V5zCore.PlainZkTable.table_add_mask, V5zCore.Layout.firstBlock_add]) (hsurj i) (A ω₀) β
    set c₁ := (Finset.univ.filter fun ω ↦ A ω = A ω₀ ∧ firstBlock (L.table D ω) i.val = β).card
    set c₂ := (Finset.univ.filter fun ω ↦ A ω = A ω₀).card
    have k' : (c₁ : ℝ≥0∞) * 2 ^ 1088 ≤ c₂ * Fintype.card V := by
      have hb := V5zCore.PlainZkTable.card_block
      rw [Fintype.card_eq_nat_card] at hb
      have key' := (Nat.cast_le (α := ℝ≥0∞)).2 key
      rw [Nat.cast_mul, Nat.cast_mul, Fintype.card_eq_nat_card (α := Fin 17 → K), hb] at key'
      exact key'
    have h2 : (2 ^ 1088 : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 ^ 1088 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have k'' : (c₁ : ℝ≥0∞) ≤ c₂ * Fintype.card V * pBlock := by
      rw [pBlock, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2')).2 k'
    calc (c₁ : ℝ≥0∞) * u ≤ (c₂ * Fintype.card V * pBlock) * u := by gcongr
      _ = Fintype.card V * pBlock * (c₂ * u) := by ring
  · have : (Finset.univ.filter fun ω ↦ A ω = A ω₀ ∧ keccakChain.start (rowOf L D ω i) = x) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro _ hω
      rw [V5zCore.PlainZkTable.start_rowOf] at hω
      exact hx ⟨_, hω⟩
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

/-- The unpredictability of a first block given the commitment's answer: `|E| 2^-1088 = 2^-896`. -/
def pE : ℝ≥0∞ := Fintype.card E * pBlock

theorem pE_eq : pE = (2 ^ 896 : ℝ≥0∞)⁻¹ := by
  have hE : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
  rw [pE, hE, pBlock, Nat.cast_pow, Nat.cast_ofNat,
    show (2 ^ 1088 : ℝ≥0∞) = 2 ^ 192 * 2 ^ 896 by rw [← pow_add], ENNReal.mul_inv (Or.inl (by positivity))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc, ENNReal.mul_inv_cancel (by positivity)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- **The commitment's first blocks are `2^-896`-unpredictable on every class.** -/
theorem unpred_commit [SampleableType (Fin L.maskDim → K)]
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (D : Fin L.dataDim → K) (s : CS L) (i : Fin (nLeaves L)) (ω₀ : Fin L.maskDim → K) (x : KeccakState) :
    ∑ ω with κC L D s ω = κC L D s ω₀ ∧ keccakChain.start (rowOf L D ω i) = x,
        Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] ≤
      pE * ∑ ω with κC L D s ω = κC L D s ω₀, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] := by
  classical
  simp only [κC_eq_iff]
  exact sum_start_le L hsurj D (ansC L D s) (fun ω ω' δ h ↦ ansC_add L D s ω ω' δ h) i ω₀ x

/-! ## The leaves' collisions from `E₀` -/

/-- A leaf's first input is any given state with probability at most `2^-1088`. -/
theorem prEvent_start_le [SampleableType (Fin L.maskDim → K)]
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (D : Fin L.dataDim → K) (i : Fin (nLeaves L)) (x : KeccakState) :
    ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
      (if keccakChain.start (rowOf L D ω i) = x then 1 else 0) ≤ pBlock := by
  classical
  have h := sum_start_le L hsurj D (V := Unit) (fun _ ↦ ()) (fun _ _ _ _ ↦ rfl) i 0 x
  simp only [true_and, Fintype.card_unit, Nat.cast_one, one_mul, Finset.filter_true] at h
  have h1 : ∑ ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact tsum_prEvent_eq_one _
  rw [h1, mul_one] at h
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact h

theorem add_le_aux (a b c x y : ℝ≥0∞) (h : a ≤ b + c) : a + (x + y) ≤ b + x + c + y :=
  calc a + (x + y) ≤ (b + c) + (x + y) := add_le_add h le_rfl
    _ = b + x + c + y := by ring

open Classical in
/-- **The leaves' collisions from `E₀`, averaged over the mask**: `leafBound N + N |E₀| 2^-1088 +
8 N |E₀| / 2^1600`. -/
theorem expect_leafErr_E₀ [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K)
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (E₀ : PermutationEdges KeccakState) :
    ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        leafErr keccakChain (rowOf L D ω) E₀ ≤
      leafBound (nLeaves L) + ((nLeaves L * E₀.length : ℕ) : ℝ≥0∞) * pBlock +
        2 * ((nLeaves L * 4 * E₀.length : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
  set X : ProbComp (Fin L.maskDim → K) := $ᵗ (Fin L.maskDim → K)
  let ind : Fin (nLeaves L) → Fin E₀.length → (Fin L.maskDim → K) → ℝ≥0∞ := fun i k ω ↦
    if keccakChain.start (rowOf L D ω i) = (E₀.get k).1 then 1 else 0
  have hpt : ∀ ω, leafErr keccakChain (rowOf L D ω) E₀ ≤ leafErr keccakChain (rowOf L D ω) [] +
      (∑ i, ∑ k, ind i k ω) + 2 * (((nLeaves L) * 4 * E₀.length : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
    intro ω
    unfold leafErr
    rw [card_keccakState]
    have hc : ((Finset.univ.filter fun i : Fin (nLeaves L) ↦ keccakChain.start (rowOf L D ω i) ∈ E₀.map Prod.fst ∨
        ∃ j < i, keccakChain.start (rowOf L D ω j) = keccakChain.start (rowOf L D ω i)).card : ℝ≥0∞) ≤
        ((Finset.univ.filter fun i : Fin (nLeaves L) ↦
          keccakChain.start (rowOf L D ω i) ∈ ([] : PermutationEdges KeccakState).map Prod.fst ∨
            ∃ j < i, keccakChain.start (rowOf L D ω j) = keccakChain.start (rowOf L D ω i)).card : ℝ≥0∞) +
          ∑ i, ∑ k, ind i k ω := by
      rw [Finset.filter_or]
      refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
      push_cast
      rw [add_comm]
      gcongr
      · simp
      · rw [Finset.card_filter]
        push_cast
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · obtain ⟨e, he, he'⟩ := List.mem_map.1 hi
          obtain ⟨k, rfl⟩ := List.get_of_mem he
          refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ind i k ω) (fun _ _ ↦ zero_le)
            (Finset.mem_univ k))
          show (1 : ℝ≥0∞) ≤ if keccakChain.start (rowOf L D ω i) = (E₀.get k).1 then 1 else 0
          rw [if_pos he'.symm]
        · exact zero_le
    have hB : 2 * (((nLeaves L) * (3 + 1) : ℕ) : ℝ≥0∞) * ((E₀.length + (nLeaves L) * (3 + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 1600 : ℕ) : ℝ≥0∞) =
        2 * (((nLeaves L) * (3 + 1) : ℕ) : ℝ≥0∞) * ((([] : PermutationEdges KeccakState).length + (nLeaves L) * (3 + 1) : ℕ) : ℝ≥0∞) /
          ((2 ^ 1600 : ℕ) : ℝ≥0∞) + 2 * (((nLeaves L) * 4 * E₀.length : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
      push_cast
      rw [← ENNReal.add_div]
      congr 1
      simp only [List.length_nil, Nat.cast_zero, zero_add]
      ring
    rw [hB]
    refine add_le_aux _ _ _ _ _ ?_
    convert hc using 3
    all_goals (try congr 1)
  have hind : ∀ i k, ∑' ω, Pr{let w ← X}[w = ω] * ind i k ω ≤ pBlock := fun i k ↦
    prEvent_start_le L hsurj D i _
  have hsum : ∑' ω, Pr{let w ← X}[w = ω] * (∑ i, ∑ k, ind i k ω) ≤ (((nLeaves L) * E₀.length : ℕ) : ℝ≥0∞) * pBlock := by
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun i _ ↦ ENNReal.summable]
    calc ∑ i, ∑' ω, ∑ k, Pr{let w ← X}[w = ω] * ind i k ω
        = ∑ i, ∑ k, ∑' ω, Pr{let w ← X}[w = ω] * ind i k ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Summable.tsum_finsetSum fun k _ ↦ ENNReal.summable]
      _ ≤ ∑ _i : Fin (nLeaves L), ∑ _k : Fin E₀.length, pBlock := by
          gcongr with i _ k _
          exact hind i k
      _ = (((nLeaves L) * E₀.length : ℕ) : ℝ≥0∞) * pBlock := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hbase := V5zCore.PlainZkTable.expect_leafErr_le_bound L D hpair
  calc ∑' ω, Pr{let w ← X}[w = ω] * leafErr keccakChain (rowOf L D ω) E₀
      ≤ ∑' ω, Pr{let w ← X}[w = ω] * (leafErr keccakChain (rowOf L D ω) [] + (∑ i, ∑ k, ind i k ω) +
          2 * (((nLeaves L) * 4 * E₀.length : ℕ) : ℝ≥0∞) / 2 ^ 1600) :=
        ENNReal.tsum_le_tsum fun ω ↦ by gcongr; exact hpt ω
    _ = ∑' ω, Pr{let w ← X}[w = ω] * leafErr keccakChain (rowOf L D ω) [] +
          ∑' ω, Pr{let w ← X}[w = ω] * (∑ i, ∑ k, ind i k ω) + 2 * (((nLeaves L) * 4 * E₀.length : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
        rw [expect_add, expect_add, expect_const]
    _ ≤ _ := by gcongr

/-! ## `FlagStep` -/

/-- **`FlagStep`'s error** at `Q` calls (the environment's and the edges before the commitment): the leaves'
collisions from `Q` edges and `Q + qpc n` calls of WP-H's hybrid at unpredictability `2^-896`. -/
def εFlag (Q : ℕ) : ℝ≥0∞ :=
  leafBound (nLeaves L) + ((nLeaves L * Q : ℕ) : ℝ≥0∞) * pBlock + 2 * ((nLeaves L * 4 * Q : ℕ) : ℝ≥0∞) / 2 ^ 1600 +
    ((Q + qpc L.n : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)

/-- A test of the pair (mask, game output): the bad claim. -/
def testF (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (x : (Fin L.maskDim → K) × Out σ) : ℝ≥0∞ :=
  if flagOut L good D x.1 x.2 = true then 1 else 0

theorem expect_testF {σ : Type} (good : List E → Prop) (D : Fin L.dataDim → K)
    (Y : ProbComp ((Fin L.maskDim → K) × Out σ)) :
    ∑' x, Pr{let y ← Y}[y = x] * testF L good D x =
      Pr{let b ← (fun x ↦ flagOut L good D x.1 x.2) <$> Y}[b = true] := by
  rw [prEvent_map]
  exact expect_ind Y _

/-- **`FlagStep`** for a layout whose masks move every first block freely and whose first blocks collide pairwise
with probability `2^-1088`: within `εFlag L (Q + Qpre)`, for every `good` and `Qpre`. -/
theorem flagStep (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) [SampleableType (Fin L.maskDim → K)] [Fintype Digest]
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (good : List E → Prop) (Qpre : ℕ) : V5z.StepWT.FlagStep L good (εFlag L) Qpre := by
  intro σ E₀ D mid Q₁ Q hE hQ hmid
  letI : DecidableEq (CS L) := Classical.decEq _
  letI : DecidableEq CA := Classical.decEq _
  set samp : ProbComp (Fin L.maskDim → K) := $ᵗ (Fin L.maskDim → K)
  have HF := commitHist L D pE fun s i ω₀ x ↦ unpred_commit L hsurj D s i ω₀ x
  have hc := V5z.MerkleTagged.real_close_hybW (setupC L D) E₀ as₀ samp
    (commitHist L D pE fun s i ω₀ x ↦ unpred_commit L hsurj D s i ω₀ x)
    (commitHist_univ L D pE fun s i ω₀ x ↦ unpred_commit L hsurj D s i ω₀ x) rfl next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (commitG L mid) (Q₁ + qpc L.n) (fun dg ↦ queryCost_commitG L mid hmid dg)
  have h := (CloseF.symm hc) (testF L good D) fun x ↦ by unfold testF; split_ifs <;> simp
  rw [expect_testF, expect_testF] at h
  -- the hybrid's event is the simulated world's bad claim
  have hhyb : Pr{let b ← V5z.StepWT.flagAt L true good D mid E₀}[b = true] =
      Pr{let b ← (fun x ↦ flagOut L good D x.1 x.2) <$>
        V5z.MerkleTagged.hybExpW (setupC L D) (commitG L mid) E₀ as₀ samp}[b = true] := by
    refine EvalDistEq.prEvent_eq ?_ _
    rw [flagAt_true_eq L hn6]
    unfold V5z.MerkleTagged.hybExpW
    simp only [map_bind, Functor.map_map]
    refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
    refine (EvalDistEq.bind_left (ysP_uniform (nLeaves L)) _).trans ?_
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun ys ↦ ?_
    rw [digestsOf_encYs, ← hybFlag_eq L good D mid E₀ ω ys]
  -- the real game's event is the real world's bad claim
  have hreal : Pr{let b ← V5z.StepWT.flagAt L false good D mid E₀}[b = true] =
      Pr{let b ← (fun x ↦ flagOut L good D x.1 x.2) <$>
        V5z.MerkleTagged.realExpW (setupC L D) (commitG L mid) E₀ as₀ samp}[b = true] := by
    refine EvalDistEq.prEvent_eq ?_ _
    rw [flagAt_false_eq L]
    unfold V5z.MerkleTagged.realExpW
    simp only [map_bind, Functor.map_map]
    refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
    rw [← realFlag_eq L hn6 hn good D mid E₀ ω]
  rw [hhyb, hreal]
  refine h.trans ?_
  gcongr
  -- the error
  have hleaf := expect_leafErr_E₀ L D hpair hsurj E₀
  unfold εFlag
  refine add_le_add ?_ ?_
  · refine hleaf.trans ?_
    gcongr <;> omega
  · gcongr
    omega

/-! ## At `W` and `T` -/

/-- The masks move every first block freely, from (V5) at some coins. -/
theorem surj_of_blockFree
    (h : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i.val) :
    ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ := by
  intro i τ
  obtain ⟨q, m, nq, c, hc⟩ := h i
  obtain ⟨r, -, hr⟩ := hc τ
  exact ⟨r, hr⟩

/-- **`FlagStep` at `W`** (`2^26` words). -/
theorem flagStep_W [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop) (Qpre : ℕ) :
    V5z.StepWT.FlagStep wLayout good (εFlag wLayout) Qpre :=
  flagStep wLayout (by decide) (by decide) (V5zCore.PlainZkTable.pairShift_W V5zCore.PlainZkTable.pairCoinsW)
    (surj_of_blockFree wLayout V5zCore.PlainZkTable.blockFreeW) good Qpre

/-- **`FlagStep` at `T`** (`2^28` words). -/
theorem flagStep_T [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop) (Qpre : ℕ) :
    V5z.StepWT.FlagStep tLayout good (εFlag tLayout) Qpre :=
  flagStep tLayout (by decide) (by decide) (V5zCore.PlainZkTable.pairShift_T V5zCore.PlainZkTable.pairCoinsT)
    (surj_of_blockFree tLayout V5zCore.PlainZkTable.blockFreeT) good Qpre

end

end V5z.FlagStep

/-- info: 'V5z.FlagStep.flagStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.FlagStep.flagStep

/-- info: 'V5z.FlagStep.flagStep_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.FlagStep.flagStep_W

/-- info: 'V5z.FlagStep.flagStep_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.FlagStep.flagStep_T
