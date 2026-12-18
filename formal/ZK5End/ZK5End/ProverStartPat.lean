-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`, part B1): the table events behind `T`'s prover's calls of fixed shape. The sponge is
-- leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`'s `duplexInput`,
-- `pendingLanes`; `Statement/Keccak.lean`'s `padBlock`).
import ZK5End.ProverStart

/-!
# `ProverStartT`, B1: the calls of fixed shape against the leaves' first inputs

A leaf's first input `start (row i)` is its first `17` words in lanes `0 … 16`, zeros after. Many of `T`'s prover's
calls fix some of those lanes whatever the run: a **duplexing with `k ≤ 3` scalars pending** fixes their tags (lane
`4j + 3`) and zeros the rest of the rate (lanes `4k … 15`), at least `7` lanes (`duplexInput_matches`); a **Merkle
parent's** Keccak-256 (a `64`-byte single padded block) fixes lanes `8 … 16` (`nodeBlock_matches`). Such a call can be
a leaf's first input only if the leaf's first block takes those values: a table event, independent of the run.

* `Pat`: a partial assignment of the lanes `0 … 16`; `Matches x p`; `size p`, the lanes it fixes.
* **`prEvent_row_pat`**: over the fake table's mask, a leaf's first input matches `p` with mass at most
  `|E| · c64^(size p)` (`prEvent_start_lanes_le`); **`prEvent_rows_pats`**: some leaf matches some pattern of a list,
  each fixing at least `m` lanes, at most `N · |pats| · |E| · c64^m`.
* **`TableBadPat t`**: some leaf of `T` matches a duplexing's pattern (`duplexPats`, the `15` tag lists of length
  `≤ 3` over `{1, 4}` = `{dsObserve, dsPowNonce}`), the parents' (`nodePat`) or the degenerate one (`degPat`, zeros
  at lanes `1, 2, 4, 5, 7, 8, 10, 11, 13, 14`); **`prEvent_tableBadPat`**: at most
  `εPat = 2^23 · 17 · |E| · c64^7 ≤ 2^-228` (`εPat_le`), from any state, at any claim, point and answer.
* **`prEvent_fakeTable_fixed`**: a leaf's first input in a list `l` fixed before the table (the table-free prefix's
  calls, the state's edges): at most `|l| · 2^23 · |E| · c64^17`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64 blockIn)
open MerkleHide.KeccakLeaf (keccakChain firstState firstState_injective)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### Patterns -/

/-- **A pattern**: values for some of the lanes `0 … 16`. -/
abbrev Pat : Type := Fin 17 → Option UInt64

/-- **`x` matches `p`**: every lane `p` fixes has its value. -/
def Matches (x : KeccakState) (p : Pat) : Prop :=
  ∀ (l : Fin 17) (v : UInt64), p l = some v → x[l.val]'(by have := l.isLt; omega) = v

/-- The lanes a pattern fixes. -/
def lanesOf (p : Pat) : Finset (Fin 17) := Finset.univ.filter fun l ↦ (p l).isSome

/-- **The number of lanes a pattern fixes.** -/
def size (p : Pat) : ℕ := (lanesOf p).card

theorem c64_eq_inv : c64 = (2 : ℝ≥0∞)⁻¹ ^ 64 := by rw [PcsQuotient.EndToEnd.c64_eq, ENNReal.inv_pow]

theorem c64_le_one : c64 ≤ 1 := by
  rw [c64_eq_inv]
  exact pow_le_one₀ zero_le (ENNReal.inv_le_one.2 (by norm_num))

/-- **A leaf's first input matches a pattern** with mass at most `|E| · c64^(size p)` over the fake table's mask. -/
theorem prEvent_row_pat (L : V5zCore.Layout) (hL : L.n ≤ 64) (D : Fin L.dataDim → K) (z : List E) (o : E) {i : ℕ}
    (hi : i < V5zCore.PlainZkTable.nLeaves L)
    (hfree : ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i) (p : Pat) :
    Pr{let r ← wordsDist L.maskDim}[Matches (keccakChain.start
      (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i)) p] ≤
      Fintype.card E * c64 ^ size p := by
  set S := lanesOf p
  set ι : Fin S.card → Fin 17 := fun j ↦ S.orderEmbOfFin rfl j
  have hι : Function.Injective ι := (S.orderEmbOfFin rfl).injective
  set v : Fin S.card → UInt64 := fun j ↦ (p (ι j)).getD 0
  refine le_trans (prEvent_mono _ _ (fun r ↦ ∀ j, (keccakChain.start
      (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i))[(ι j).val]'(by
        have := (ι j).isLt; omega) = v j) fun r h j ↦ ?_) ?_
  · have hmem : ι j ∈ S := S.orderEmbOfFin_mem rfl j
    simp only [S, lanesOf, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hmem
    obtain ⟨w, hw⟩ := hmem
    rw [h _ w hw]
    simp only [v, hw, Option.getD_some]
  · exact prEvent_start_lanes_le L hL D z o hi hfree ι hι v

/-- **Some leaf matches some pattern of a list**, each fixing at least `m` lanes. -/
theorem prEvent_rows_pats (L : V5zCore.Layout) (hL : L.n ≤ 64) (D : Fin L.dataDim → K) (z : List E) (o : E)
    (hfree : ∀ i < V5zCore.PlainZkTable.nLeaves L,
      ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i)
    (pats : List Pat) (m : ℕ) (hm : ∀ p ∈ pats, m ≤ size p) :
    Pr{let r ← wordsDist L.maskDim}[∃ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), ∃ p ∈ pats,
      Matches (keccakChain.start (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i)) p] ≤
      V5zCore.PlainZkTable.nLeaves L * (pats.length * (Fintype.card E * c64 ^ m)) := by
  calc _ ≤ ∑ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), Pr{let r ← wordsDist L.maskDim}[∃ p ∈ pats,
          Matches (keccakChain.start (stackWordFast L.n logInvRate (L.table D (fixMask L D z o r)).toArray i)) p] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves L), (pats.length : ℝ≥0∞) * (Fintype.card E * c64 ^ m) := by
        refine Finset.sum_le_sum fun i hi ↦ prEvent_exists_mem_list_le _ _ _ fun p hp ↦ ?_
        refine (prEvent_row_pat L hL D z o (Finset.mem_range.1 hi) (hfree i (Finset.mem_range.1 hi)) p).trans ?_
        exact mul_le_mul_right (pow_le_pow_of_le_one zero_le c64_le_one (hm p hp)) _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The shapes -/

/-- **A duplexing's pattern** with the tags `tags` pending: tag `j` in lane `4j + 3`, zeros in lanes
`4 · |tags| … 15`; lane `16` (the capacity's first) free. -/
def duplexPat (tags : List ℕ) : Pat := fun l ↦
  if l.val < 16 then
    if l.val < 4 * tags.length then
      (if l.val % 4 = 3 then some (tags.getD (l.val / 4) 0).toUInt64 else none)
    else some 0
  else none

/-- The pending lanes' length. -/
theorem length_pendingLanes (P : List (E × ℕ)) : (pendingLanes P).length = 4 * P.length := by
  induction P with
  | nil => simp [pendingLanes]
  | cons a P ih =>
    simp only [pendingLanes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]
    ring

/-- A pending scalar's tag is in lane `4j + 3`. -/
theorem pendingLanes_tag : ∀ (P : List (E × ℕ)) (j : ℕ), j < P.length →
    (pendingLanes P).getD (4 * j + 3) 0 = ((P.map Prod.snd).getD j 0).toUInt64
  | [], j, h => absurd h (by simp)
  | a :: P, 0, _ => by simp [pendingLanes]
  | a :: P, j + 1, h => by
    have ih := pendingLanes_tag P j (by simpa using h)
    have e : pendingLanes (a :: P) =
        [(a.1.limb 0).lane, (a.1.limb 1).lane, (a.1.limb 2).lane, a.2.toUInt64] ++ pendingLanes P := by
      simp [pendingLanes]
    rw [e, show 4 * (j + 1) + 3 = 4 + (4 * j + 3) by ring, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.getD_eq_getElem?_getD] at *
    simpa using ih

/-- **A duplexing with at most three scalars pending matches their tags' pattern.** -/
theorem duplexInput_matches (sp : Sponge) (h : sp.pending.length ≤ 3) :
    Matches (duplexInput sp) (duplexPat (sp.pending.map Prod.snd)) := by
  intro l v hp
  have hlane : (duplexInput sp)[l.val]'(by have := l.isLt; omega) =
      if l.val < 16 then (pendingLanes sp.pending).getD l.val 0 else Keccak.lane sp.state l.val := by
    simp [duplexInput]
  rw [hlane]
  unfold duplexPat at hp
  rw [List.length_map] at hp
  split_ifs at hp with h16 hk h3
  · rw [if_pos h16]
    have hl : l.val = 4 * (l.val / 4) + 3 := by omega
    rw [hl, pendingLanes_tag sp.pending (l.val / 4) (by omega)]
    simpa using hp
  · rw [if_pos h16]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_pendingLanes]; omega)]
    simpa using hp

/-- The tag lists of at most three scalars over `{1, 4}` (`dsObserve`, `dsPowNonce`). -/
def tagLists : List (List ℕ) :=
  [[], [1], [4], [1, 1], [1, 4], [4, 1], [4, 4], [1, 1, 1], [1, 1, 4], [1, 4, 1], [1, 4, 4], [4, 1, 1], [4, 1, 4],
    [4, 4, 1], [4, 4, 4]]

theorem mem_tagLists (l : List ℕ) (hl : l.length ≤ 3) (ht : ∀ t ∈ l, t = 1 ∨ t = 4) : l ∈ tagLists := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · decide
  · rcases ht a (by simp) with rfl | rfl <;> decide
  · rcases ht a (by simp) with rfl | rfl <;> rcases ht b (by simp) with rfl | rfl <;> decide
  · rcases ht a (by simp) with rfl | rfl <;> rcases ht b (by simp) with rfl | rfl <;>
      rcases ht c (by simp) with rfl | rfl <;> decide
  · simp only [List.length_cons] at hl
    omega

/-- **The duplexings' patterns.** -/
def duplexPats : List Pat := tagLists.map duplexPat

theorem duplexPat_mem (sp : Sponge) (h : sp.pending.length ≤ 3)
    (ht : ∀ a ∈ sp.pending, a.2 = dsObserve ∨ a.2 = dsPowNonce) :
    duplexPat (sp.pending.map Prod.snd) ∈ duplexPats :=
  List.mem_map_of_mem (mem_tagLists _ (by simpa using h) fun t ht' ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht'
    exact ht a ha)

/-- **A Merkle parent's pattern**: a `64`-byte message's padded block, lanes `8 … 16`. -/
def nodePat : Pat := fun l ↦
  if l.val = 8 then some 1 else if 8 < l.val ∧ l.val < 16 then some 0
  else if l.val = 16 then some 0x8000000000000000 else none

/-- **The degenerate pattern**: zeros at lanes `1, 2, 4, 5, 7, 8, 10, 11, 13, 14` (limbs `1, 2` of the first five
elements of `E`, three words each). -/
def degPat : Pat := fun l ↦
  if l.val < 15 ∧ l.val % 3 ≠ 0 then some 0 else none

/-- The padded block's bytes past a `64`-byte message do not depend on it. -/
theorem padBlock_getD_ge (d : List UInt8) (hd : d.length = 64) (n : ℕ) (hn : 64 ≤ n) :
    (padBlock d).getD n 0 = (padBlock (List.replicate 64 0)).getD n 0 := by
  simp only [padBlock, List.getD_eq_getElem?_getD, List.getElem?_modify, hd, List.length_replicate]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
  simp [hd]

theorem leLane_padBlock (d : List UInt8) (hd : d.length = 64) (i : ℕ) (hi : 8 ≤ i) :
    leLane (padBlock d) i = leLane (padBlock (List.replicate 64 0)) i := by
  unfold leLane
  congr 1
  funext acc k
  rw [padBlock_getD_ge d hd _ (by omega)]

/-- **A `64`-byte message's single block matches the parents' pattern** (the only call of Keccak-256 on a parent's
`64` bytes, from the zero state). -/
theorem nodeBlock_matches (d : List UInt8) (hd : d.length = 64) :
    Matches (blockIn (Vector.replicate 25 0) (padBlock d)) nodePat := by
  intro l v hp
  have hl : (blockIn (Vector.replicate 25 0) (padBlock d))[l.val]'(by have := l.isLt; omega) =
      leLane (padBlock d) l.val := by
    simp [blockIn, Keccak.lane, l.isLt]
  rw [hl]
  have h8 : 8 ≤ l.val := by
    unfold nodePat at hp
    split_ifs at hp <;> omega
  rw [leLane_padBlock d hd _ h8]
  fin_cases l <;> simp [nodePat] at hp h8 ⊢ <;> subst hp <;> decide

/-! ### The table event -/

/-- Every pattern of a fixed shape. -/
def allPats : List Pat := duplexPats ++ [nodePat, degPat]

theorem length_allPats : allPats.length = 17 := rfl

theorem card_le_size (p : Pat) (T : Finset (Fin 17)) (h : ∀ l ∈ T, (p l).isSome) : T.card ≤ size p :=
  Finset.card_le_card fun l hl ↦ by simp [lanesOf, h l hl]

theorem size_duplexPat (tags : List ℕ) (h : tags.length ≤ 3) : 7 ≤ size (duplexPat tags) := by
  have key : ∀ k : Fin 4,
      7 ≤ (Finset.univ.filter fun l : Fin 17 ↦ l.val < 16 ∧ (l.val < 4 * k.val → l.val % 4 = 3)).card := by
    decide
  refine (key ⟨tags.length, by omega⟩).trans (card_le_size _ _ fun l hl ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  unfold duplexPat
  split_ifs with h1 h2 h3 <;> simp_all

theorem size_nodePat : 9 ≤ size nodePat := by
  have key : 9 ≤ (Finset.univ.filter fun l : Fin 17 ↦ 8 ≤ l.val).card := by decide
  refine key.trans (card_le_size _ _ fun l hl ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have := l.isLt
  unfold nodePat
  split_ifs <;> simp_all <;> omega

theorem size_degPat : 10 ≤ size degPat := by
  have key : 10 ≤ (Finset.univ.filter fun l : Fin 17 ↦ l.val < 15 ∧ l.val % 3 ≠ 0).card := by decide
  refine key.trans (card_le_size _ _ fun l hl ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  unfold degPat
  simp [hl]

theorem length_tagLists : ∀ t ∈ tagLists, t.length ≤ 3 := by decide

theorem size_allPats : ∀ p ∈ allPats, 7 ≤ size p := by
  intro p hp
  simp only [allPats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact size_duplexPat t (length_tagLists t ht)
  · exact le_trans (by norm_num) size_nodePat
  · exact le_trans (by norm_num) size_degPat

/-- **The table event**: some leaf of `T` matches a pattern of a fixed shape. -/
def TableBadPat (t : Array K) : Prop :=
  ∃ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves tLayout), ∃ p ∈ allPats, Matches (keccakChain.start (stackWordFast tLayout.n logInvRate t i)) p

/-- **The fake table of `T` at a mask.** -/
def tbT (D : Fin tLayout.dataDim → K) (z : List E) (o : E) (r : Fin tLayout.maskDim → K) : Array K :=
  (tLayout.table D (fixMask tLayout D z o r)).toArray

theorem run_fakeTable_T (clT : Claim) (z : List E) (o : E) (s' : SimState) :
    (liftSim (fakeTable tLayout clT z o)).run s' = wordsDist tLayout.maskDim >>= fun r ↦
      (pure (tbT (fakeData tLayout clT.point clT.value) z o r, s') : ProbComp (Array K × SimState)) := by
  rw [run_fakeTable, map_eq_bind_pure_comp]
  rfl

/-- An event of the table alone, after the draw. -/
theorem prEvent_tb_le {m : ℕ} (tb : (Fin m → K) → Array K) (s' : SimState) (Q : Array K → Prop) :
    Pr{let t ← wordsDist m >>= fun r ↦ (pure (tb r, s') : ProbComp (Array K × SimState))}[Q t.1] ≤
      Pr{let r ← wordsDist m}[Q (tb r)] :=
  prEvent_bind_le_of_imp _ _ _ _ fun r b hb hP ↦ by
    simp only [support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact hP

/-- **`εPat = 2^23 · 17 · |E| · c64^7`.** -/
def εPat : ℝ≥0∞ := (V5zCore.PlainZkTable.nLeaves tLayout : ℕ) * (17 * (Fintype.card E * c64 ^ 7))

theorem nLeaves_T23 : V5zCore.PlainZkTable.nLeaves tLayout = 2 ^ 23 := by
  rw [nLeaves_T]
  simp only [height, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]

/-- **The table event's mass**, from any state, at any claim, out-of-domain point and answer. -/
theorem prEvent_tableBadPat (clT : Claim) (z : List E) (o : E) (s' : SimState) :
    Pr{let t ← (liftSim (fakeTable tLayout clT z o)).run s'}[TableBadPat t.1] ≤ εPat := by
  rw [run_fakeTable_T]
  refine (prEvent_tb_le _ s' TableBadPat).trans ?_
  have h := prEvent_rows_pats tLayout tLayout_n_le (fakeData tLayout clT.point clT.value) z o
    (fun i hi ↦ V5zCore.PlainZkTable.blockFreeT ⟨i, hi⟩) allPats 7 size_allPats
  rw [length_allPats, Nat.cast_ofNat] at h
  exact h

/-- **`εPat ≤ 2^-228`.** -/
theorem εPat_le : εPat ≤ (2 : ℝ≥0∞)⁻¹ ^ 228 := by
  have hc : c64 = (2 : ℝ≥0∞)⁻¹ ^ 64 := c64_eq_inv
  have hE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    rw [Fintype.card_eq_nat_card, V5z.Values.card_E']
    norm_num
  unfold εPat
  rw [hc, hE, nLeaves_T23, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ≥0∞) ^ 23 * (17 * (2 ^ 192 * ((2 : ℝ≥0∞)⁻¹ ^ 64) ^ 7))
      ≤ 2 ^ 23 * (2 ^ 5 * (2 ^ 192 * ((2 : ℝ≥0∞)⁻¹ ^ 64) ^ 7)) := by gcongr; norm_num
    _ = (2 : ℝ≥0∞)⁻¹ ^ 228 := by
      rw [← pow_mul, show (2 : ℝ≥0∞) ^ 23 * (2 ^ 5 * (2 ^ 192 * (2 : ℝ≥0∞)⁻¹ ^ (64 * 7))) =
        2 ^ 220 * (2 : ℝ≥0∞)⁻¹ ^ (228 + 220) by ring_nf]
      exact E2ECompleteness.two_pow_mul_inv_pow _ _

/-- **A leaf's first input in a list fixed before the table** (the table-free prefix's calls, the state's edges). -/
theorem prEvent_fakeTable_fixed (clT : Claim) (z : List E) (o : E) (s' : SimState) (l : List KeccakState) :
    Pr{let t ← (liftSim (fakeTable tLayout clT z o)).run s'}[∃ i ∈ Finset.range
      (V5zCore.PlainZkTable.nLeaves tLayout), ∃ x ∈ l,
      keccakChain.start (stackWordFast tLayout.n logInvRate t.1 i) = x] ≤
      l.length * ((V5zCore.PlainZkTable.nLeaves tLayout : ℕ) * (Fintype.card E * c64 ^ 17)) := by
  set D := fakeData tLayout clT.point clT.value
  rw [run_fakeTable_T]
  refine (prEvent_tb_le _ s' (fun t ↦ ∃ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves tLayout), ∃ x ∈ l,
    keccakChain.start (stackWordFast tLayout.n logInvRate t i) = x)).trans ?_
  · calc _ ≤ ∑ i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves tLayout), Pr{let r ← wordsDist tLayout.maskDim}[
            ∃ x ∈ l, keccakChain.start (stackWordFast tLayout.n logInvRate (tbT D z o r) i) = x] :=
          prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _i ∈ Finset.range (V5zCore.PlainZkTable.nLeaves tLayout),
            (l.length : ℝ≥0∞) * (Fintype.card E * c64 ^ 17) := by
          refine Finset.sum_le_sum fun i hi ↦ prEvent_exists_mem_list_le _ _ _ fun x _ ↦ ?_
          have hi' : i < V5zCore.PlainZkTable.nLeaves tLayout := Finset.mem_range.1 hi
          exact prEvent_start_le tLayout tLayout_n_le D z o hi' (V5zCore.PlainZkTable.blockFreeT ⟨i, hi'⟩) x
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.prEvent_tableBadPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.prEvent_tableBadPat

/-- info: 'V5z.StepWT.GlueW.εPat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.εPat_le

/-- info: 'V5z.StepWT.GlueW.duplexInput_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.duplexInput_matches

/-- info: 'V5z.StepWT.GlueW.nodeBlock_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.nodeBlock_matches

/-- info: 'V5z.StepWT.GlueW.prEvent_fakeTable_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.prEvent_fakeTable_fixed
