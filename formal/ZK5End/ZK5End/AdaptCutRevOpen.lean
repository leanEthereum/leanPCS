-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the opened rows of `FrozenRel`'s good histories at the leaves the
-- proof shows (`revOpen`), after `PlainZkTable`'s `pf_reveal` (`FlagReveal.lean`); about leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) `proveClaimWith`, `runFrom` and `Tree.opening`.
import ZK5End.AdaptCutRel
import ZK5End.RevOpen
import PlainZkTable.FlagFeed
import WhirView.PrefixReach

/-!
# The opened rows at the leaves the proof shows: `rowsAt_revOpen`, `goodO_iff_shift`, `cutSwapR_W`, `cutSwapR_T`

**An output with a proof shows its rows** (`ProverFacts.reveal`'s analogue): the opening driven on the answers `h`
is mumbai's prover run on the feed `h` (`nxtT_out`, `head_advance_run`, `proveClaimWith_hom`), whose proof's first
`q0 n` openings are the committed tree's at the level-0 positions (`proveClaimWith_fpop_openings`,
`runFrom_reach0`). The opening at `q` is `⟨word i, pathAt H lv i⟩`, `i = q % 2^H`; where the level-0 digests of
`lv` are distinct (`Distinct0`), a path names its leaf (`opened_leaf`). So two tables whose openings output the same
proof after `h` agree at every leaf `revOpen` reads off it: **`rowsAt_revOpen`**, `RowsAt L (revOpen L) w c claim h`
for every `w` with `Distinct0`, commitment, claim and history (`6 ≤ L.n`).

**The good histories at `revOpen`**: **`goodO_iff_shift`**, `GoodO L (revOpen L) w c claim h ↔ (Surj L w.z →
ShiftAt L w c claim h)` at `Distinct0`; `badO_revOpen`: a bad history has `Surj`, and `¬ Distinct0` or `¬ ShiftAt`.

**C1 ≈ C2 at `revOpen`** (`cutSwapR_W`, `cutSwapR_T`): within the two flags of `flagOpen L (badRev L)`, the bad
histories **`badRev L w c claim h = Surj L w.z ∧ (¬ Distinct0 (treeH L) w.levels.toArray ∨ ¬ ShiftAt L w c claim h)`**
(`frozenRel_revOpen`), and `3 · 2^-128 + εzW Qpre` (`εzT Qpre`). Its first disjunct is of the commitment alone
(`anyBad_badRev`): a collision among the simulated leaf digests.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView
open V5zCore.PlainZkTable (head advance fimpl head_advance_run)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### mumbai's prover on a feed -/

/-- **An opening proof on the feed opened the tree first**, at `q0 n` positions. -/
theorem proveClaimWith_fpop_openings (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (s : FS) (hadm : Whir.Admissible claim.point.length logInvRate) (hn : claim.point.length ≤ 64)
    (p : Compile.Proof) (hp : ((proveClaimWith fpop fuel tree table c claim).run s).1 = some p) :
    ∃ qs : List ℕ, qs.length = q0 claim.point.length ∧ ∃ rest, p.openings = qs.map tree.opening ++ rest := by
  have e : ((proveClaimWith fpop fuel tree table c claim).run s).1 =
      let r2 := (pcsSpongeWith fpop c claim).run s
      let r3 := (Compile.absorb fpop r2.1 (digestScalars tree.root).1 dsObserve).run r2.2
      let r4 := (Compile.absorb fpop r3.1 (digestScalars tree.root).2 dsObserve).run r3.2
      let r5 := (oodPointWith fpop claim.point.length c.root).run r4.2
      let r6 := (runFrom fpop fuel (verifyStackedOpening claim.point.length logInvRate
        (pcsStackClaims r5.1 c claim)) (some (pcsOpeningScript claim.point.length table r5.1 c claim))
        r4.1 [tree]).run r5.2
      r6.1.map fun u ↦ (⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: u.1, u.2⟩ :
        Compile.Proof) := rfl
  rw [e] at hp
  dsimp only at hp
  obtain ⟨⟨str, ops⟩, h1, h2⟩ := option_map_some hp
  obtain ⟨hl, rest, hops⟩ := runFrom_reach0 fuel _ _ _ _ _ _ tree
    (reach0_verifyStackedOpening _ _ hadm hn) rfl str ops h1
  exact ⟨_, hl, rest, by rw [← h2]; exact hops⟩

variable (L : V5zCore.Layout)

/-- **The opening over one function, run on the feed**, is mumbai's prover over the feed. -/
theorem simulateQ_fimpl_openC (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) :
    simulateQ fimpl (openC L w c claim t) =
      proveClaimWith fpop nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim := by
  have e := proveClaimWith_hom (simHom fimpl) callS nonceFuel
    ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim
  rw [show simulateQ fimpl (openC L w c claim t) = (simHom fimpl).app (proveClaimWith callS nonceFuel
    ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim) from rfl, e]
  congr 1

/-- **The opening's output after the answers `h`** is mumbai's prover's on the feed `h`. -/
theorem nxtT_out (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (h : List KeccakState)
    (pr : Option Compile.Proof) (ht : nxtT L w c claim t h = .inr pr) :
    ((proveClaimWith fpop nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim).run
      (h, [])).1 = pr := by
  have e := head_advance_run (openC L w c claim t) h [] h.length le_rfl
  rw [List.take_length] at e
  unfold nxtT at ht
  rw [ht] at e
  split at e
  · cases e
  · rw [← simulateQ_fimpl_openC]
    exact (Sum.inr.inj e).symm

/-! ### A path names its leaf -/

theorem sibling_lt {H : ℕ} (hH : 1 ≤ H) {j : ℕ} (hj : j < 2 ^ H) : sibling j < 2 ^ H := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ H = 2 * m := ⟨2 ^ (H - 1), by rw [← pow_succ']; congr 1; omega⟩
  unfold sibling
  split_ifs <;> omega

theorem sibling_inj {a b : ℕ} (h : sibling a = sibling b) : a = b := by
  unfold sibling at h
  split_ifs at h <;> omega

/-- **The opening at `q` whose path is `i`'s opens `i`**, where the level-0 digests are distinct. -/
theorem opened_leaf {H : ℕ} (word : Word) (lv : Array (Array Digest)) (hH : 1 ≤ H) (hD : Distinct0 H lv)
    (q i : ℕ) (hi : i < 2 ^ H) (hp : ((⟨H, word, lv⟩ : Tree).opening q).path = pathAt H lv i) :
    ((⟨H, word, lv⟩ : Tree).opening q).leaf = word i := by
  have hq : q % 2 ^ H < 2 ^ H := Nat.mod_lt _ (by positivity)
  change pathAt H lv (q % 2 ^ H) = pathAt H lv i at hp
  have h0 := congrArg (fun l ↦ l[0]?) hp
  have hr : (List.range H)[0]? = some 0 := by
    rw [List.getElem?_range (by omega)]
  simp only [pathAt, List.getElem?_map, hr, Option.map_some, pow_zero, Nat.div_one, Option.some.injEq] at h0
  have := sibling_inj (hD _ _ (sibling_lt hH hq) (sibling_lt hH hi) h0)
  change word (q % 2 ^ H) = word i
  rw [this]

/-! ### The opened rows -/

theorem treeH_eq_height : treeH L = height L.n := rfl

theorem one_le_treeH : 1 ≤ treeH L := by
  unfold treeH
  rw [PcsQuotient.laneFold, PcsQuotient.logInvRate]
  omega

theorem nLeaves_le_treeH (h6 : 6 ≤ L.n) : PlainZkTable.nLeaves L ≤ 2 ^ treeH L := by
  unfold PlainZkTable.nLeaves treeH
  rw [PcsQuotient.laneFold, PcsQuotient.logInvRate]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The rows of the leaves the proof shows**: two tables whose openings output the same proof after `h` agree
at every leaf `revOpen` reads off it, at committed levels with distinct level-0 digests. -/
theorem rowsAt_revOpen (h6 : 6 ≤ L.n) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hD : Distinct0 (treeH L) w.levels.toArray) : RowsAt L (revOpen L) w c claim h := by
  intro pr d d' r r' h1 h2 i hi
  simp only [revList, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  cases pr with
  | none => simp at hj
  | some p =>
    simp only [revOpen] at hj
    split_ifs at hj with hadm
    · obtain ⟨op, hop, hpath⟩ := (Finset.mem_filter.1 hj).2
      have key : ∀ t : Array K, nxtT L w c claim t h = .inr (some p) →
          op.leaf = stackWordFast L.n logInvRate t j.val := by
        intro t ht
        obtain ⟨qs, hl, rest, hops⟩ := proveClaimWith_fpop_openings nonceFuel _ t c claim (h, []) hadm.1 hadm.2 p
          (nxtT_out L w c claim t h _ ht)
        rw [hops, List.take_left' (by rw [List.length_map, hl])] at hop
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hop
        exact opened_leaf _ _ (one_le_treeH L) hD q j.val (lt_of_lt_of_le j.isLt (nLeaves_le_treeH L h6)) hpath
      rw [← key _ h1, ← key _ h2]
    · simp at hj

/-- **The good histories at `revOpen`** are Lemma 2's shift, at committed levels with distinct level-0 digests. -/
theorem goodO_iff_shift (h6 : 6 ≤ L.n) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hD : Distinct0 (treeH L) w.levels.toArray) :
    GoodO L (revOpen L) w c claim h ↔ (Surj L w.z → ShiftAt L w c claim h) :=
  ⟨fun hg hs ↦ (hg hs).1, fun hg hs ↦ ⟨hg hs, rowsAt_revOpen L h6 w c claim h hD⟩⟩

/-- **The bad histories at `revOpen`**: the commitment's point has `Surj`, and a collision among the level-0
digests or no shift. -/
def badRev (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  Surj L w.z ∧ (¬ Distinct0 (treeH L) w.levels.toArray ∨ ¬ ShiftAt L w c claim h)

/-- A bad history at `revOpen` is `badRev`. -/
theorem badO_revOpen (h6 : 6 ≤ L.n) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hb : badO L (revOpen L) w c claim h) : badRev L w c claim h := by
  by_cases hD : Distinct0 (treeH L) w.levels.toArray
  · unfold badO at hb
    rw [goodO_iff_shift L h6 w c claim h hD, Classical.not_imp] at hb
    exact ⟨hb.1, .inr hb.2⟩
  · by_contra hn
    refine hb fun hs ↦ ?_
    simp only [badRev, not_and, not_or, not_not] at hn
    exact absurd (hn hs).1 hD

/-- **A bad prefix of `badRev`**: a collision among the level-0 digests at a `Surj` point, or a prefix with no
shift. -/
theorem anyBad_badRev (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) :
    anyBad (badRev L w c claim) h ↔
      Surj L w.z ∧ (¬ Distinct0 (treeH L) w.levels.toArray ∨ anyBad (fun h ↦ ¬ ShiftAt L w c claim h) h) := by
  constructor
  · rintro ⟨j, hj, hs, hb⟩
    exact ⟨hs, hb.imp id fun hb ↦ ⟨j, hj, hb⟩⟩
  · rintro ⟨hs, hD | ⟨j, hj, hb⟩⟩
    · exact ⟨0, Nat.zero_le _, hs, .inl hD⟩
    · exact ⟨j, hj, hs, .inr hb⟩

/-- **`FrozenRel` at `revOpen`**, the bad histories `badRev`. -/
theorem frozenRel_revOpen (h6 : 6 ≤ L.n) (good : List E → Prop) (D : Fin L.dataDim → K) (t₀ : Array K) :
    FrozenRel L good (revOpen L) D (badRev L) t₀ :=
  frozenRel_of_good L good (revOpen L) D t₀ (badRev L) fun w c claim h hs hb ↦ by
    simp only [badRev, not_and, not_or, not_not] at hb
    obtain ⟨hD, hsh⟩ := hb hs
    exact ⟨hsh, rowsAt_revOpen L h6 w c claim h hD⟩

/-! ### C1 ≈ C2 at `W` and `T`, the leaves the proof shows -/

/-- **C1 ≈ C2 at `W`, the leaves the proof shows**: within the two hybrids' flags of `badRev` (a collision among
the simulated leaf digests, or a prefix of the opening's answers with no shift) and the commitment's point's bound,
from `E₀` of at most `Qpre` edges. -/
theorem cutSwapR_W {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb wLayout false goodW (revOpen wLayout) D mid post E₀)
      (adaptHyb wLayout true goodW (revOpen wLayout) D mid post E₀)
      (Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout false goodW D
          (flagOpen wLayout (badRev wLayout) (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout true goodW D
          (flagOpen wLayout (badRev wLayout) (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  cutSwap_W (revOpen wLayout) D mid post (badRev wLayout) (zeroT wLayout)
    (frozenRel_revOpen wLayout (by rw [V5zCore.wLayout_n]; norm_num) goodW D _) E₀ Qpre hE

/-- **C1 ≈ C2 at `T`, the leaves the proof shows**: within the two hybrids' flags of `badRev` and the commitment's
point's bound, from `E₀` of at most `Qpre` edges. -/
theorem cutSwapR_T {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb tLayout false goodT (revOpen tLayout) D mid post E₀)
      (adaptHyb tLayout true goodT (revOpen tLayout) D mid post E₀)
      (Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout false goodT D
          (flagOpen tLayout (badRev tLayout) (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout true goodT D
          (flagOpen tLayout (badRev tLayout) (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run'
            (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  cutSwap_T (revOpen tLayout) D mid post (badRev tLayout) (zeroT tLayout)
    (frozenRel_revOpen tLayout (by rw [V5zCore.tLayout_n]; norm_num) goodT D _) E₀ Qpre hE

end

end V5z.StepWT

/-- info: 'V5z.StepWT.rowsAt_revOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.rowsAt_revOpen

/-- info: 'V5z.StepWT.goodO_iff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.goodO_iff_shift

/-- info: 'V5z.StepWT.cutSwapR_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_W

/-- info: 'V5z.StepWT.cutSwapR_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_T
