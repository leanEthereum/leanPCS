-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): C2 (`adaptHyb L true`, the fake table on the commitment's own
-- mask moved onto the answer's fibre, the opened leaves programmed after the opening) against C3 (`adaptCut L true`,
-- `simOpen`: a fresh mask moved onto the fibre, every leaf programmed before the opening), reduced to one opening on
-- a fibre with the chain answers averaged over their digests (`LeafSwap`).
import ZK5End.AdaptCutYs
import ZK5End.SurjZ
import ZK5End.GoodPoints

/-!
# C2 ≈ C3 from one opening on a fibre: `c2c3_of_leafSwap`

Both experiments run the simulated prefix `preOne L true D mid`; `within_of_ysClose` reduces them to their
continuations weighted over the answer's fibre `fib L D z o` and averaged over the chain answers with given digests.
At a good claim on the commitment `⟨root, o⟩` whose value is the data's (else both cut, the masks invisible at good
points: `flagOf_eq`), with `D' = fakeData L pt v` and the masks' answer map at `z` onto (`Surj`):

* **C2** (`hybCont_fib`): `fixMask L D' z o r` is one shift on the fibre (`fixMask_eq_add`), so the fibre sum is the
  fake data's fibre sum of `openRun` (mumbai's prover, then the opened leaves programmed, then `post`);
* **C3** (`cutCont_fib`): `simOpen`'s fresh mask `r'` moved onto the fibre: `r' ↦ fixMask L D' z o r'` sends each
  fibre of `D'`'s answers onto `fib L D' z o` by one shift (`sum_fixMask`, the fibres' masses all equal:
  `fibMass_eq`), so the fibre sum is the fake data's fibre sum of **`allRun`** (every leaf programmed, then the prover,
  then `post`); `layoutOf L.n = L` (`layoutOf_W`, `layoutOf_T`).

What is left is **`LeafSwap L good rev post ε`**: for any data `D'`, digests `d`, commitment rest (levels, root, `z`
with `Surj`), answer `o`, good short claim on `⟨root, o⟩` and state `s`, `openRun` and `allRun` of the tables
`L.table D' m`, weighted over `m ∈ fib L D' z o` and averaged over the chain answers with digests `d` (`ysW`), are
within `ε` times the weights' mass, both ways: the leaves' programming moved (every leaf, before the prover; against the
opened ones, after it), WP-H's `ideal ≈ hyb` for one opening (`LeafProgOpen.close_all_open`).

**`c2c3_of_leafSwap`**: `Within C2 C3 (ε + Pr[¬ Surj z])`. At the deployed layouts and good points
(`c2c3_W`, `c2c3_T`, with `SurjZ`'s `prSurjZ_W`, `prSurjZ_T`): `ε + 3 · 2^-128 + εzW Qpre` (`εzT`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep coinsOf)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### The layouts of the tested sizes -/

theorem layoutOf_W : layoutOf wLayout.n = wLayout := by
  unfold layoutOf
  rw [if_pos rfl]

theorem layoutOf_T : layoutOf tLayout.n = tLayout := by
  unfold layoutOf
  rw [if_neg (by rw [V5zCore.wLayout_n, V5zCore.tLayout_n]; decide)]

variable (L : V5zCore.Layout)

/-! ### The opening with every leaf programmed first -/

/-- **One opening with every leaf programmed first** (`simOpen`'s order): every leaf's chain of the table's word
programmed onto the committed chain answers, mumbai's prover with the committed levels, `post`. -/
def allRun {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) : StateT SimState ProbComp Bool := do
  let word := stackWordFast L.n logInvRate t
  programLeaves (2 ^ height L.n) word w.ys
  let o ← proveClaimWith simPerm nonceFuel ⟨height L.n, word, w.levels.toArray⟩ t c claim
  liftSim (post st o)

/-- Its probability. -/
def allP {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) : ℝ≥0∞ :=
  Pr{let b ← (allRun L post w st c claim t).run' s}[b = true]

/-! ### The fibres -/

/-- **A shift between two fibres.** -/
theorem sum_fib_shift' (D D' : Fin L.dataDim → K) (z : List E) (o o' : E) (ρ : Fin L.maskDim → K)
    (hρ : tableEval (L.maskOf ρ).toArray z =
      (o' - tableEval (L.dataOf D').toArray z) - (o - tableEval (L.dataOf D).toArray z))
    (G : (Fin L.maskDim → K) → ℝ≥0∞) :
    ∑ r ∈ fib L D z o, μm L r * G (r + ρ) = ∑ r ∈ fib L D' z o', μm L r * G r := by
  refine Finset.sum_nbij' (· + ρ) (· - ρ) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r _ ↦ add_sub_cancel_right r _)
    (fun r _ ↦ sub_add_cancel r _) fun r _ ↦ ?_
  · have h := (Finset.mem_filter.1 hr).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [ansOf_eq] at h ⊢
    rw [maskEval_add, hρ, ← h]
    ring
  · have h := (Finset.mem_filter.1 hr).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [ansOf_eq] at h ⊢
    rw [maskEval_sub, hρ, ← h]
    ring
  · rw [μm_const L r (r + ρ)]

/-- **All fibres weigh the same** where the masks' answer map is onto. -/
theorem fibMass_eq {z : List E} (hs : Surj L z) (D D' : Fin L.dataDim → K) (o o' : E) :
    ∑ r ∈ fib L D z o, μm L r = ∑ r ∈ fib L D' z o', μm L r := by
  have h := sum_fib_shift' L D D' z o o' _ (maskShift_spec L z _ (hs _)) fun _ ↦ 1
  simpa using h

/-- **A fresh mask moved onto the fibre**: weighted by a fibre's mass, the average over a fresh mask of
`f (fixMask L D' z o r')` is `f`'s sum over `fib L D' z o`. -/
theorem sum_fixMask {z : List E} (hs : Surj L z) (D D' : Fin L.dataDim → K) (o : E)
    (f : (Fin L.maskDim → K) → ℝ≥0∞) :
    (∑ r ∈ fib L D z o, μm L r) * ∑ r', μm L r' * f (fixMask L D' z o r') =
      ∑ m ∈ fib L D' z o, μm L m * f m := by
  classical
  have h1 : ∑ r', μm L r' * f (fixMask L D' z o r') =
      ∑ t ∈ answers L D' z, ∑ m ∈ fib L D' z o, μm L m * f m := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := answers L D' z)
      (g := fun r ↦ ansOf L D' r z) fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfix : ∀ r ∈ fib L D' z t, fixMask L D' z o r = r + maskShift L z (o - t) := by
      intro r hr
      have h := (Finset.mem_filter.1 hr).2
      unfold fixMask
      rw [show tableEval (L.table D' r).toArray z = ansOf L D' r z from rfl, h]
    rw [show (Finset.univ.filter fun r ↦ ansOf L D' r z = t) = fib L D' z t from rfl,
      Finset.sum_congr rfl fun r hr ↦ by rw [hfix r hr]]
    exact sum_fib_shift' L D' D' z t o _ (by rw [maskShift_spec L z _ (hs _)]; ring) f
  rw [h1, Finset.mul_sum]
  calc ∑ t ∈ answers L D' z, (∑ r ∈ fib L D z o, μm L r) * ∑ m ∈ fib L D' z o, μm L m * f m
      = ∑ t ∈ answers L D' z, (∑ r ∈ fib L D' z t, μm L r) * ∑ m ∈ fib L D' z o, μm L m * f m :=
        Finset.sum_congr rfl fun t _ ↦ by rw [fibMass_eq L hs D D' o t]
    _ = ∑ m ∈ fib L D' z o, μm L m * f m := by rw [← Finset.sum_mul, sum_fib_mass, one_mul]

/-! ### The two continuations at a good claim -/

variable {σ : Type}

/-- **C2's continuation at a good claim** whose value is the data's: the fake data's fibre sum of `openRun`. -/
theorem hybCont_fib (good : List E → Prop) (hvis : MasksInvisibleAt L good) (rev : RevF L)
    (D : Fin L.dataDim → K) (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (o : E) (st : σ) (claim : Claim) (s : SimState) (hs : Surj L w.z) (hg : good claim.point)
    (hl : claim.point.length ≤ L.n) (hv : claim.value = tableEval (L.dataOf D).toArray claim.point) :
    fibSum L (hybCont L true good rev D post) D w o (.inr (st, ⟨w.root, o⟩, claim)) s =
      ∑ m ∈ fib L (fakeData L claim.point claim.value) w.z o, μm L m *
        openP L rev post w st ⟨w.root, o⟩ claim s (L.table (fakeData L claim.point claim.value) m).toArray := by
  have hf : ∀ r, flagOf L good D (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim))) = false := fun r ↦ by
    rw [flagOf_eq L good hvis D w r o st _ claim rfl hg hl]
    simpa using hv
  unfold fibSum
  rw [← sum_fib_shift L D (fakeData L claim.point claim.value) w.z o hs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hybCont_eq_open L true good rev D post w r o st _ claim (hf r), hybTable_true,
    fixMask_eq_add L D _ w.z o r hr]
  rfl

/-- **C3's continuation at a good claim** whose value is the data's: the fake data's fibre sum of `allRun`. -/
theorem cutCont_fib (good : List E → Prop) (hvis : MasksInvisibleAt L good) (hlay : layoutOf L.n = L)
    (D : Fin L.dataDim → K) (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (o : E) (st : σ) (claim : Claim) (s : SimState) (hs : Surj L w.z) (hg : good claim.point)
    (hl : claim.point.length ≤ L.n) (hv : claim.value = tableEval (L.dataOf D).toArray claim.point) :
    fibSum L (cutCont L good D post) D w o (.inr (st, ⟨w.root, o⟩, claim)) s =
      ∑ m ∈ fib L (fakeData L claim.point claim.value) w.z o, μm L m *
        allP L post w st ⟨w.root, o⟩ claim s (L.table (fakeData L claim.point claim.value) m).toArray := by
  set D' := fakeData L claim.point claim.value
  have hf : ∀ r, flagOf L good D (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim))) = false := fun r ↦ by
    rw [flagOf_eq L good hvis D w r o st _ claim rfl hg hl]
    simpa using hv
  have hk : ∀ r, cutCont L good D post (preOut L w r o (.inr (st, ⟨w.root, o⟩, claim))) =
      liftSim (sampleWords L.maskDim) >>= fun r' ↦
        allRun L post w st ⟨w.root, o⟩ claim (L.table D' (fixMask L D' w.z o r')).toArray := by
    intro r
    simp only [cutCont, hf r, Bool.false_eq_true, ite_false]
    show (do let o' ← simOpen (Hd5.sim L.n w.ys w.levels w.z) ⟨w.root, o⟩ claim; liftSim (post st o')) = _
    simp only [simOpen]
    rw [hlay]
    simp only [fakeTable, liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, allRun, D']
  have hp : Pr{let b ← (liftSim (sampleWords L.maskDim) >>= fun r' ↦
        allRun L post w st ⟨w.root, o⟩ claim (L.table D' (fixMask L D' w.z o r')).toArray).run' s}[b = true] =
      ∑ r', μm L r' * allP L post w st ⟨w.root, o⟩ claim s (L.table D' (fixMask L D' w.z o r')).toArray := by
    rw [run'_bind_eq, indep_sampleWords L.maskDim s, bind_map_left, prEvent_bind_eq_tsum, tsum_fintype]
    rfl
  unfold fibSum
  simp only [hk, hp]
  rw [← Finset.sum_mul]
  exact sum_fixMask L hs D D' o fun m ↦ allP L post w st ⟨w.root, o⟩ claim s (L.table D' m).toArray

/-- A claim the cut drops whatever the mask is cut by `cutCont` too. -/
theorem cutCont_eq_of_cut (good : List E → Prop) (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre)
    (r : Fin L.maskDim → K) (o : E) (st : σ) (c : Commitment) (claim : Claim)
    (h : ¬ (c = ⟨w.root, o⟩ ∧ good claim.point ∧ claim.point.length ≤ L.n)) :
    cutCont L good D post (preOut L w r o (.inr (st, c, claim))) = pure false := by
  have hf : flagOf L good D (preOut L w r o (.inr (st, c, claim))) = true := by
    simp only [flagOf, preOut, BadOne, BadOpen, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h₁ : c = ⟨w.root, o⟩
    · by_cases h₂ : good claim.point
      · exact Or.inr (Nat.lt_of_not_le fun hl ↦ h ⟨h₁, h₂, hl⟩)
      · exact Or.inl (by classical exact decide_eq_true (Or.inr (Or.inr h₂)))
    · exact Or.inl (by classical exact decide_eq_true (Or.inl h₁))
  simp only [cutCont, hf, ite_true]

/-! ### `LeafSwap` and C2 ≈ C3 -/

/-- **The leaves' programming moved, for one opening on a fibre**: for any data `D'`, digests `d`, commitment rest
`q` (levels, root, out-of-domain point `z` with `Surj`), answer `o`, good claim of at most `L.n` coordinates on
`⟨root, o⟩` and state `s`, the opening with the opened leaves programmed after the prover (`openP`) and with every
leaf programmed before it (`allP`), of the tables `L.table D' m` weighted over `m ∈ fib L D' z o` and averaged over
the chain answers with digests `d`, are within `ε` times the weights' mass, both ways. -/
def LeafSwap (good : List E → Prop) (rev : RevF L)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) (st : σ)
    (claim : Claim) (s : SimState), Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    (∑' ys, ysW (2 ^ height L.n) d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
        openP L rev post (mkPre ys q) st ⟨q.2.1, o⟩ claim s (L.table D' m).toArray ≤
      ∑' ys, ysW (2 ^ height L.n) d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
        allP L post (mkPre ys q) st ⟨q.2.1, o⟩ claim s (L.table D' m).toArray +
      ε * (∑' ys, ysW (2 ^ height L.n) d ys) * ∑ m ∈ fib L D' q.2.2 o, μm L m) ∧
    (∑' ys, ysW (2 ^ height L.n) d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
        allP L post (mkPre ys q) st ⟨q.2.1, o⟩ claim s (L.table D' m).toArray ≤
      ∑' ys, ysW (2 ^ height L.n) d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m *
        openP L rev post (mkPre ys q) st ⟨q.2.1, o⟩ claim s (L.table D' m).toArray +
      ε * (∑' ys, ysW (2 ^ height L.n) d ys) * ∑ m ∈ fib L D' q.2.2 o, μm L m)

/-- **`YsClose` both ways from `LeafSwap`.** -/
theorem ysClose_of_leafSwap (good : List E → Prop) (hvis : MasksInvisibleAt L good) (hlay : layoutOf L.n = L)
    (rev : RevF L) (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε : ℝ≥0∞)
    (h : LeafSwap L good rev post ε) :
    YsClose L (hybCont L true good rev D post) (cutCont L good D post) D (surjB L) ε ∧
      YsClose L (cutCont L good D post) (hybCont L true good rev D post) D (surjB L) ε := by
  classical
  -- the two continuations agree on a verdict and on a cut claim
  have heq : ∀ (q : List (Array Digest) × Digest × List E) (o : E) (e : Bool ⊕ (σ × Commitment × Claim))
      (s : SimState), (∀ st c claim, e = .inr (st, c, claim) →
        ¬ (c = ⟨q.2.1, o⟩ ∧ good claim.point ∧ claim.point.length ≤ L.n)) → ∀ ys,
      fibSum L (hybCont L true good rev D post) D (mkPre ys q) o e s =
        fibSum L (cutCont L good D post) D (mkPre ys q) o e s := by
    intro q o e s he ys
    unfold fibSum
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases e with b | ⟨st, c, claim⟩
    · rw [hybCont_eq_of_inl]
      simp [cutCont, flagOf, contOne, preOut]
    · rw [hybCont_eq_of_cut L true good rev D post _ r o st c claim (he st c claim rfl),
        cutCont_eq_of_cut L good D post _ r o st c claim (he st c claim rfl)]
  -- a good claim with the wrong value: both cut
  have hzero : ∀ (q : List (Array Digest) × Digest × List E) (o : E) (st : σ) (claim : Claim) (s : SimState),
      good claim.point → claim.point.length ≤ L.n → claim.value ≠ tableEval (L.dataOf D).toArray claim.point →
      ∀ ys, fibSum L (hybCont L true good rev D post) D (mkPre ys q) o (.inr (st, ⟨q.2.1, o⟩, claim)) s = 0 ∧
        fibSum L (cutCont L good D post) D (mkPre ys q) o (.inr (st, ⟨q.2.1, o⟩, claim)) s = 0 := by
    intro q o st claim s hg hl hv ys
    have hf : ∀ r, flagOf L good D (preOut L (mkPre ys q) r o (.inr (st, ⟨q.2.1, o⟩, claim))) = true := fun r ↦
      (flagOf_eq L good hvis D (mkPre ys q) r o st _ claim rfl hg hl).trans (by simpa using hv)
    constructor <;>
    · unfold fibSum
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [hybCont, cutCont, hf r]
  have key : ∀ (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E)
      (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState), surjB L q.2.2 = true →
      (∀ ys, fibSum L (hybCont L true good rev D post) D (mkPre ys q) o e s =
        fibSum L (cutCont L good D post) D (mkPre ys q) o e s) ∨
      ∃ st claim, e = .inr (st, ⟨q.2.1, o⟩, claim) ∧ good claim.point ∧ claim.point.length ≤ L.n ∧
        claim.value = tableEval (L.dataOf D).toArray claim.point := by
    intro d q o e s _
    by_cases hc : ∃ st claim, e = .inr (st, ⟨q.2.1, o⟩, claim) ∧ good claim.point ∧
        claim.point.length ≤ L.n
    · obtain ⟨st, claim, rfl, hg, hl⟩ := hc
      by_cases hv : claim.value = tableEval (L.dataOf D).toArray claim.point
      · exact Or.inr ⟨st, claim, rfl, hg, hl, hv⟩
      · refine Or.inl fun ys ↦ ?_
        rw [(hzero q o st claim s hg hl hv ys).1, (hzero q o st claim s hg hl hv ys).2]
    · refine Or.inl (heq q o e s fun st c claim he hcut ↦ hc ?_)
      obtain ⟨rfl, hg, hl⟩ := hcut
      exact ⟨st, claim, he, hg, hl⟩
  have main : ∀ (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) (st : σ) (claim : Claim)
      (s : SimState), Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
      claim.value = tableEval (L.dataOf D).toArray claim.point →
      (∀ ys, fibSum L (hybCont L true good rev D post) D (mkPre ys q) o (.inr (st, ⟨q.2.1, o⟩, claim)) s =
        ∑ m ∈ fib L (fakeData L claim.point claim.value) q.2.2 o, μm L m *
          openP L rev post (mkPre ys q) st ⟨q.2.1, o⟩ claim s
            (L.table (fakeData L claim.point claim.value) m).toArray) ∧
      (∀ ys, fibSum L (cutCont L good D post) D (mkPre ys q) o (.inr (st, ⟨q.2.1, o⟩, claim)) s =
        ∑ m ∈ fib L (fakeData L claim.point claim.value) q.2.2 o, μm L m *
          allP L post (mkPre ys q) st ⟨q.2.1, o⟩ claim s
            (L.table (fakeData L claim.point claim.value) m).toArray) := by
    intro d q o st claim s hs hg hl hv
    exact ⟨fun ys ↦ hybCont_fib L good hvis rev D post (mkPre ys q) o st claim s hs hg hl hv,
      fun ys ↦ cutCont_fib L good hvis hlay D post (mkPre ys q) o st claim s hs hg hl hv⟩
  constructor
  · intro d q o e s hz
    rcases key d q o e s hz with he | ⟨st, claim, rfl, hg, hl, hv⟩
    · simp_rw [he]
      exact le_self_add
    · have hs : Surj L q.2.2 := by simpa [surjB] using hz
      obtain ⟨h₀, h₁⟩ := main d q o st claim s hs hg hl hv
      simp_rw [h₀, h₁]
      rw [fibMass_eq L hs D (fakeData L claim.point claim.value) o o]
      exact (h (fakeData L claim.point claim.value) d q o st claim s hs hg hl).1
  · intro d q o e s hz
    rcases key d q o e s hz with he | ⟨st, claim, rfl, hg, hl, hv⟩
    · simp_rw [he]
      exact le_self_add
    · have hs : Surj L q.2.2 := by simpa [surjB] using hz
      obtain ⟨h₀, h₁⟩ := main d q o st claim s hs hg hl hv
      simp_rw [h₀, h₁]
      rw [fibMass_eq L hs D (fakeData L claim.point claim.value) o o]
      exact (h (fakeData L claim.point claim.value) d q o st claim s hs hg hl).2

/-- **C2 ≈ C3 from `LeafSwap`**: within `ε` plus the probability that the commitment's out-of-domain point is not
`Surj`. -/
theorem c2c3_of_leafSwap (good : List E → Prop) (hvis : MasksInvisibleAt L good) (hlay : layoutOf L.n = L)
    (rev : RevF L) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε : ℝ≥0∞)
    (h : LeafSwap L good rev post ε) (E₀ : Edges) :
    Within (adaptHyb L true good rev D mid post E₀) (adaptCut L true good D mid post E₀)
      (ε + Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[surjB L ws.1.z = false]) :=
  within_of_ysClose L D mid _ _ (surjB L) ε (ysClose_of_leafSwap L good hvis hlay rev D post ε h).1
    (ysClose_of_leafSwap L good hvis hlay rev D post ε h).2 (E₀, [])

theorem Within.mono' {A B : ProbComp Bool} {ε δ : ℝ≥0∞} (h : Within A B ε) (hle : ε ≤ δ) : Within A B δ :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- **C2 ≈ C3 at `W`** (good points `goodW`): within `ε + 3 · 2^-128 + εzW Qpre` from at most `Qpre` edges. -/
theorem c2c3_W (rev : RevF wLayout) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε : ℝ≥0∞)
    (h : LeafSwap wLayout goodW rev post ε) (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb wLayout true goodW rev D mid post E₀) (adaptCut wLayout true goodW D mid post E₀)
      (ε + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  Within.mono' (c2c3_of_leafSwap wLayout goodW masksInvisibleAt_W layoutOf_W rev D mid post ε h E₀)
    (by gcongr; exact prSurjZ_W E₀ Qpre hE)

/-- **C2 ≈ C3 at `T`** (good points `goodT`): within `ε + 3 · 2^-128 + εzT Qpre` from at most `Qpre` edges. -/
theorem c2c3_T (rev : RevF tLayout) (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε : ℝ≥0∞)
    (h : LeafSwap tLayout goodT rev post ε) (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb tLayout true goodT rev D mid post E₀) (adaptCut tLayout true goodT D mid post E₀)
      (ε + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  Within.mono' (c2c3_of_leafSwap tLayout goodT masksInvisibleAt_T layoutOf_T rev D mid post ε h E₀)
    (by gcongr; exact prSurjZ_T E₀ Qpre hE)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.c2c3_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.c2c3_W

/-- info: 'V5z.StepWT.c2c3_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.c2c3_T
