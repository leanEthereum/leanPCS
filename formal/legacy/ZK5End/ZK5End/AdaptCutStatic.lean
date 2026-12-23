-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the fake table's fibre moved onto the fake data's fibre by
-- `fixMask` (Lemma 2's shift keeping the answer, `ZK_PLAIN_WHIR.md` §4), so the swap is the static theorem on fibres.
import ZK5End.AdaptCutSwap
import ZK5End.MaskUniform
import ZK5End.Explicit

/-!
# `OpenSwap` from the static swap on fibres: `openSwap_of_static`

At a good claim on the commitment `⟨root, o⟩` (point `pt`, value `v`), C1 opens `L.table D r` and C2 opens
`L.table D' (fixMask L D' z o r)`, `D' = fakeData L pt v`, for `r` on the fibre `fib L D z o` of the answer. Where
the masks' answer map at `z` is onto (`Surj L z`), `fixMask L D' z o r = r + ρ₀` with one shift
`ρ₀ = maskShift L z (D(z) − D'(z))` on the whole fibre (`fixMask_eq_add`), and `r ↦ r + ρ₀` carries `fib L D z o`
onto `fib L D' z o` (`add_mem_fib`, `sub_mem_fib`), the masks' law uniform (`μm_const`). So C2's fibre sum is the fake
data's own fibre sum of the same opening (`fibSum_fake_eq`), and with the masks invisible at good points
(`MasksInvisibleAt`: the cut then reads `v = D(pt)` only) the swap is

**`StaticSwap`**: for data `D`, the fake data `D'` at a good claim with `v = D(pt)`, one opening (`openRun`: mumbai's
prover with the committed levels, the opened leaves programmed, `post`) from any state, weighted over `fib L D z o`
and over `fib L D' z o`, within the opening's bad event (`badT`) weighted over both fibres. This is Theorems 1 and 5 conditioned on the answer:
Lemma 2's coupling `r ↦ r + ρ` with `V(D' − D + ρ) = 0` (the answer kept) carries the first fibre onto the second.

**`openSwap_of_static`**: `MasksInvisibleAt L good → StaticSwap … → OpenSwap … (GZ := Surj)`, and
**`cutSwap_of_static`**: C1 ≈ C2 within the bad events after the prefix in both hybrids (`badCont false`,
`badCont true`) plus `Pr[¬ Surj z]`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-! ### The opening of a table -/

/-- **One opening** of the table `t` on the commitment `c` with the committed levels of `w`: mumbai's prover, the
opened leaves programmed, `post`. -/
def openRun (rev : RevF L) {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) : StateT SimState ProbComp Bool := do
  let word := stackWordFast L.n logInvRate t
  let o ← proveClaimWith simPerm nonceFuel ⟨height L.n, word, w.levels.toArray⟩ t c claim
  programOpened word w.ys (revList L (rev w.levels.toArray (c, claim) o))
  liftSim (post st o)

/-- The opening's probability. -/
def openP (rev : RevF L) {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) : ℝ≥0∞ :=
  Pr{let b ← (openRun L rev post w st c claim t).run' s}[b = true]

/-- An unflagged claim: the hybrid's continuation is the opening of its table. -/
theorem hybCont_eq_open (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre)
    (r : Fin L.maskDim → K) (o : E) (st : σ) (c : Commitment) (claim : Claim)
    (hf : flagOf L good D (preOut L w r o (.inr (st, c, claim))) = false) :
    hybCont L fake good rev D post (preOut L w r o (.inr (st, c, claim))) =
      openRun L rev post w st c claim (hybTable L fake D r w.z c.ood claim) := by
  simp only [hybCont, hf, Bool.false_eq_true, ite_false]
  simp only [preOut, hybOpen, openRun, bind_assoc, pure_bind]

/-! ### The fibres moved by `fixMask` -/

/-- **The masks' answer map at `z` is onto `E`.** -/
def Surj (z : List E) : Prop := Function.Surjective fun ρ : Fin L.maskDim → K ↦ tableEval (L.maskOf ρ).toArray z

open Classical in
/-- `Surj` as a test. -/
def surjB (z : List E) : Bool := decide (Surj L z)

/-- **The masks are invisible at the good points.** -/
def MasksInvisibleAt (good : List E → Prop) : Prop :=
  ∀ pt (r : Fin L.maskDim → K), good pt → tableEval (L.maskOf r).toArray pt = 0

theorem ansOf_eq (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) :
    ansOf L D r z = tableEval (L.dataOf D).toArray z + tableEval (L.maskOf r).toArray z :=
  V5z.Solve.tableEval_add _ _ z

theorem maskEval_add (r ρ : Fin L.maskDim → K) (z : List E) :
    tableEval (L.maskOf (r + ρ)).toArray z = tableEval (L.maskOf r).toArray z + tableEval (L.maskOf ρ).toArray z := by
  rw [map_add]
  exact V5z.Solve.tableEval_add _ _ z

theorem maskEval_sub (r ρ : Fin L.maskDim → K) (z : List E) :
    tableEval (L.maskOf (r - ρ)).toArray z = tableEval (L.maskOf r).toArray z - tableEval (L.maskOf ρ).toArray z := by
  rw [eq_sub_iff_add_eq, ← maskEval_add, sub_add_cancel]

/-- The shift between the data's and the fake data's answers at `z`. -/
def shift0 (D D' : Fin L.dataDim → K) (z : List E) : Fin L.maskDim → K :=
  maskShift L z (tableEval (L.dataOf D).toArray z - tableEval (L.dataOf D').toArray z)

/-- **On the fibre, `fixMask` is one shift.** -/
theorem fixMask_eq_add (D D' : Fin L.dataDim → K) (z : List E) (o : E) (r : Fin L.maskDim → K)
    (hr : r ∈ fib L D z o) : fixMask L D' z o r = r + shift0 L D D' z := by
  have h := (Finset.mem_filter.1 hr).2
  rw [ansOf_eq] at h
  unfold fixMask shift0
  congr 2
  rw [show L.table D' r = L.dataOf D' + L.maskOf r from rfl, V5z.Solve.tableEval_add, ← h]
  ring

theorem shift0_spec (D D' : Fin L.dataDim → K) (z : List E) (hs : Surj L z) :
    tableEval (L.maskOf (shift0 L D D' z)).toArray z =
      tableEval (L.dataOf D).toArray z - tableEval (L.dataOf D').toArray z :=
  maskShift_spec L z _ (hs _)

theorem add_mem_fib (D D' : Fin L.dataDim → K) (z : List E) (o : E) (hs : Surj L z) (r : Fin L.maskDim → K)
    (hr : r ∈ fib L D z o) : r + shift0 L D D' z ∈ fib L D' z o := by
  have h := (Finset.mem_filter.1 hr).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [ansOf_eq] at h ⊢
  rw [maskEval_add, shift0_spec L D D' z hs, ← h]
  ring

theorem sub_mem_fib (D D' : Fin L.dataDim → K) (z : List E) (o : E) (hs : Surj L z) (r : Fin L.maskDim → K)
    (hr : r ∈ fib L D' z o) : r - shift0 L D D' z ∈ fib L D z o := by
  have h := (Finset.mem_filter.1 hr).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [ansOf_eq] at h ⊢
  rw [maskEval_sub, shift0_spec L D D' z hs, ← h]
  ring

/-- The masks' law is uniform. -/
theorem μm_const (r r' : Fin L.maskDim → K) : μm L r = μm L r' := by
  unfold μm maskDist
  rw [show simulateQ PcsQuotient.EndToEnd.coinsOf (sampleWords L.maskDim) = wordsDist L.maskDim from rfl,
    V5z.MaskUniform.prEvent_wordsDist, V5z.MaskUniform.prEvent_wordsDist]

/-- **A function's sum over the fibre, moved by the shift**, is its sum over the other data's fibre. -/
theorem sum_fib_shift (D D' : Fin L.dataDim → K) (z : List E) (o : E) (hs : Surj L z)
    (G : (Fin L.maskDim → K) → ℝ≥0∞) :
    ∑ r ∈ fib L D z o, μm L r * G (r + shift0 L D D' z) = ∑ r ∈ fib L D' z o, μm L r * G r := by
  refine Finset.sum_nbij' (· + shift0 L D D' z) (· - shift0 L D D' z) (fun r hr ↦ add_mem_fib L D D' z o hs r hr)
    (fun r hr ↦ sub_mem_fib L D D' z o hs r hr) (fun r _ ↦ add_sub_cancel_right r _)
    (fun r _ ↦ sub_add_cancel r _) fun r _ ↦ ?_
  rw [μm_const L r (r + shift0 L D D' z)]

/-! ### The static swap and `OpenSwap` -/

/-- **A bad event of one opening** of the table `t` (on the commitment `c`, the claim, with the committed levels of
`w`, from the state given at the run): its probability. -/
def badP {σ : Type} (badT : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool) (w : SimPre)
    (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) : ℝ≥0∞ :=
  Pr{let b ← (badT w st c claim t).run' s}[b = true]

/-- **The static swap on fibres** (Theorems 1 and 5 conditioned on the answer): at every commitment whose point has
`Surj`, every answer `o`, every good claim on that commitment whose value is the data's at its point, and every
state, one opening of the data's tables on `fib L D z o` and of the fake data's on `fib L D' z o`
(`D' = fakeData L pt v`) are within the bad event's weight on both fibres. -/
def StaticSwap (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (badT : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool) : Prop :=
  ∀ (w : SimPre) (o : E) (st : σ) (c : Commitment) (claim : Claim) (s : SimState), Surj L w.z →
    c = ⟨w.root, o⟩ → good claim.point → claim.point.length ≤ L.n →
    claim.value = tableEval (L.dataOf D).toArray claim.point →
    let D' := fakeData L claim.point claim.value
    let B := ∑ r ∈ fib L D w.z o, μm L r * badP badT w st c claim s (L.table D r).toArray +
      ∑ r ∈ fib L D' w.z o, μm L r * badP badT w st c claim s (L.table D' r).toArray
    (∑ r ∈ fib L D w.z o, μm L r * openP L rev post w st c claim s (L.table D r).toArray ≤
        ∑ r ∈ fib L D' w.z o, μm L r * openP L rev post w st c claim s (L.table D' r).toArray + B) ∧
      (∑ r ∈ fib L D' w.z o, μm L r * openP L rev post w st c claim s (L.table D' r).toArray ≤
        ∑ r ∈ fib L D w.z o, μm L r * openP L rev post w st c claim s (L.table D r).toArray + B)

/-- **The bad event after the prefix**, in the hybrid `fake`: at a claim the cut keeps, the bad event of its
opening (of the hybrid's table). -/
def badCont (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (badT : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool) (x : PreOut L σ) :
    StateT SimState ProbComp Bool :=
  if flagOf L good D x = true then pure false
  else
    match x.2.1.1, x.2.2 with
    | .sim _ ys levels z, .inr (st, c, claim) =>
      badT ⟨ys, levels, x.2.1.2.root, z⟩ st c claim (hybTable L fake D x.1 z c.ood claim)
    | _, _ => pure false

/-- At a good point the cut reads the data's value only. -/
theorem flagOf_eq (good : List E → Prop) (hvis : MasksInvisibleAt L good) {σ : Type} (D : Fin L.dataDim → K)
    (w : SimPre) (r : Fin L.maskDim → K) (o : E) (st : σ) (c : Commitment) (claim : Claim)
    (hc : c = ⟨w.root, o⟩) (hg : good claim.point) (hl : claim.point.length ≤ L.n) :
    flagOf L good D (preOut L w r o (.inr (st, c, claim))) =
      decide (claim.value ≠ tableEval (L.dataOf D).toArray claim.point) := by
  classical
  have hv : tableEval (L.table D r).toArray claim.point = tableEval (L.dataOf D).toArray claim.point := by
    rw [show L.table D r = L.dataOf D + L.maskOf r from rfl, V5z.Solve.tableEval_add, hvis _ r hg, add_zero]
  simp only [flagOf, preOut, BadOne, BadOpen, hv, hc, ne_eq, not_true_eq_false, false_or, hg, or_false]
  rw [Bool.eq_iff_iff]
  simp [hl]

/-- The hybrid's sums on the data's fibre, moved to the fake data's for `fake = true`. -/
theorem fibSum_hyb (good : List E → Prop) (hvis : MasksInvisibleAt L good) {σ : Type} (D : Fin L.dataDim → K)
    (w : SimPre) (o : E) (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (hs : Surj L w.z)
    (hc : c = ⟨w.root, o⟩) (hg : good claim.point) (hl : claim.point.length ≤ L.n)
    (hv : claim.value = tableEval (L.dataOf D).toArray claim.point)
    (k : Bool → PreOut L σ → StateT SimState ProbComp Bool) (G : Array K → ℝ≥0∞)
    (hk : ∀ fake r, flagOf L good D (preOut L w r o (.inr (st, c, claim))) = false →
      Pr{let b ← (k fake (preOut L w r o (.inr (st, c, claim)))).run' s}[b = true] =
        G (hybTable L fake D r w.z c.ood claim)) :
    fibSum L (k false) D w o (.inr (st, c, claim)) s = ∑ r ∈ fib L D w.z o, μm L r * G (L.table D r).toArray ∧
    fibSum L (k true) D w o (.inr (st, c, claim)) s = ∑ r ∈ fib L (fakeData L claim.point claim.value) w.z o,
      μm L r * G (L.table (fakeData L claim.point claim.value) r).toArray := by
  have hf : ∀ r, flagOf L good D (preOut L w r o (.inr (st, c, claim))) = false := fun r ↦ by
    rw [flagOf_eq L good hvis D w r o st c claim hc hg hl]
    simpa using hv
  refine ⟨Finset.sum_congr rfl fun r _ ↦ by rw [hk false r (hf r)]; rfl, ?_⟩
  unfold fibSum
  rw [← sum_fib_shift L D (fakeData L claim.point claim.value) w.z o hs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hk true r (hf r), hybTable_true, hc]
  simp only
  rw [fixMask_eq_add L D _ w.z o r hr]

/-- **`OpenSwap` from the static swap**, the masks invisible at good points. -/
theorem openSwap_of_static (good : List E → Prop) (hvis : MasksInvisibleAt L good) (rev : RevF L) {σ : Type}
    (D : Fin L.dataDim → K) (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (badT : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool)
    (h : StaticSwap L good rev D post badT) :
    OpenSwap L good rev D post (badCont L false good D badT) (badCont L true good D badT) (surjB L) := by
  classical
  intro w o st c claim s hz hc hg hl
  have hs : Surj L w.z := by simpa [surjB] using hz
  by_cases hv : claim.value = tableEval (L.dataOf D).toArray claim.point
  · obtain ⟨e₀, e₁⟩ := fibSum_hyb L good hvis D w o st c claim s hs hc hg hl hv
      (fun fake ↦ hybCont L fake good rev D post) (openP L rev post w st c claim s)
      fun fake r hf ↦ by rw [hybCont_eq_open L fake good rev D post w r o st c claim hf]; rfl
    obtain ⟨b₀, b₁⟩ := fibSum_hyb L good hvis D w o st c claim s hs hc hg hl hv
      (fun fake ↦ badCont L fake good D badT) (badP badT w st c claim s)
      fun fake r hf ↦ by simp only [badCont, hf, Bool.false_eq_true, ite_false]; rfl
    rw [e₀, e₁, b₀, b₁]
    exact h w o st c claim s hs hc hg hl hv
  · have hf : ∀ r, flagOf L good D (preOut L w r o (.inr (st, c, claim))) = true := fun r ↦ by
      rw [flagOf_eq L good hvis D w r o st c claim hc hg hl]
      simpa using hv
    have e₀ : ∀ fake, fibSum L (hybCont L fake good rev D post) D w o (.inr (st, c, claim)) s = 0 := by
      intro fake
      unfold fibSum
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [hybCont, hf r]
    rw [e₀, e₀]
    exact ⟨zero_le, zero_le⟩

/-- **C1 ≈ C2 from the static swap on fibres**: within the two hybrids' bad events after the prefix plus the
probability that the commitment's point is not `Surj`. -/
theorem cutSwap_of_static (good : List E → Prop) (hvis : MasksInvisibleAt L good) (rev : RevF L) {σ : Type}
    (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (badT : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool)
    (h : StaticSwap L good rev D post badT) (E₀ : Edges) :
    Within (adaptHyb L false good rev D mid post E₀) (adaptHyb L true good rev D mid post E₀)
      (Pr{let b ← (preOne L true D mid >>= badCont L false good D badT).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne L true D mid >>= badCont L true good D badT).run' (E₀, [])}[b = true] +
        Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[surjB L ws.1.z = false]) :=
  cutSwap_of_openSwap L good rev D mid post _ _ (surjB L)
    (openSwap_of_static L good hvis rev D post badT h) E₀

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwap_of_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_of_static
