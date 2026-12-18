-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): `LeafSwap` (`ZK5End.AdaptCutAll`) split at the prover: every
-- leaf programmed before the prover against after it (`ProverSwap`), then every leaf against the opened ones before
-- `post` (`PostSwap`).
import ZK5End.AdaptCutAll

/-!
# `LeafSwap` split at the prover: `leafSwap_of`

Between `allRun` (every leaf programmed, then mumbai's prover, then `post`) and `openRun` (the prover, then the
opened leaves programmed, then `post`) sits **`midRun`**: the prover, then every leaf programmed, then `post`.

* **`ProverSwap L post ε₁`**: `allRun` against `midRun`: the prover's calls with every leaf programmed against none
  (the state after it is the same: every leaf programmed behind the prover's edges). A call of the prover reaches a
  leaf's chain only by a first-block guess or a chain answer guessed (`LeafProgOpen` with no leaf opened).
* **`PostSwap L rev post ε₂`**: `midRun` against `openRun`: `post` with every leaf programmed against the opened ones
  only, after the opening (`LeafProgOpen.close_all_open` with the opened leaves, the mask and the chain answers
  disintegrated over the opening's view).

**`leafSwap_of`**: `ProverSwap L post ε₁ → PostSwap L good rev post ε₂ → LeafSwap L good rev post (ε₁ + ε₂)`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout) {σ : Type}

/-- **One opening with every leaf programmed after the prover**: mumbai's prover with the committed levels, every
leaf's chain programmed, `post`. -/
def midRun (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) : StateT SimState ProbComp Bool := do
  let word := stackWordFast L.n logInvRate t
  let o ← proveClaimWith simPerm nonceFuel ⟨height L.n, word, w.levels.toArray⟩ t c claim
  programLeaves (2 ^ height L.n) word w.ys
  liftSim (post st o)

/-- Its probability. -/
def midP (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (s : SimState) (t : Array K) : ℝ≥0∞ :=
  Pr{let b ← (midRun L post w st c claim t).run' s}[b = true]

/-- **A quantity averaged** over the chain answers with digests `d` and the masks of the fibre `fib L D' z o`. -/
def avgFib (D' : Fin L.dataDim → K) (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E)
    (f : SimPre → Array K → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ys, ysW (2 ^ height L.n) d ys * ∑ m ∈ fib L D' q.2.2 o, μm L m * f (mkPre ys q) (L.table D' m).toArray

/-- The mass of the average's weights. -/
def massFib (D' : Fin L.dataDim → K) (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) :
    ℝ≥0∞ :=
  (∑' ys, ysW (2 ^ height L.n) d ys) * ∑ m ∈ fib L D' q.2.2 o, μm L m

/-- **The prover with every leaf programmed against none**, averaged: `allRun` and `midRun` within `ε₁`. -/
def ProverSwap (good : List E → Prop) (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (ε₁ : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) (st : σ)
    (claim : Claim) (s : SimState), Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    avgFib L D' d q o (fun w t ↦ allP L post w st ⟨q.2.1, o⟩ claim s t) ≤
        avgFib L D' d q o (fun w t ↦ midP L post w st ⟨q.2.1, o⟩ claim s t) + ε₁ * massFib L D' d q o ∧
      avgFib L D' d q o (fun w t ↦ midP L post w st ⟨q.2.1, o⟩ claim s t) ≤
        avgFib L D' d q o (fun w t ↦ allP L post w st ⟨q.2.1, o⟩ claim s t) + ε₁ * massFib L D' d q o

/-- **`post` with every leaf programmed against the opened ones**, averaged: `midRun` and `openRun` within
`ε₂`. -/
def PostSwap (good : List E → Prop) (rev : RevF L)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ε₂ : ℝ≥0∞) : Prop :=
  ∀ (D' : Fin L.dataDim → K) (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) (st : σ)
    (claim : Claim) (s : SimState), Surj L q.2.2 → good claim.point → claim.point.length ≤ L.n →
    avgFib L D' d q o (fun w t ↦ openP L rev post w st ⟨q.2.1, o⟩ claim s t) ≤
        avgFib L D' d q o (fun w t ↦ midP L post w st ⟨q.2.1, o⟩ claim s t) + ε₂ * massFib L D' d q o ∧
      avgFib L D' d q o (fun w t ↦ midP L post w st ⟨q.2.1, o⟩ claim s t) ≤
        avgFib L D' d q o (fun w t ↦ openP L rev post w st ⟨q.2.1, o⟩ claim s t) + ε₂ * massFib L D' d q o

theorem tri3 {o m a x y : ℝ≥0∞} (h1 : o ≤ m + y) (h2 : m ≤ a + x) : o ≤ a + (y + x) :=
  h1.trans (by
    calc m + y ≤ (a + x) + y := by gcongr
      _ = a + (y + x) := by ring)

theorem tri3' {o m a x y : ℝ≥0∞} (h1 : o ≤ m + y) (h2 : m ≤ a + x) : o ≤ a + (x + y) :=
  (tri3 h1 h2).trans (le_of_eq (by rw [add_comm y x]))

/-- **`LeafSwap` from the two swaps.** -/
theorem leafSwap_of (good : List E → Prop) (rev : RevF L)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : ProverSwap L good post ε₁) (h₂ : PostSwap L good rev post ε₂) :
    LeafSwap L good rev post (ε₁ + ε₂) := by
  intro D' d q o st claim s hs hg hl
  obtain ⟨a₁, a₂⟩ := h₁ D' d q o st claim s hs hg hl
  obtain ⟨b₁, b₂⟩ := h₂ D' d q o st claim s hs hg hl
  have e : (ε₁ + ε₂) * (∑' ys, ysW (2 ^ height L.n) d ys) * ∑ m ∈ fib L D' q.2.2 o, μm L m =
      ε₂ * massFib L D' d q o + ε₁ * massFib L D' d q o := by
    unfold massFib
    ring
  rw [e]
  simp only [avgFib] at a₁ a₂ b₁ b₂
  exact ⟨tri3 b₁ a₂, tri3' a₁ b₂⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.leafSwap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.leafSwap_of
