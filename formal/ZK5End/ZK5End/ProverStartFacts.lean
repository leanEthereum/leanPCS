-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`): the WHIR-internal facts `RestCostT` and `RestIdealT` (`ZK5End.ProverIdeal`) rest
-- on, stated. leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) honest prover: `Statement/Prover/Whir.lean`'s
-- `foldPairsW`, `stackTableA`; `Statement/Prover/Ntt.lean`'s `levelWordFast`; `Statement/Prover/Run.lean`'s
-- `findNonceM`, `powStepM`.
import ZK5End.ProverStartGlue

/-!
# The facts left for `RestCostT` and `RestIdealT`, stated

Statements only: none is assumed by a theorem here. In the ideal rest (`idealRest`) the sponge's answers are
independent uniform states, so the folding challenges are independent uniform elements of `E`, independent of the
table. What is left:

* **`FirstMsgUniform`** (the first tracked call `x*`, the duplexing of `[(c₀, 1), (c₂, 1)]` after `λ`): over the fake
  table's mask, `c₀ = firstC0 28 z pt λ t` takes any value with probability at most `|E|⁻¹`, for every `λ`
  (`rank_firstMsg_hyb_T` on the fibre, with the mask uniform on it).
* **`PowRepeatNoEdge`**: the proof-of-work step repeated after a successful search adds no edge (its calls are the
  search's last ones, recorded).
* **`FoldRowSZ`**: a committed row of a later level, as a function of the folding challenges, has its first input
  `start` either constant or on a given state with probability at most `m · 2^64 / |E|` (Schwartz–Zippel: its first
  five scalars are multilinear in the `m` challenges; two limbs of the sixth leave a fibre of `2^64`).
* **`FoldRowConstFibre εc`**: on the fake table's mask, a row constant in the challenges has its `start` in a given
  list of states (`dom(s)`, the leaves' first inputs) with probability at most `εc` per row and state.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile (Sponge)
open PcsQuotient PcsQuotient5 V5zCore
open MerkleHide.KeccakLeaf (keccakChain)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-- **The first message is unpredictable** over the fake table's mask, for every `λ`. -/
def FirstMsgUniform : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (lam v : E), GT2 th.2.2 → goodT clT.point →
    Pr{let r ← wordsDist tLayout.maskDim}[firstC0 28 th.2.2 clT.point lam (tabT th cT clT r) = v] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹

/-- **The proof-of-work step after a successful search adds no edge**, from any state the run reaches after the
search (its new edges on fresh inputs). -/
def PowRepeatNoEdge : Prop :=
  ∀ (bits fuel : ℕ) (sp : Sponge) (s : SimState) (n : E) (s₂ : SimState),
    bits ≠ 0 → (some n, s₂) ∈ support ((findNonceM simPerm bits sp fuel).run s) →
    ∀ (l : Edges) (s₃ : SimState), s₃.1 = l ++ s₂.1 → s₃.2 = s₂.2 →
      (∀ e ∈ l, forwardLookup (s₂.1 ++ s₂.2) e.1 = none) →
      ∀ z ∈ support ((powStepM simPerm sp n).run s₃), z.2 = s₃

/-- **The stack folded at the challenges `α`**, first challenge first (`foldRoundsA`, `tailRoundsA`). -/
def foldedT (t : Array K) (α : List E) : Array E :=
  α.foldl (fun g a ↦ foldPairsW a g) (stackTableA tLayout.n t)

/-- **Row `j` of a later level's committed word** (`levelWordFast κ k R`) on the stack folded at `α`. -/
def rowAt (κ k R : ℕ) (t : Array K) (α : List E) (j : ℕ) : List K :=
  levelWordFast κ k R (foldedT t α) j

/-- `m` independent uniform elements of `E`. -/
def challengesDist (m : ℕ) : ProbComp (List E) :=
  (List.range m).mapM fun _ ↦ PcsQuotient.EndToEnd.eDist

/-- **A later level's row is constant in the challenges or rarely on a given state.** -/
def FoldRowSZ : Prop :=
  ∀ (m κ k R : ℕ) (t : Array K) (j : ℕ) (x : KeccakState),
    (∀ α α' : List E, α.length = m → α'.length = m →
      keccakChain.start (rowAt κ k R t α j) = keccakChain.start (rowAt κ k R t α' j)) ∨
    Pr{let α ← challengesDist m}[keccakChain.start (rowAt κ k R t α j) = x] ≤
      (m : ℝ≥0∞) * (2 ^ 64 * (Fintype.card E : ℝ≥0∞)⁻¹)

/-- **A row constant in the challenges** has its first input in a list `X` fixed before the table with probability
at most `|X| · 2^(κ+R) · εc` over the fake table's mask. -/
def FoldRowConstFibre (εc : ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (m κ k R : ℕ) (X : List KeccakState), GT2 th.2.2 →
    goodT clT.point →
    Pr{let r ← wordsDist tLayout.maskDim}[∃ j < 2 ^ (κ + R),
      (∀ α α' : List E, α.length = m → α'.length = m →
        keccakChain.start (rowAt κ k R (tabT th cT clT r) α j) =
          keccakChain.start (rowAt κ k R (tabT th cT clT r) α' j)) ∧
      keccakChain.start (rowAt κ k R (tabT th cT clT r) (List.replicate m 0) j) ∈ X] ≤
      X.length * (2 ^ (κ + R) : ℕ) * εc

end

end V5z.StepWT.GlueW
