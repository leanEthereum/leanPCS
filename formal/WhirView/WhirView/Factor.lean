-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G).
import WhirView.Opening

/-!
# The factorization, as a function

`proveClaimWith_congr` in the form the plan states (`WhirView.honestOpening_factor`): there is one function `G` such
that every opening (with its path) is `G` of the tree's root, the tree's openings, and the table's **lane data**:
the round polynomials `P₀ … P₅` as functions of `λ` and the challenges so far, and `f₁` as a function of the six
lane challenges (`laneData`). Nothing else of the table enters. The path-local form (`proveClaimWith_congr`,
`proveClaimWith_congr_view`, `proveClaimWith_hybrid`) is the one the coupling uses.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

/-- **A table's lane data**: `P_i` after the challenges `α` (`|α| < 6`; `0` otherwise) at the batching challenge
`λ`, and `f₁` at the first six of `α`. -/
def laneData (F : KeccakState → KeccakState) (c : Commitment) (claim : Claim) (a : Array K) :
    (E → List E → E × E) × (List E → Array E) :=
  (fun lam α ↦ if α.length < 6 then laneMsg α (weight₀A F c claim lam) (stack₀A claim.point.length a) else 0,
    fun α ↦ foldsW (α.take 6) (stack₀A claim.point.length a))

/-- Two tables with the same lane data and two trees with the same root and openings give the same opening and
path. -/
theorem proveClaimWith_congr_laneData (F : KeccakState → KeccakState) (fuel : ℕ) (t₁ t₂ : Tree) (a₁ a₂ : Array K)
    (c : Commitment) (claim : Claim) (hadm : Whir.Admissible claim.point.length logInvRate)
    (hroot : t₁.root = t₂.root) (hop : t₁.opening = t₂.opening) (hd : laneData F c claim a₁ = laneData F c claim a₂) :
    proveClaimWith (m := Id) F fuel t₁ a₁ c claim = proveClaimWith (m := Id) F fuel t₂ a₂ c claim ∧
      openTrace F fuel t₁ a₁ c claim = openTrace F fuel t₂ a₂ c claim := by
  simp only [laneData, Prod.mk.injEq] at hd
  obtain ⟨hr, hf⟩ := hd
  have hm : ∀ lam (α : List E), α.length < 6 →
      laneMsg α (weight₀A F c claim lam) (stack₀A claim.point.length a₁) =
        laneMsg α (weight₀A F c claim lam) (stack₀A claim.point.length a₂) := by
    intro lam α hα
    simpa [hα] using congrFun (congrFun hr lam) α
  refine proveClaimWith_congr F fuel t₁ t₂ a₁ a₂ c claim hadm hroot (hm _ _ (by simp)) ⟨fun i hi ↦ ?_, ?_⟩
    (fun ps _ ↦ by rw [hop])
  · rcases Nat.lt_or_ge (i + 1) 6 with h | h
    · exact hm _ _ (by simp; omega)
    · have h6 : i + 1 = 6 := by omega
      have := congrFun hf (openAlpha (openTrace F fuel t₁ a₁ c claim))
      simp only [laneMsg, h6] at this ⊢
      rw [this]
  · simpa using congrFun hf (openAlpha (openTrace F fuel t₁ a₁ c claim))

open Classical in
/-- **The factorization** (`F` a function, `n` admissible): one function `G` gives every opening and its path from
the tree's root, the tree's openings and the table's lane data. -/
theorem proveClaimWith_factor (F : KeccakState → KeccakState) (fuel : ℕ) (c : Commitment) (claim : Claim)
    (hadm : Whir.Admissible claim.point.length logInvRate) :
    ∃ G : Digest → (ℕ → Opening) → (E → List E → E × E) × (List E → Array E) → Option Compile.Proof × List TEv,
      ∀ (tree : Tree) (a : Array K),
        (proveClaimWith (m := Id) F fuel tree a c claim, openTrace F fuel tree a c claim) =
          G tree.root tree.opening (laneData F c claim a) := by
  refine ⟨fun r o d ↦ if h : ∃ x : Tree × Array K, x.1.root = r ∧ x.1.opening = o ∧ laneData F c claim x.2 = d
    then (proveClaimWith (m := Id) F fuel h.choose.1 h.choose.2 c claim,
      openTrace F fuel h.choose.1 h.choose.2 c claim) else (none, []), fun tree a ↦ ?_⟩
  have h : ∃ x : Tree × Array K, x.1.root = tree.root ∧ x.1.opening = tree.opening ∧
      laneData F c claim x.2 = laneData F c claim a := ⟨(tree, a), rfl, rfl, rfl⟩
  simp only [h, dite_true]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := proveClaimWith_congr_laneData F fuel _ _ _ _ c claim hadm h1.symm h2.symm h3.symm
  rw [e1, e2]

end WhirView
