-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Inst.Arith
public import Pi1.Sound.Code.Out
import Pi1.Sound.Inst.Cost
public import Pi1.Sound.Inst.Rounds
import Pi1.Sound.Link.Shapes
import Pi1.Basic

/-!
# π1-rec4's knowledge soundness from its identity model

**`knowledgeSoundness_of_pieces`**: `Security.Pi1.KnowledgeSoundness` of π1's extractor (`C1`'s words extracted under
the commitment the stream names, decoded by `decode`), given π1-rec4's PIOP's pieces at every deployment in scope
(`Pieces`: the identity model's bridges, its numbers fixed by the shape) and the chain theorem's sum over rounds at
most `2^936` at both reference shapes (a call's error, after the lists, at most `2^-152`). The code link
(`reduce_obsEq`, `outFacts`), the verifier's calls (`verifierCost`), the chain theorem, the first link
(`kvHolds_decode`), the PIOP and its last link, and the arithmetic (`arith_le`) are proved.
-/

@[expose] public section

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 Pi1.Sound.Code Pi1.Sound.Link Security.Pi1

theorem rounds_length_le : ∀ shape ∈ shapes, (rounds shape).length ≤ 64 := by
  intro shape hs
  rcases shape_cases hs with rfl | rfl
  · rw [rounds_eq _ _ batchVars_reference]; decide +kernel
  · rw [rounds_eq _ _ batchVars_bench8]; decide +kernel

/-- The rounds' error: the capacity-bad steps' term and the chain's, at the game's calls. -/
def errRounds (Q : ℕ) : ℚ :=
  capTerm (2 ^ 40 + Q + (2 ^ 8 + 2)) + (errChain (2 ^ 40 + Q + (2 ^ 8 + 2)) + errOod (2 ^ 40 + Q + (2 ^ 8 + 2)))

theorem herr_of (nums : Shape → Nums)
    (hcs : ∀ shape ∈ shapes,
      Chain.chainSum (listsOf shape) (countsOf' shape (nums shape)) (rounds shape).length ≤ 2 ^ 925) :
    ∀ shape ∈ shapes, ∀ Q, capTerm (2 ^ 40 + Q + (2 ^ 8 + 2)) + (Chain.chainBound (listsOf shape)
      (countsOf' shape (nums shape)) (rounds shape).length (2 ^ 40 + Q + (2 ^ 8 + 2)) +
        Chain.oodChainBound (rounds shape).length (rounds shape).length 171 32 (2 ^ 40 + Q + (2 ^ 8 + 2))) ≤
        errRounds Q := by
  intro shape hs Q
  unfold errRounds errOod
  have := chainBound_le (hcs shape hs) (rounds_length_le shape hs) (2 ^ 40 + Q + (2 ^ 8 + 2))
  have := Chain.oodChainBound_mono (L := 171) (L' := 171) (nmax := 32) (nmax' := 32) (rounds_length_le shape hs)
    (rounds_length_le shape hs) le_rfl le_rfl (2 ^ 40 + Q + (2 ^ 8 + 2))
  linarith

theorem harith_of : ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ Q < 2 ^ 157,
    pcsTerm (2 ^ 8 + 2) Q + setupTerm deployment Q + errRounds Q ≤ ksBound Q := by
  intro deployment hd Q _
  unfold errRounds
  exact arith_le hd Q

/-- **π1-rec4's knowledge soundness from its identity model.** -/
theorem knowledgeSoundness_of_pieces (nums : Shape → Nums)
    (pieces : ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
      Pieces deployment (nums deployment.shape))
    (hcs : ∀ shape ∈ shapes,
      Chain.chainSum (listsOf shape) (countsOf' shape (nums shape)) (rounds shape).length ≤ 2 ^ 925) :
    KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) :=
  knowledgeSoundness_of verifierCost decode
    (roundsBound_of_pieces verifierCost nums pieces (fun s _ ↦ outFacts s) (herr_of nums hcs)) harith_of

end Pi1.Sound.Inst

end
