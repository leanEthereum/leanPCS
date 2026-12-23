-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). The opening is the Statement's `proveClaimWith`
-- (`formal/Statement/PcsQuotient/Prover.lean`), which runs leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0)
-- `openingFast` with the PCS weight table (`pcsOpeningScript`) against `verifyStackedOpening`; it uses mumbai's
-- `exists_ladder` (`LeanVM/Protocol/Whir/Complete/Opening.lean`) and `verifyWhir_eq_target`
-- (`LeanVM/Protocol/Verifier/WhirTarget.lean`).
import WhirView.Lane
import PcsQuotient.Prover
import LeanVM.Protocol.Whir.Complete.Opening

/-!
# What one opening reads of its table and its tree

`proveClaimWith F fuel tree table c claim` (the Statement's real PCS opening, `F` a function) reads the table only
through **level 0's lane rounds** `P₀ … P₅` and **`f₁`**, the stack table folded at the six lane challenges, at the
challenges its own run draws, and the tree only through **its root** and **its openings** (rows and Merkle paths)
at the positions its own run opens: two openings that agree there are the same proof, with the same path
(`proveClaimWith_congr`). Everything else (`P₆`, level 1's commitment and every later move, the grinding nonces,
the final table) is computed from `f₁`, the weights and the sponge.

* `openSponge`, `openProgram`, `openTrace`: the opening's sponge after the root, its verifier program, its path.
* `openLam`, `openAlpha`: the batching challenge and the six lane challenges of the path.
* `weight₀A`, `stack₀A`: the starting weight table (`pcsWeightTable`) and stack table (`stackTableA`), as arrays.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

variable (F : KeccakState → KeccakState) (fuel : ℕ)

/-- The out-of-domain point of a commitment of `n` variables (`oodPointWith`, `F` a function). -/
def oodPoint (n : ℕ) (c : Commitment) : List E := oodPointWith (m := Id) F n c.root

/-- **The opening's sponge** once the root's two halves are absorbed (`proveClaimWith`). -/
def openSponge (root : Digest) (c : Commitment) (claim : Claim) : Sponge :=
  let sp := pcsSpongeWith (m := Id) F c claim
  let sp := absorb (m := Id) F sp (digestScalars root).1 dsObserve
  absorb (m := Id) F sp (digestScalars root).2 dsObserve

/-- **The opening's verifier program** (`proveClaimWith`): the two stack claims at the out-of-domain point. -/
def openProgram (c : Commitment) (claim : Claim) : Prog Unit :=
  verifyStackedOpening claim.point.length logInvRate (pcsStackClaims (oodPoint F claim.point.length c) c claim)

/-- **The opening's script** (`proveClaimWith`): `pcsOpeningScript` on the table. -/
def openScript (table : Array K) (c : Commitment) (claim : Claim) : Script Unit :=
  pcsOpeningScript claim.point.length table (oodPoint F claim.point.length c) c claim

/-- **The path of one opening** (`F` a function): its challenges and opened positions. -/
def openTrace (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) : List TEv :=
  traceRun F fuel (openProgram F c claim) (some (openScript F table c claim)) (openSponge F tree.root c claim) [tree]

/-- `proveClaimWith` over a function `F`, as the run of `openScript`. -/
theorem proveClaimWith_eq (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith (m := Id) F fuel tree table c claim =
      (runFrom (m := Id) F fuel (openProgram F c claim) (some (openScript F table c claim))
        (openSponge F tree.root c claim) [tree]).map
        fun t ↦ ⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: t.1, t.2⟩ := rfl

/-- The batching challenge `λ` of a path: its first challenge. -/
def openLam (τ : List TEv) : E := (chals τ).headD 0

/-- The lane challenges of a path: the challenges after `λ` (the first six are level 0's lane challenges). -/
def openAlpha (τ : List TEv) : List E := (chals τ).drop 1

/-- **The starting weight table** of the opening at `λ` (`pcsWeightTable`: `eq(z, ·) + λ eq(point, ·)` in WHIR's
variable order). -/
def weight₀A (c : Commitment) (claim : Claim) (lam : E) : Array E :=
  pcsWeightTable claim.point.length (oodPoint F claim.point.length c) claim.point lam

/-- **The starting stack table** (`stackTableA`, WHIR's variable order). -/
def stack₀A (n : ℕ) (table : Array K) : Array E := stackTableA n table

/-- **One opening is a function of the lane rounds, `f₁`, the root and the opened leaves.** Two tables `a₁`, `a₂`
and two trees `t₁`, `t₂` (the same commitment and claim, `n` admissible): if the trees have the same root, the
round polynomials `P₀ … P₅` and `f₁` agree at the challenges of the path of `(t₁, a₁)`, and the trees open to the
same leaves and paths at the positions that path opens in the tree, then the two openings are the same proof and
have the same path. -/
theorem proveClaimWith_congr (t₁ t₂ : Tree) (a₁ a₂ : Array K) (c : Commitment) (claim : Claim)
    (hadm : Whir.Admissible claim.point.length logInvRate) (hroot : t₁.root = t₂.root)
    (h₀ : laneMsg [] (weight₀A F c claim (openLam (openTrace F fuel t₁ a₁ c claim)))
        (stack₀A claim.point.length a₁) =
      laneMsg [] (weight₀A F c claim (openLam (openTrace F fuel t₁ a₁ c claim))) (stack₀A claim.point.length a₂))
    (hlane : LaneOK (weight₀A F c claim (openLam (openTrace F fuel t₁ a₁ c claim)))
      (stack₀A claim.point.length a₁) (stack₀A claim.point.length a₂) 6 (openAlpha (openTrace F fuel t₁ a₁ c claim)))
    (htree : ∀ ps ∈ queriesAt 0 (openTrace F fuel t₁ a₁ c claim), ps.map t₁.opening = ps.map t₂.opening) :
    proveClaimWith (m := Id) F fuel t₁ a₁ c claim = proveClaimWith (m := Id) F fuel t₂ a₂ c claim ∧
      openTrace F fuel t₁ a₁ c claim = openTrace F fuel t₂ a₂ c claim := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  suffices h : CorrRun F fuel (openProgram F c claim) (some (openScript F a₁ c claim))
      (some (openScript F a₂ c claim)) (openSponge F t₁.root c claim) [t₁] [t₂] by
    refine ⟨?_, ?_⟩
    · rw [proveClaimWith_eq, proveClaimWith_eq, runFrom_corrRun F fuel _ _ _ _ _ _ h, hroot]
    · unfold openTrace
      rw [traceRun_corrRun F fuel _ _ _ _ _ _ h, hroot]
  unfold openTrace openLam openAlpha weight₀A stack₀A at *
  generalize openSponge F t₁.root c claim = sp at *
  simp only [openProgram, openScript, verifyStackedOpening, verifyWhir_eq_target, verifyWhirT, pcsOpeningScript,
    hc, Verifier.liftOption, sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.sampleChallenge,
    Prog.bind_eq, Prog.pure_eq, Prog.bind, whirLevelsT, levelsA, roundA_eq, Script.bind_eq, Script.pure_eq,
    Script.sampleE, Script.bind] at h₀ hlane htree ⊢
  simp only [traceRun, chals_chal, queriesAt_chal, Script.afterSample, Script.msgOf, Script.afterSend, CorrRun,
    List.headD_cons, List.drop_succ_cons, List.drop_zero] at h₀ hlane htree ⊢
  simp only [laneMsg, foldsW_nil, Prod.mk.injEq] at h₀
  rw [← h₀.1, ← h₀.2]
  exact ⟨rfl, rfl, corrRun_lane F fuel _ _ t₁ t₂ [] _ _ _ _ _ _ _ _ hlane htree⟩

end WhirView
