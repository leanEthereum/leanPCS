-- New here: membership's specification through a monad morphism, after leanVM's `LeanPcs.Natural`.
module

public import Membership.Completeness.Claims
public import LeanPcs.Natural
public import Common.MonadMorphism
public import PcsUse.Honest

/-!
# Membership's prover and verifier through a monad morphism

The specification's prover (`proveCellsWith`), verifier (`reduceWith`, `verifyWith`, `verifyFrameAt`), chain
(`Chain.initWith`, `Chain.sampleWith`, `Chain.sampleTwoWith`), index commitment and frame hashes (`pcsStatementWith`)
are written over a permutation `π` (and coins `draw`) in any monad. A monad morphism `φ` commutes with each: the
function over `π`, mapped by `φ`, is the function over `φ ∘ π` (and `φ ∘ draw`). Two uses: `φ = pure` from `Id` (a run
whose permutation is a function), and the model's interpretation at a function (`PcsUse.Honest.bridge`).
-/

@[expose] public section

namespace Membership.Completeness

open PcsUse.Honest

open LeanVM.Protocol.KeccakHash
open LeanPcs hiding Statement
open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters Spec Spec.Membership LeanPcs.Field

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

/-- **The chain's start.** -/
theorem initWith_natural (label : Bytes) :
    φ (Chain.initWith π label) = Chain.initWith (fun x ↦ φ (π x)) label := by
  simp only [Chain.initWith, hbind, hpure, PcsUse.chainStateWith_natural φ hpure hbind]

/-- **A challenge.** -/
theorem sampleWith_natural (chain : Chain) :
    φ (chain.sampleWith π) = chain.sampleWith (fun x ↦ φ (π x)) := by
  simp only [Chain.sampleWith, hbind, hpure, PcsUse.chainStateWith_natural φ hpure hbind]

/-- **Two challenges of one step.** -/
theorem sampleTwoWith_natural (chain : Chain) :
    φ (chain.sampleTwoWith π) = chain.sampleTwoWith (fun x ↦ φ (π x)) := by
  simp only [Chain.sampleTwoWith, hbind, hpure, PcsUse.chainRateWith_natural φ hpure hbind]

-- The loop's alternatives run on every goal; on some goals one of them changes nothing.
set_option linter.unusedTactic false in
/-- **The reduction.** -/
theorem reduceWith_natural (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E)
    (logRows : ℕ) :
    φ (reduceWith π index statement stream logRows) =
      reduceWith (fun x ↦ φ (π x)) index statement stream logRows := by
  unfold reduceWith reduceBy
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, initWith_natural φ hpure hbind, sampleWith_natural φ hpure hbind,
        sampleTwoWith_natural φ hpure hbind]))

/-- **The verifier.** -/
theorem verifyWith_natural (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E)
    (logRows : ℕ) :
    φ (verifyWith π index statement stream logRows) =
      verifyWith (fun x ↦ φ (π x)) index statement stream logRows := by
  unfold verifyWith verifyBy
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, reduceWith_natural φ hpure hbind]))

/-- **`h40`.** -/
theorem h40With_natural (tag x : Bytes) : φ (LeanPcs.h40With π tag x) = LeanPcs.h40With (fun y ↦ φ (π y)) tag x := by
  simp only [PcsUse.h40With_eq_map, HashSig.OverPermutation.map_natural φ hpure hbind,
    LeanPcs.Natural.shake256_320With_natural φ hpure hbind]

/-- **`pcs_statement`.** -/
theorem pcsStatementWith_natural (claims : List Bytes) :
    φ (Frame.pcsStatementWith π claims) = Frame.pcsStatementWith (fun y ↦ φ (π y)) claims := by
  simp only [Frame.pcsStatementWith, Frame.statementOfHashesWith, Frame.claimHashWith, hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind, h40With_natural φ hpure hbind]
  rfl

/-- **The index's commitment.** -/
theorem commitWith_natural (index : Index) :
    φ (index.commitWith π) = index.commitWith (fun y ↦ φ (π y)) :=
  LeanPcs.Natural.commit_natural φ hpure hbind π _ _

/-- **The honest prover.** -/
theorem proveCellsWith_natural (draw : UInt64 → ℕ → m (List K)) (index : Index) (statement : Statement)
    (cells : Array K) :
    φ (proveCellsWith π draw index statement cells) =
      proveCellsWith (fun y ↦ φ (π y)) (fun s c ↦ φ (draw s c)) index statement cells := by
  unfold proveCellsWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, commitWith_natural φ hpure hbind, forIn_natural φ hpure hbind,
        LeanPcs.Natural.commit_natural φ hpure hbind, initWith_natural φ hpure hbind,
        sampleWith_natural φ hpure hbind, verifyWith_natural φ hpure hbind,
        LeanPcs.Natural.prove_natural φ hpure hbind]))

end Membership.Completeness

end
