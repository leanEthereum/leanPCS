-- New here: membership's specification through a monad morphism, after leanVM's `LeanPcs.Natural`.
module

public import Membership.Completeness.Claims
public import LeanVM.Pcs.Natural
public import Common.MonadMorphism

/-!
# Membership's prover and verifier through a monad morphism

The specification's prover (`proveCellsWith`), verifier (`reduceWith`, `verifyWith`, `verifyFrameAt`), chain
(`Chain.initWith`, `Chain.sampleWith`), index commitment and frame hashes (`pcsStatementWith`) are written over a
permutation `π` (and coins `draw`) in any monad. A monad morphism `φ` commutes with each: the function over `π`,
mapped by `φ`, is the function over `φ ∘ π` (and `φ ∘ draw`). Two uses: `φ = pure` from `Id` (a run whose permutation
is a function), and the model's interpretation at a function (`Bridge.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with a map. -/
theorem map_natural' {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x :=
  HashSig.OverPermutation.map_natural φ hpure hbind f x

/-- A monad morphism commutes with a loop over a list. -/
theorem forIn_natural {α β : Type} (f : α → β → m (ForInStep β)) :
    ∀ (l : List α) (b : β), φ (forIn l b f) = forIn l b fun a b ↦ φ (f a b)
  | [], b => by simp only [List.forIn_nil, hpure]
  | a :: l, b => by
    simp only [List.forIn_cons, hbind]
    refine bind_congr fun r ↦ ?_
    cases r with
    | done b' => exact hpure _
    | yield b' => exact forIn_natural f l b'

/-- **Keccak-256 as bytes.** -/
theorem keccak256With_natural' (d : Bytes) :
    φ (Spec.keccak256With π d) = Spec.keccak256With (fun x ↦ φ (π x)) d := by
  simp only [Spec.keccak256With, map_natural' φ hpure hbind,
    LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind]

/-- **The chain's start.** -/
theorem initWith_natural (label : Bytes) :
    φ (Chain.initWith π label) = Chain.initWith (fun x ↦ φ (π x)) label := by
  simp only [Chain.initWith, hbind, hpure, LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind]

/-- **A challenge.** -/
theorem sampleWith_natural (chain : Chain) :
    φ (chain.sampleWith π) = chain.sampleWith (fun x ↦ φ (π x)) := by
  simp only [Chain.sampleWith, hbind, hpure, LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind]

/-- **The reduction.** -/
theorem reduceWith_natural (index : LeanPcs.Commitment) (statement : Statement) (stream : List E)
    (logRows : ℕ) :
    φ (reduceWith π index statement stream logRows) =
      reduceWith (fun x ↦ φ (π x)) index statement stream logRows := by
  unfold reduceWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, map_natural' φ hpure hbind, initWith_natural φ hpure hbind, sampleWith_natural φ hpure hbind]))

/-- **The verifier.** -/
theorem verifyWith_natural (index : LeanPcs.Commitment) (statement : Statement) (stream : List E)
    (logRows : ℕ) :
    φ (verifyWith π index statement stream logRows) =
      verifyWith (fun x ↦ φ (π x)) index statement stream logRows := by
  unfold verifyWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, map_natural' φ hpure hbind, initWith_natural φ hpure hbind, sampleWith_natural φ hpure hbind, reduceWith_natural φ hpure hbind]))

/-- **The PIOP contract's function.** -/
theorem verifyFrameAt_natural (index : LeanPcs.Commitment) (logRows : ℕ) (input : Bytes) :
    φ (verifyFrameAt π index logRows input) = verifyFrameAt (fun x ↦ φ (π x)) index logRows input := by
  unfold verifyFrameAt
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, map_natural' φ hpure hbind, initWith_natural φ hpure hbind, sampleWith_natural φ hpure hbind, verifyWith_natural φ hpure hbind]))

/-- **`K320`.** -/
theorem k320With_natural (x : Bytes) : φ (Frame.k320With π x) = Frame.k320With (fun y ↦ φ (π y)) x := by
  simp only [Frame.k320With, hbind, hpure, keccak256With_natural' φ hpure hbind]

/-- **`pcs_statement`.** -/
theorem pcsStatementWith_natural (claims : List Bytes) :
    φ (Frame.pcsStatementWith π claims) = Frame.pcsStatementWith (fun y ↦ φ (π y)) claims := by
  simp only [Frame.pcsStatementWith, Frame.statementOfHashesWith, Frame.claimHashWith, Frame.h40With, hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind, k320With_natural φ hpure hbind]
  rfl

/-- **leanPCS's verifier on bytes.** -/
theorem verifyBytesWith_natural (logInvRate : ℕ) (bytes proof : Bytes) :
    φ (LeanPcs.verifyBytesWith π logInvRate bytes proof) =
      LeanPcs.verifyBytesWith (fun y ↦ φ (π y)) logInvRate bytes proof := by
  unfold LeanPcs.verifyBytesWith
  split
  · exact hpure _
  · exact LeanPcs.Natural.verifyWith_natural φ hpure hbind π _ _ _ _

/-- **What the block proves.** -/
theorem blockProvesWith_natural (pcsStatementOf : List Bytes → m Bytes) (statement : Bytes)
    (openings : List (Bytes × Bytes)) :
    φ (Frame.blockProvesWith π pcsStatementOf statement openings) =
      Frame.blockProvesWith (fun y ↦ φ (π y)) (fun c ↦ φ (pcsStatementOf c)) statement openings := by
  simp only [Frame.blockProvesWith, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
    verifyBytesWith_natural φ hpure hbind]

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
        LeanPcs.Natural.prove_natural φ hpure hbind, map_natural' φ hpure hbind]))

end Membership.Completeness

end
