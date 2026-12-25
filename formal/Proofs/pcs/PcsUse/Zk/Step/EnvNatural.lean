module

public import PcsUse.Zk.Step.EnvLift

/-!
# The Merkle-lazy prover through a monad morphism

New here. `lazyCommit` and `lazyProve` are written over the game's calls (`LazyOps`) in any monad.
A monad morphism `φ` that maps the calls of `ops₁` to those of `ops₂` (`hash`, `perm`, `lift`,
`program`, `note`) maps the commitment and the opening over `ops₁` to those over `ops₂`
(`lazyCommit_natural`, `lazyProve_natural`; the moves' run under `StateT`, `interp_run_natural`,
`driveLazy_natural`). At `toE` (a computation of the game read as an environment's), `lazyOps`
goes to `envOps` (`toE_lazyCommit`, `toE_lazyProve`): a Merkle-lazy commitment or opening run with
the game's calls in an environment is the game's, read as an environment's.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: the layout instances, `[LawfulMonad _]`, the `h…` hypotheses).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow)
open LeanPcs.Prover
open LeanPcs.Natural (oodPointWith_natural claimSeedWith_natural arrayMapM_natural absorb_natural
  squeeze_natural absorbNonce_natural findNonceBelow_natural)
open OracleComp OracleSpec

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (ops₁ : LazyOps m) (ops₂ : LazyOps n)
  (hhash : (fun x ↦ φ (ops₁.hash x)) = ops₂.hash) (hperm : (fun x ↦ φ (ops₁.perm x)) = ops₂.perm)
  (hlift : ∀ {α : Type} (c : Rpm.Comp α), φ (ops₁.lift c) = ops₂.lift c)
  (hprogram : ∀ data digest, φ (ops₁.program data digest) = ops₂.program data digest)
  (hnote : ∀ leaves, φ (ops₁.note leaves) = ops₂.note leaves)

include hpure hbind

/-- A monad morphism commutes with `forM` over a list. -/
theorem forM_natural {α : Type} (f : α → m PUnit) :
    ∀ l : List α, φ (l.forM f) = l.forM fun a ↦ φ (f a)
  | [] => hpure _
  | a :: l => (hbind (f a) fun _ ↦ l.forM f).trans (bind_congr fun _ ↦ forM_natural f l)

/-- **A monad morphism commutes with a free computation's run under `StateT`**, if it does with
the answer to each query from each state. -/
theorem interp_run_natural {Q : Type} {A : Q → Type} {σ α : Type}
    (h₁ : (q : Q) → StateT σ m (A q)) (h₂ : (q : Q) → StateT σ n (A q))
    (hh : ∀ q s, φ ((h₁ q).run s) = (h₂ q).run s) :
    ∀ (c : Rpm.Free Q A α) (s : σ), φ ((c.interp h₁).run s) = (c.interp h₂).run s
  | .pure a, s => by
    simp only [Rpm.Free.interp, StateT.run_pure, hpure]
  | .query q k, s => by
    simp only [Rpm.Free.interp, StateT.run_bind, hbind, hh q s]
    exact bind_congr fun r ↦ interp_run_natural h₁ h₂ hh (k r.1) r.2

include hhash hperm hlift hprogram hnote

/-- A monad morphism commutes with a planted tree's levels. -/
theorem plantLevels_natural (height : Nat) :
    φ (plantLevels ops₁ height) = plantLevels ops₂ height := by
  simp only [plantLevels, hbind, hpure, arrayMapM_natural φ hpure hbind, hlift,
    LeanPcs.Prover.levelsH_natural φ hpure hbind, hhash]

/-- **A monad morphism commutes with the Merkle-lazy commitment.** -/
theorem lazyCommit_natural {k : Nat} (pick : Pick k) (logInvRate : Nat) :
    ∀ masks : List (Vector K (2 ^ (k + 2))),
      φ (lazyCommit ops₁ pick logInvRate masks) = lazyCommit ops₂ pick logInvRate masks
  | [] => hpure _
  | masks :: rest => by
    simp only [lazyCommit]
    split
    · exact hpure _
    · split
      · simp only [hbind, hnote, plantLevels_natural φ hpure hbind ops₁ ops₂ hhash hperm hlift
          hprogram hnote, oodPointWith_natural φ hpure hbind, hperm]
        refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
        split
        · exact hpure _
        · exact lazyCommit_natural pick logInvRate rest
      · exact hpure _

/-- **A monad morphism commutes with a move of the Merkle-lazy run**, from every state. -/
theorem driveLazy_natural (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type}
    (q : Move Word) (d : LazyDriver A) :
    φ ((driveLazy ops₁ fuel fallback q).run d) = (driveLazy ops₂ fuel fallback q).run d := by
  cases q with
  | send x =>
    simp only [driveLazy, StateT.run]
    split
    · simp only [hbind, hpure, absorb_natural φ hpure hbind, hperm]
    · exact hpure _
  | sample =>
    simp only [driveLazy, StateT.run]
    split
    · simp only [hbind, hpure, squeeze_natural φ hpure hbind, hperm]
    · exact hpure _
  | grind =>
    simp only [driveLazy, StateT.run]
    split
    · simp only [hbind, findNonceBelow_natural φ hpure hbind, hperm]
      refine bind_congr fun r ↦ ?_
      split
      · exact hpure _
      · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, hperm]
    · exact hpure _
  | commit word =>
    simp only [driveLazy, StateT.run]
    split
    · simp only [hbind, hpure, LeanPcs.Prover.buildTreeH_natural φ hpure hbind, hhash,
        absorb_natural φ hpure hbind, hperm]
    · exact hpure _
  | query =>
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact hpure _
      · exact hpure _
    · exact hpure _
  | rows opened =>
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact hpure _
      · split
        · simp only [hbind, hpure, forM_natural φ hpure hbind, hprogram]
        · simp only [hpure]
    · exact hpure _

/-- **A monad morphism commutes with the Merkle-lazy opening.** -/
theorem lazyProve_natural {k : Nat} (pick : Pick k) (logInvRate : Nat)
    (committed : LazyCommitted k) (p : Vector E k) (value : E) :
    φ (lazyProve ops₁ pick logInvRate committed p value) =
      lazyProve ops₂ pick logInvRate committed p value := by
  simp only [lazyProve]
  split
  · exact hpure _
  · split
    · simp only [hbind, oodPointWith_natural φ hpure hbind, claimSeedWith_natural φ hpure hbind,
        hperm]
      refine bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
      rw [interp_run_natural φ hpure hbind _ _
        (driveLazy_natural φ hpure hbind ops₁ ops₂ hhash hperm hlift hprogram hnote _ _)]
      refine bind_congr fun r ↦ ?_
      split
      · simp only [hbind, LeanPcs.verifyFoldsH_natural φ hpure hbind, hhash, hperm]
        refine bind_congr fun r ↦ ?_
        split <;> exact hpure _
      · exact hpure _
    · exact hpure _

end Natural

/-! ## The game's calls in an environment -/

variable [ZkLayoutFacts]

theorem toE_pure {α : Type} (a : α) : toE (pure a : OracleComp LSpec α) = pure a := by
  simp [toE]

/-- `toE` commutes with `bind`. -/
theorem toE_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    toE (x >>= f) = toE x >>= fun a ↦ toE (f a) := by
  simp [toE]

/-- **A Merkle-lazy commitment run with the game's calls in an environment** is the game's, read
as an environment's. -/
theorem toE_lazyCommit {k : Nat} (pick : Pick k) (logInvRate : Nat)
    (masks : List (Vector K (2 ^ (k + 2)))) :
    toE (lazyCommit lazyOps pick logInvRate masks) = lazyCommit envOps pick logInvRate masks :=
  lazyCommit_natural (fun x ↦ toE x) toE_pure toE_bind lazyOps envOps
    (funext toE_lazyOps_hash) (funext toE_lazyOps_perm) toE_lazyOps_lift toE_lazyOps_program
    toE_lazyOps_note pick logInvRate masks

/-- **A Merkle-lazy opening run with the game's calls in an environment** is the game's, read as
an environment's. -/
theorem toE_lazyProve {k : Nat} (pick : Pick k) (logInvRate : Nat) (committed : LazyCommitted k)
    (p : Vector E k) (value : E) :
    toE (lazyProve lazyOps pick logInvRate committed p value) =
      lazyProve envOps pick logInvRate committed p value :=
  lazyProve_natural (fun x ↦ toE x) toE_pure toE_bind lazyOps envOps
    (funext toE_lazyOps_hash) (funext toE_lazyOps_perm) toE_lazyOps_lift toE_lazyOps_program
    toE_lazyOps_note pick logInvRate committed p value

/-- info: 'LeanPcs.Zk.Masked.toE_lazyCommit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toE_lazyCommit

/-- info: 'LeanPcs.Zk.Masked.toE_lazyProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toE_lazyProve

end LeanPcs.Zk.Masked

end
