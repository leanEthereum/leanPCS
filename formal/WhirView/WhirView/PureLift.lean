-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G). About leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) monadic
-- Keccak-256, sponge, Merkle trees and `runFrom` (`Statement/Keccak.lean`, `Statement/LeanVmVerifier.lean`,
-- `Statement/Prover/Run.lean`), and the Statement's `proveClaimWith`.
import WhirView.Opening

/-!
# A permutation answered purely: the opening is the `Id` one

Everything the opening computes over the permutation (`keccak256With`, the sponge's `absorb`, `squeeze`, the
Merkle tree `buildTreeM`, the nonce search, mumbai's `runFrom`, the Statement's `proveClaimWith`) is written in any
monad. Over a permutation answered by `pure` (an eagerly sampled permutation `F`, in any lawful monad), it is `pure`
of the same computation over `F` in `Id`, the one `proveClaimWith_congr` and its corollaries are about
(`proveClaimWith_pure`, `commitmentWith_pure`).
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → KeccakState)

theorem absorbWith_pure : ∀ (blocks : ℕ) (st : KeccakState) (data : List UInt8),
    absorbWith (m := m) (fun s ↦ pure (F s)) blocks st data = pure (absorbWith (m := Id) F blocks st data)
  | 0, _, _ => rfl
  | b + 1, st, data => by
    simp only [absorbWith, absorbBlockWith, pure_bind]
    exact absorbWith_pure b _ _

theorem keccak256With_pure (data : List UInt8) :
    keccak256With (m := m) (fun s ↦ pure (F s)) data = pure (keccak256With (m := Id) F data) := by
  simp only [keccak256With, absorbWith_pure, pure_bind]
  rfl

theorem duplex_pure (sp : Sponge) : duplex (m := m) (fun s ↦ pure (F s)) sp = pure (duplex (m := Id) F sp) := by
  simp only [duplex, pure_bind]
  rfl

theorem absorb_pure (sp : Sponge) (x : E) (tag : ℕ) :
    absorb (m := m) (fun s ↦ pure (F s)) sp x tag = pure (absorb (m := Id) F sp x tag) := by
  unfold Compile.absorb
  split_ifs <;> simp only [duplex_pure, pure_bind] <;> rfl

theorem squeeze_pure (sp : Sponge) : squeeze (m := m) (fun s ↦ pure (F s)) sp = pure (squeeze (m := Id) F sp) := by
  simp only [squeeze, duplex_pure, pure_bind]
  rfl

theorem leafDigestsM_pure (ht : ℕ) (word : Word) :
    leafDigestsM (m := m) (fun s ↦ pure (F s)) ht word = pure (leafDigestsM (m := Id) F ht word) := by
  simp only [leafDigestsM, keccak256With_pure, Array.mapM_pure]
  rfl

theorem parentsM_pure (level : Array Digest) (k : ℕ) :
    parentsM (m := m) (fun s ↦ pure (F s)) level k = pure (parentsM (m := Id) F level k) := by
  simp only [parentsM, keccak256With_pure, Array.mapM_pure]
  rfl

theorem levelsM_pure : ∀ (k : ℕ) (level : Array Digest),
    levelsM (m := m) (fun s ↦ pure (F s)) k level = pure (levelsM (m := Id) F k level)
  | 0, _ => rfl
  | k + 1, level => by
    simp only [levelsM, parentsM_pure, pure_bind, levelsM_pure k]
    rfl

theorem buildTreeM_pure (ht : ℕ) (word : Word) :
    buildTreeM (m := m) (fun s ↦ pure (F s)) ht word = pure (buildTreeM (m := Id) F ht word) := by
  simp only [buildTreeM, leafDigestsM_pure, levelsM_pure, pure_bind]
  rfl

theorem powStepM_pure (sp : Sponge) (n : E) :
    powStepM (m := m) (fun s ↦ pure (F s)) sp n = pure (powStepM (m := Id) F sp n) := by
  simp only [powStepM, absorb_pure, squeeze_pure, pure_bind]
  rfl

theorem searchM_pure (bits : ℕ) (sp : Sponge) : ∀ (n count : ℕ),
    searchM (m := m) (fun s ↦ pure (F s)) bits sp n count = pure (searchM (m := Id) F bits sp n count)
  | _, 0 => rfl
  | n, count + 1 => by
    simp only [searchM, powStepM_pure, pure_bind, id_bind]
    split_ifs
    · rfl
    · rw [searchM_pure bits sp (n + 1) count]

theorem findNonceM_pure (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    findNonceM (m := m) (fun s ↦ pure (F s)) bits sp fuel = pure (findNonceM (m := Id) F bits sp fuel) := by
  unfold findNonceM
  split_ifs
  · rfl
  · exact searchM_pure F bits sp 0 fuel

/-- **`runFrom` over a permutation answered purely** is `pure` of the `Id` run. -/
theorem runFrom_pure (fuel : ℕ) {γ β : Type} :
    ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      runFrom (m := m) (fun s ↦ pure (F s)) fuel P S sp cs = pure (runFrom (m := Id) F fuel P S sp cs) := by
  intro P
  induction P with
  | ret _ => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro S sp cs
    simp only [runFrom, absorb_pure, pure_bind, ih]
    rfl
  | sample k ih =>
    intro S sp cs
    simp only [runFrom, squeeze_pure, pure_bind, ih]
    rfl
  | grind bits k ih =>
    intro S sp cs
    simp only [runFrom, findNonceM_pure, pure_bind]
    cases h : findNonceM (m := Id) F bits sp fuel with
    | none => rfl
    | some n =>
      simp only [powStepM_pure, pure_bind, ih]
      rfl
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFrom, buildTreeM_pure, absorb_pure, pure_bind, ih]
    rfl
  | query i ps k ih =>
    intro S sp cs
    simp only [runFrom]
    cases cs[i]? with
    | none => rfl
    | some t =>
      simp only [ih, pure_bind]
      rfl

theorem pcsSpongeWith_pure (c : Commitment) (claim : Claim) :
    pcsSpongeWith (m := m) (fun s ↦ pure (F s)) c claim = pure (pcsSpongeWith (m := Id) F c claim) := by
  simp only [pcsSpongeWith, keccak256With_pure, pure_bind]
  rfl

theorem oodPointWith_pure (n : ℕ) (root : Digest) :
    oodPointWith (m := m) (fun s ↦ pure (F s)) n root = pure (oodPointWith (m := Id) F n root) := by
  simp only [oodPointWith, keccak256With_pure, pure_bind, List.mapM_pure]
  show _ = pure (Id.run (List.mapM _ _))
  rw [List.idRun_mapM]
  rfl

/-- **The opening over a permutation answered purely** is `pure` of the `Id` opening. -/
theorem proveClaimWith_pure (fuel : ℕ) (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith (m := m) (fun s ↦ pure (F s)) fuel tree table c claim =
      pure (proveClaimWith (m := Id) F fuel tree table c claim) := by
  simp only [proveClaimWith, pcsSpongeWith_pure, absorb_pure, oodPointWith_pure, runFrom_pure, pure_bind]
  rfl

/-- **The commitment over a permutation answered purely** is `pure` of the `Id` commitment. -/
theorem commitmentWith_pure (μ : ℕ) (table : Array K) :
    commitmentWith (m := m) (fun s ↦ pure (F s)) μ table = pure (commitmentWith (m := Id) F μ table) := by
  simp only [commitmentWith, commitWith, buildTreeM_pure, oodPointWith_pure, pure_bind]
  rfl

end WhirView
