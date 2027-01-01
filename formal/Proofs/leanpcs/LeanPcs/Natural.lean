module

public import LeanPcs.Verifier
public import Spec.Chain
public import Common.MonadMorphism
public import LeanPcs.Protocol.WithHash

/-!
# leanPCS through a monad morphism

The specification's verifier and honest prover are written over a permutation `π` in any monad.
A monad morphism `φ` commutes with each of them: the function over `π`, mapped by `φ`, is the
function over `φ ∘ π`.
-/

@[expose] public section

namespace LeanPcs.Natural

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol Common LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Prover (findNonceBelow)

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

/-! ## The stock sponge and search -/

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a duplexing. -/
theorem duplex_natural (sp : Sponge) :
    φ (duplex π sp) = duplex (fun x ↦ φ (π x)) sp := by
  simp only [duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with an absorption. -/
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb π sp x t) = absorb (fun x ↦ φ (π x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a squeeze. -/
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze π sp) = squeeze (fun x ↦ φ (π x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the absorption of a nonce. -/
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce π sp x) = absorbNonce (fun x ↦ φ (π x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a nonce search. -/
theorem searchM_natural (bits : Nat) (sp : Sponge) : ∀ (start count : Nat),
    φ (LeanVM.Prover.searchM π bits sp start count) =
      LeanVM.Prover.searchM (fun x ↦ φ (π x)) bits sp start count
  | _, 0 => hpure _
  | start, count + 1 => by
    simp only [LeanVM.Prover.searchM, hbind, absorbNonce_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact searchM_natural bits sp (start + 1) count

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a proof-of-work search. -/
theorem findNonceBelow_natural (bits : Nat) (sp : Sponge) (fuel : Nat) :
    φ (findNonceBelow π bits sp fuel) = findNonceBelow (fun x ↦ φ (π x)) bits sp
      fuel :=
  searchM_natural φ hpure hbind π bits sp 0 fuel

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the specification's proof-of-work search. -/
theorem findNonceM_natural (bits : Nat) (sp : Sponge) :
    φ (LeanVM.Prover.findNonceM π bits sp) =
      LeanVM.Prover.findNonceM (fun x ↦ φ (π x)) bits sp :=
  findNonceBelow_natural φ hpure hbind π bits sp LeanVM.Prover.grindTries

/-- A monad morphism commutes with `Array.mapM`. -/
theorem arrayMapM_natural {α β : Type} (f : α → m β) (arr : Array α) :
    φ (arr.mapM f) = arr.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

/-! ## The hash -/

omit [LawfulMonad m] [LawfulMonad n] hpure in
/-- A monad morphism commutes with the absorption of `data` into a SHAKE256 state. -/
theorem shakeAbsorbWith_natural : ∀ (count : Nat) (state : KeccakState) (data : Bytes),
    φ (shakeAbsorbWith π count state data) = shakeAbsorbWith (fun x ↦ φ (π x)) count state data
  | 0, state, data => rfl
  | count + 1, state, data => by
    simp only [shakeAbsorbWith, hbind]
    exact bind_congr fun s ↦ shakeAbsorbWith_natural count s _

omit [LawfulMonad m] [LawfulMonad n] hpure in
/-- A monad morphism commutes with the absorption of `data` into the sponge of a domain byte (`Spec.Chain`). -/
theorem spongeAbsorbWith_natural (d : UInt8) : ∀ (count : Nat) (state : KeccakState) (data : Bytes),
    φ (Spec.Chain.spongeAbsorbWith π d count state data) =
      Spec.Chain.spongeAbsorbWith (fun x ↦ φ (π x)) d count state data
  | 0, state, data => rfl
  | count + 1, state, data => by
    simp only [Spec.Chain.spongeAbsorbWith, hbind]
    exact bind_congr fun s ↦ spongeAbsorbWith_natural d count s _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with SHAKE256-320. -/
theorem shake256_320With_natural (data : Bytes) :
    φ (shake256_320With π data) = shake256_320With (fun x ↦ φ (π x)) data := by
  simp only [shake256_320With, hbind, hpure, shakeAbsorbWith_natural φ hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the hash of a leaf. -/
theorem hashLeafWith_natural (leaf : List K) :
    φ (hashLeafWith π leaf) = hashLeafWith (fun x ↦ φ (π x)) leaf :=
  shake256_320With_natural φ hpure hbind π _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the hash of a node. -/
theorem hashPairWith_natural (left right : Digest320) :
    φ (hashPairWith π left right) = hashPairWith (fun x ↦ φ (π x)) left right :=
  shake256_320With_natural φ hpure hbind π _

/-! ## The verifier -/

/-- A monad morphism commutes with the climb of an opening's nodes. -/
theorem climbLevels_natural : ∀ (height : Nat) (nodes : List (Nat × Digest320)) (bytes : Bytes),
    φ (Spec.LeanPcs.climbLevels π height nodes bytes) = Spec.LeanPcs.climbLevels (fun x ↦ φ (π x)) height nodes bytes
  | 0, nodes, bytes => by simp only [Spec.LeanPcs.climbLevels, hpure]
  | height + 1, nodes, bytes => by
    simp only [Spec.LeanPcs.climbLevels]
    split
    · exact hpure _
    · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
        hashPairWith_natural φ hpure hbind, climbLevels_natural height]
      refine bind_congr fun _ ↦ bind_congr fun r ↦ ?_
      split <;> exact hpure _

/-- A monad morphism commutes with the opening of a commitment. -/
theorem openWith_natural (root : Digest320) (height width : Nat) (positions : List Nat)
    (bytes : Bytes) :
    φ (Spec.LeanPcs.openWith π root height width positions bytes) =
      Spec.LeanPcs.openWith (fun x ↦ φ (π x)) root height width positions bytes := by
  unfold Spec.LeanPcs.openWith
  dsimp only
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      hashLeafWith_natural φ hpure hbind, climbLevels_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

/-- A monad morphism commutes with the verifier's run. -/
theorem run_natural {A : Type} (P : VerifierProgram A) : ∀ s : LeanPcsState,
    φ (Spec.LeanPcs.run π P s) = Spec.LeanPcs.run (fun x ↦ φ (π x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [Spec.LeanPcs.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [Spec.LeanPcs.run, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [Spec.LeanPcs.run]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width k ih =>
    intro s
    simp only [Spec.LeanPcs.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps k ih =>
    intro s
    simp only [Spec.LeanPcs.run]
    split
    · simp only [hbind, openWith_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the sponge's seed of an opening. -/
theorem claimSeedWith_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (Spec.LeanPcs.claimSeedWith π shape commitment claim) =
      Spec.LeanPcs.claimSeedWith (fun x ↦ φ (π x)) shape commitment claim := by
  simp only [Spec.LeanPcs.claimSeedWith, hbind, shake256_320With_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with upstream's seed of an opening. -/
theorem claimSeedWith_claim_natural (claim : Claim) :
    φ (_root_.LeanPcs.claimSeedWith π claim) = _root_.LeanPcs.claimSeedWith (fun x ↦ φ (π x)) claim := by
  simp only [_root_.LeanPcs.claimSeedWith, hbind, shake256_320With_natural φ hpure hbind]

/-- A monad morphism commutes with upstream's verifier. -/
theorem verifyReadWith_natural (claim : Claim) (proof : Proof) :
    φ (verifyReadWith π claim proof) = verifyReadWith (fun x ↦ φ (π x)) claim proof := by
  unfold verifyReadWith
  dsimp only
  split
  · simp only [hbind, claimSeedWith_claim_natural φ hpure hbind, run_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

/-- A monad morphism commutes with the fold challenges of level `0` of an opening. -/
theorem firstFolds_natural (claim : Claim) (proof : Proof) :
    φ (Prover.Zk.firstFolds π claim proof) = Prover.Zk.firstFolds (fun x ↦ φ (π x)) claim proof := by
  unfold Prover.Zk.firstFolds
  split
  · simp only [hbind, hpure, claimSeedWith_claim_natural φ hpure hbind, run_natural φ hpure hbind]
  · exact hpure _

/-- A monad morphism commutes with whether an opening is good. -/
theorem goodOpening_natural (claim : Claim) (proof : Proof) :
    φ (Prover.Zk.goodOpening π claim proof) = Prover.Zk.goodOpening (fun x ↦ φ (π x)) claim proof := by
  unfold Prover.Zk.goodOpening
  simp only [hbind, verifyReadWith_natural φ hpure hbind]
  refine bind_congr fun r ↦ ?_
  split
  · simp only [hbind, firstFolds_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

/-- A monad morphism commutes with the fold challenges of an opening. -/
theorem verifyFoldsWith_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyFoldsWith π shape commitment claim proof) =
      verifyFoldsWith (fun x ↦ φ (π x)) shape commitment claim proof := by
  unfold verifyFoldsWith
  split
  · simp only [hbind, claimSeedWith_natural φ hpure hbind, run_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

/-- A monad morphism commutes with the verifier of an opening. -/
theorem verifyWith_natural (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    φ (Spec.LeanPcs.verifyWith π shape commitment claim proof) =
      Spec.LeanPcs.verifyWith (fun x ↦ φ (π x)) shape commitment claim proof := by
  simp only [Spec.LeanPcs.verifyWith, hbind, hpure, verifyFoldsWith_natural φ hpure hbind]

/-! ## The prover -/

/-- A monad morphism commutes with the levels of a Merkle tree. -/
theorem levelsM_natural : ∀ (k : Nat) (level : Array Digest320),
    φ (Prover.levelsM π k level) = Prover.levelsM (fun x ↦ φ (π x)) k level
  | 0, level => hpure _
  | k + 1, level => by
    simp only [Prover.levelsM, hbind, hpure, arrayMapM_natural φ hpure hbind,
      hashPairWith_natural φ hpure hbind, levelsM_natural k]

/-- A monad morphism commutes with the building of a Merkle tree. -/
theorem buildTreeM_natural (height : Nat) (word : Word) :
    φ (Prover.buildTreeM π height word) = Prover.buildTreeM (fun x ↦ φ (π x)) height word := by
  simp only [Prover.buildTreeM, hbind, hpure, arrayMapM_natural φ hpure hbind,
    hashLeafWith_natural φ hpure hbind, levelsM_natural φ hpure hbind]

/-- A monad morphism commutes with the prover's run. -/
theorem runFrom_natural {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (LeanVM.Prover.Script B)) (sp : Sponge) (cs : List Prover.Tree),
      φ (Prover.runFrom π P S sp cs) =
        Prover.runFrom (fun x ↦ φ (π x)) P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [Prover.runFrom, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [Prover.runFrom, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [Prover.runFrom, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w k ih =>
    intro S sp cs
    simp only [Prover.runFrom, hbind, buildTreeM_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [Prover.runFrom]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- **A monad morphism commutes with the commitment.** -/
theorem commit_natural (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    φ (Prover.commit π shape words) = Prover.commit (fun x ↦ φ (π x)) shape words := by
  unfold Prover.commit
  split
  · simp only [hbind, hpure, buildTreeM_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with the opening.** -/
theorem prove_natural {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) :
    φ (Prover.prove π committed point) =
      Prover.prove (fun x ↦ φ (π x)) committed point := by
  unfold Prover.prove
  split
  · simp only [hbind, claimSeedWith_claim_natural φ hpure hbind, runFrom_natural φ hpure hbind]
  · exact hpure _

/-- A monad morphism commutes with the commitment in the zero-knowledge layout. -/
theorem zkCommit_natural {k : Nat} (data : Vector K (2 ^ k))
    (masks : Vector K (2 ^ (k + 2))) :
    φ (Prover.Zk.commit π data masks) =
      Prover.Zk.commit (fun x ↦ φ (π x)) data masks := by
  simp only [Prover.Zk.commit]
  split
  · simp only [hpure]
  · exact commit_natural φ hpure hbind _ _ _

/-- A monad morphism commutes with the opening in the zero-knowledge layout. -/
theorem zkProve_natural {k : Nat} (committed : Prover.Committed ⟨k + 2⟩)
    (p : Vector E k) :
    φ (Prover.Zk.prove π committed p) =
      Prover.Zk.prove (fun x ↦ φ (π x)) committed p := by
  simp only [Prover.Zk.prove]
  split
  · simp only [hpure]
  · simp only [hbind, prove_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · simp only [hbind, goodOpening_natural φ hpure hbind]
      exact bind_congr fun _ ↦ hpure _
    · exact hpure _

end LeanPcs.Natural

end
