module

public import Pi1.Proof.HonestGameNatural
public import Pi1.Proof.HonestGameCost

/-!
# π1's honest prover at Keccak-f[1600]

With Keccak-f[1600] as a value for its chain and the random permutation for leanPCS, the honest prover calls the
permutation forward only (**`forward`**, by `proveWith_natural` at `embed`) and at most `9 · 2^30` times (**`cost`**).
Its chain is then a value (`seedWith_keccak`, `writeRound_keccak`, `writeRounds_keccak`, `claimsOf_keccak`), so its
calls are those of three commitments and three openings of stacks of at most `32` variables.
-/

@[expose] public section

namespace Pi1.Proof.Game

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.Honest
open Pi1.Proof.FiatShamir Security
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security.Pi1
open Spec.Transcript (KeccakChannel)
open Spec.VerifierCircuit (Circuit)
open PcsUse.Honest (FComp embed fwdF embed_pure embed_bind embed_fwdF liftId liftId_pure liftId_bind)
open PcsUse.Chain (cost_bind cost_mono cost_pure)

section Natural

variable {M N : Type → Type} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N]
  (φ : ∀ {α : Type}, M α → N α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : M α) (f : α → M β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind

/-- **The honest prover commutes with `φ`**, π1's verifier its chain program at the setup of the root. -/
theorem proveWith_natural (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) (fs π : KeccakState → M KeccakState) (iv : Bytes) (root : Root)
    (i : Input) (u : Bytes)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s) :
    φ (proveWith c bytecode shape wit fs π iv root i u) =
      proveWith c bytecode shape wit (fun x ↦ φ (fs x)) (fun x ↦ φ (π x)) iv root i u := by
  unfold proveWith
  rcases hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · exact hpure _
  rcases wit i u with _ | w
  · exact hpure _
  dsimp only
  rw [hbind, streamWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨stream, first, second⟩
  · exact hpure _
  dsimp only
  rw [hbind, LeanPcs.Natural.commit_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | fixed
  · exact hpure _
  dsimp only
  rw [hbind, claimsOf_natural φ hpure hbind fs (hv s hs)]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, l⟩⟩⟩⟩⟩ <;> try exact hpure _
  dsimp only
  rw [hbind, openingWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o1
  · exact hpure _
  dsimp only
  rw [hbind, openingWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o2
  · exact hpure _
  dsimp only
  rw [hbind, openingWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | o3 <;> exact hpure _

end Natural

/-- Keccak-f[1600] as a value, read in `Rpm.Comp`. -/
theorem keccak_eq : (Spec.Frame.keccakPermutation : KeccakState → Rpm.Comp KeccakState) =
    fun x ↦ liftId (m := Rpm.Comp) (permOf keccakF1600 x) := rfl

theorem seedWith_keccak (iv publicInput : Bytes) :
    seedWith Spec.Frame.keccakPermutation iv publicInput =
      liftId (m := Rpm.Comp) (seedWith (permOf keccakF1600) iv publicInput) :=
  (seedWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf keccakF1600) iv publicInput).symm

theorem writeRound_keccak (root : Bytes) (values : List E) (d : Draw) (ch : KeccakChannel) :
    writeRound Spec.Frame.keccakPermutation root values d ch =
      liftId (m := Rpm.Comp) (writeRound (permOf keccakF1600) root values d ch) :=
  (writeRound_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf keccakF1600) root values d ch).symm

theorem writeRounds_keccak (L : ChainLayout) (msg : Done → List E) (n : ℕ) (done : Done) (ch : KeccakChannel) :
    writeRounds Spec.Frame.keccakPermutation L msg n done ch =
      liftId (m := Rpm.Comp) (writeRounds (permOf keccakF1600) L msg n done ch) :=
  (writeRounds_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf keccakF1600) L msg n done ch).symm

theorem claimsOf_keccak {s : Setup} (hv : VerifierProg s) (iv publicInput stream : Bytes) :
    claimsOf Spec.Frame.keccakPermutation s.layout iv publicInput stream =
      liftId (m := Rpm.Comp) (claimsOf (permOf keccakF1600) s.layout iv publicInput stream) :=
  (claimsOf_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf keccakF1600) hv iv publicInput
    stream).symm

/-- A stack's commitment at the random permutation. -/
theorem commit_cost {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) {g : ℕ} (h3 : g < 3)
    (w : Vector K (2 ^ (stackShape s.layout g).n)) :
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (stackShape s.layout g) w).QueryCostAtMost
      Rpm.permutationCallCost (5 * 2 ^ 27) :=
  cost_mono (PcsUse.commit_cost' _ w) (commit_le (hsz.valid g h3) (hg.stackVars g h3))

/-- A stack's opening at the random permutation. -/
theorem openingWith_cost {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) {g : ℕ}
    (h3 : g < 3) (com : Spec.LeanPcs.Prover.Committed (stackShape s.layout g)) (point : List E) :
    (openingWith Rpm.queryPermutation com point).QueryCostAtMost Rpm.permutationCallCost (19 * 2 ^ 27) := by
  unfold openingWith
  rw [← Nat.add_zero (19 * 2 ^ 27)]
  refine cost_bind (cost_mono (PcsUse.prove_cost' (hsz.valid g h3) com _)
    (open_le (hsz.valid g h3) (hg.stackVars g h3))) fun o ↦ ?_
  rcases o with _ | proof <;> exact cost_pure _ _

/-- The front at Keccak-f[1600] makes the calls of `C1`'s commitment. -/
theorem frontWith_cost {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) (c : Circuit)
    (w : Array UInt64) (iv publicInput : Bytes) :
    (frontWith Rpm.queryPermutation Spec.Frame.keccakPermutation s c w iv publicInput).QueryCostAtMost
      Rpm.permutationCallCost (5 * 2 ^ 27) := by
  unfold frontWith
  simp only [seedWith_keccak, writeRound_keccak, liftId, pure_bind]
  rw [← Nat.add_zero (5 * 2 ^ 27)]
  refine cost_bind (commit_cost hsz hg (by decide) _) fun o ↦ ?_
  rcases o with _ | first <;> exact cost_pure _ _

/-- **The stream at Keccak-f[1600]** makes the calls of `C1`'s and `C2`'s commitments. -/
theorem streamWith_cost {s : Setup} {shape : Bytes} (hsz : SizesFit s shape) (hg : GameSizes s) (c : Circuit)
    (w : Array UInt64) (iv publicInput : Bytes) :
    (streamWith Rpm.queryPermutation Spec.Frame.keccakPermutation s c w iv publicInput).QueryCostAtMost
      Rpm.permutationCallCost (5 * 2 ^ 27 + 5 * 2 ^ 27) := by
  unfold streamWith
  refine cost_bind (frontWith_cost hsz hg c w iv publicInput) fun o ↦ ?_
  rcases o with _ | ⟨first, front, ch⟩
  · exact cost_pure _ _
  dsimp only
  simp only [writeRound_keccak, writeRounds_keccak, liftId, pure_bind]
  rw [← Nat.add_zero (5 * 2 ^ 27)]
  refine cost_bind (commit_cost hsz hg (by decide) _) fun o ↦ ?_
  rcases o with _ | second <;> exact cost_pure _ _

/-- **The honest prover at Keccak-f[1600]** makes the calls of three commitments and three openings. -/
theorem proveWith_cost {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
    (wit : Input → Bytes → Option (Array UInt64)) (iv : Bytes) (root : Root) (i : Input) (u : Bytes)
    (hv : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s → VerifierProg s)
    (hsizes : ∀ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape ∧ GameSizes s) :
    (proveWith c bytecode shape wit Spec.Frame.keccakPermutation Rpm.queryPermutation iv root i u).QueryCostAtMost
      Rpm.permutationCallCost (9 * 2 ^ 30) := by
  unfold proveWith
  rcases hs : Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with _ | s
  · exact cost_pure _ _
  rcases wit i u with _ | w
  · exact cost_pure _ _
  obtain ⟨hsz, hg⟩ := hsizes s hs
  dsimp only
  refine cost_mono (cost_bind (b := 5 * 2 ^ 27 + 3 * (19 * 2 ^ 27)) (streamWith_cost hsz hg c w iv i.toList)
    fun o ↦ ?_) (by norm_num)
  rcases o with _ | ⟨stream, first, second⟩
  · exact cost_pure _ _
  dsimp only
  refine cost_bind (commit_cost hsz hg (by decide) _) fun o ↦ ?_
  rcases o with _ | fixed
  · exact cost_pure _ _
  dsimp only
  simp only [claimsOf_keccak (hv s hs), liftId, pure_bind]
  split
  · refine cost_mono (cost_bind (b := 19 * 2 ^ 27 + (19 * 2 ^ 27 + 0))
      (openingWith_cost hsz hg (by decide) first _) fun o ↦ ?_) (by norm_num)
    rcases o with _ | o1
    · exact cost_pure _ _
    dsimp only
    refine cost_bind (openingWith_cost hsz hg (by decide) second _) fun o ↦ ?_
    rcases o with _ | o2
    · exact cost_pure _ _
    dsimp only
    refine cost_bind (openingWith_cost hsz hg (by decide) fixed _) fun o ↦ ?_
    rcases o with _ | o3 <;> exact cost_pure _ _
  · exact cost_pure _ _

variable {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Bytes}
  {wit : Input → Bytes → Option (Array UInt64)}

/-- **The honest prover at Keccak-f[1600] calls the permutation forward only.** -/
theorem forward (hm : IsPi1 m c bytecode shape) (hh : ProvesWith m c bytecode shape wit)
    (hiv : ∀ root, m.ivWith (n := Rpm.Comp) Spec.Frame.keccakPermutation m.programIv m.capacity root =
      Spec.Chain.chainStateWith Spec.Frame.keccakPermutation (ivInput c shape root))
    (root : Root) (i : Input) (u : Bytes) :
    ∃ x : FComp (Option Security.Pi1.Proof), embed x = m.honest Spec.Frame.keccakPermutation root i u := by
  refine ⟨Spec.Chain.chainStateWith (fun x ↦ pure (keccakF1600 x)) (ivInput c shape root) >>= fun iv ↦
    proveWith c bytecode shape wit (fun x ↦ pure (keccakF1600 x)) fwdF iv root i u, ?_⟩
  rw [Protocol.honest, hiv, embed_bind,
    PcsUse.chainStateWith_natural (fun {_} x ↦ embed x) embed_pure embed_bind]
  refine bind_congr fun iv ↦ ?_
  rw [proveWith_natural (fun {_} x ↦ embed x) embed_pure embed_bind _ _ _ _ _ _ _ _ _ _ (verifierProg_of hm root),
    hh]
  simp only [embed_pure, embed_fwdF]
  rfl

/-- **The honest prover at Keccak-f[1600] makes at most `9 · 2^30` calls.** -/
theorem cost (hm : IsPi1 m c bytecode shape) (hh : ProvesWith m c bytecode shape wit)
    (hsizes : ∀ (root : Root) s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
      SizesFit s shape ∧ GameSizes s)
    (hiv : ∀ root, m.ivWith (n := Rpm.Comp) Spec.Frame.keccakPermutation m.programIv m.capacity root =
      Spec.Chain.chainStateWith Spec.Frame.keccakPermutation (ivInput c shape root))
    (root : Root) (i : Input) (u : Bytes) :
    (m.honest Spec.Frame.keccakPermutation root i u).QueryCostAtMost Rpm.permutationCallCost (9 * 2 ^ 30) := by
  rw [Protocol.honest, hiv, keccak_eq,
    ← PcsUse.chainStateWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (permOf keccakF1600), liftId,
    pure_bind, hh, ← keccak_eq]
  exact proveWith_cost wit _ root i u (verifierProg_of hm root) (hsizes root)

end Pi1.Proof.Game

end
