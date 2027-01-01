/-
  LeanPcs.WithHash

  leanPCS's verifier is the compiled reading of its program at leanPCS's hash kit.
-/

module

public import LeanPcs.Kit
public import LeanPcs.Protocol.Compile.Rom.RunC

/-!
# leanPCS's run at its hash kit

The statement reads leanPCS's verifier program in the tree of SHAKE256-320 (`Spec.LeanPcs.openWith`,
`Spec.LeanPcs.run`). These are the compiled reading at leanPCS's hash kit (`LeanPcs.kit`) that the
random-oracle theorem of the compiled verifier is about, with the hash SHAKE256-320 over the
permutation and the stock completion:

* the tree: `pairUp_eq`, `climbLevels_eq`, the statement's level and climb are the tree's at five
  words (`Merkle.pairUp`, `climbLevelsWithHash`);
* `openWith_eq`: an opening is `openWithHashC`'s;
* `run_eq`: a run is `runWithHashC`'s, on the state of a run at the kit (`LeanPcsState.toRun`).
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Compile.Rom

/-! ## The tree -/

theorem digestBytes_eq (digest : Digest320) : Spec.LeanPcs.digestBytes digest = Merkle.digestBytes digest := rfl

theorem takeDigestBack_eq (bytes : Bytes) :
    Spec.LeanPcs.takeDigestBack bytes = Merkle.takeDigestBack bytes := rfl

theorem beside_eq (i : ℕ) (node sibling : Digest320) :
    Spec.LeanPcs.beside i node sibling = Merkle.beside i node sibling := rfl

/-- The statement's level of an opening is the level of the tree at five words. -/
theorem pairUp_eq : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    Spec.LeanPcs.pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [Spec.LeanPcs.pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by rw [Spec.LeanPcs.pairUp, Merkle.pairUp, takeDigestBack_eq]; rfl
  | (i, node) :: (j, next) :: tl, bytes => by
    rw [Spec.LeanPcs.pairUp, Merkle.pairUp]
    simp only [pairUp_eq tl, pairUp_eq ((j, next) :: tl), takeDigestBack_eq, beside_eq]
termination_by nodes => nodes.length

/-- The statement's sibling in a level is the tree's at five words. -/
theorem siblingIn_eq (pairs : List (ℕ × Digest320 × Digest320)) (q : ℕ) :
    siblingIn pairs q = Merkle.siblingIn pairs q := by
  cases h : pairs.find? (·.1 = q / 2) <;> simp [siblingIn, Merkle.siblingIn, h]

section Run

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

omit [LawfulMonad M] in
/-- The statement's climb of the levels is the climb of the tree at five words. -/
theorem climbLevels_eq : ∀ (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    Spec.LeanPcs.climbLevels π height nodes bytes =
      climbLevelsWithHash (shake256_320With π) height nodes bytes
  | 0, nodes, bytes => rfl
  | height + 1, nodes, bytes => by
    simp only [Spec.LeanPcs.climbLevels, climbLevelsWithHash, pairUp_eq, climbLevels_eq height,
      hashPairWith, digestBytes_eq]
    rcases Merkle.pairUp nodes bytes with _ | ⟨pairs, b⟩
    · rfl
    · refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      rcases r with _ | ⟨levels, top, rest⟩ <;> rfl

/-- **An opening of the statement is the opening at the kit's width with the identity
completion.** -/
theorem openWith_eq (root : Digest320) (height width : ℕ) (positions : List ℕ)
    (bytes : Bytes) :
    Spec.LeanPcs.openWith π root height width positions bytes =
      (Option.map fun r ↦ (r.1.map fun o ↦ ⟨o.leafIndex, o.leaf, o.path⟩, r.2)) <$>
        openWithHashC (shake256_320With π) root height width (fun _ leaf ↦ leaf) positions
          bytes := by
  rw [openWithHashC_eq]
  unfold Spec.LeanPcs.openWith
  change (match readLeavesC width (fun _ leaf ↦ leaf) (distinctPositions positions) [] bytes
    with
    | none => pure none
    | some (leaves, bytes) => _) = _
  rcases readLeavesC width (fun _ leaf ↦ leaf) (distinctPositions positions) [] bytes with
    _ | ⟨leaves, b0⟩
  · simp
  · simp only [climbLevels_eq, map_bind, hashLeafWith]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp only [Option.map_none, map_pure]
    · simp only
      split
      · simp only [map_pure, Option.map_some, List.map_map, Function.comp_def, siblingsOf,
          siblingIn_eq]
      · simp only [map_pure, Option.map_none]

/-- **A run of the statement is the compiled reading at leanPCS's hash kit**, with SHAKE256-320
over the permutation for the hash and the stock completion, whatever history it carries, what
the run read dropped. -/
theorem run_eq {α : Type} (p : VerifierProgram α) :
    ∀ (sponge : Sponge) (proof : Bytes) (roots : List (Digest320 × ℕ × ℕ)) (read : Read)
      (h : List Ev),
      (Option.map fun r ↦ (r.1, r.2.toRun)) <$> Spec.LeanPcs.run π p ⟨sponge, proof, roots, read⟩ =
        runWithHashC kit Completion.stock (shake256_320With π) π p ⟨sponge, proof, roots⟩ h := by
  induction p with
  | ret a => intro sponge proof roots read h; simp [Spec.LeanPcs.run, runWithHashC, LeanPcsState.toRun]
  | fail => intro sponge proof roots read h; simp [Spec.LeanPcs.run, runWithHashC]
  | read k ih =>
    intro sponge proof roots read h
    simp only [Spec.LeanPcs.run, runWithHashC]
    rcases takeScalar proof with _ | ⟨x, rest⟩ <;> rcases sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp ↦ ih x _ _ _ _ _
    · simp
  | sample k ih =>
    intro sponge proof roots read h
    simp only [Spec.LeanPcs.run, runWithHashC, map_bind]
    exact bind_congr fun r ↦ ih r.1 _ _ _ _ _
  | grind bits k ih =>
    intro sponge proof roots read h
    simp only [Spec.LeanPcs.run, runWithHashC]
    rcases takeScalar proof with _ | ⟨n, rest⟩ <;> rcases sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _ _ _ _
      · simp
    · simp
  | commit height width k ih =>
    intro sponge proof roots read h
    simp only [Spec.LeanPcs.run, runWithHashC, kit_takeRoot, kit_scalars]
    rcases ht : takeRoot proof with _ | ⟨root, low, high, rest⟩ <;>
      rcases sponge.ground with _ | g
    · simp
    · simp
    · have hs : Spec.LeanPcs.rootScalars root = (low, high) := (takeRoot_eq_some ht).2.1
      simp only [Option.map_some, hs, map_bind]
      exact bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ih _ _ _ _ _
    · simp
  | query i ps k ih =>
    intro sponge proof roots read h
    simp only [Spec.LeanPcs.run, runWithHashC]
    rcases roots[i]? with _ | ⟨root, height, width⟩
    · simp
    · simp only [openWith_eq, map_bind, bind_map_left,
        show Completion.stock h = (fun _ leaf ↦ leaf) from rfl]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · simp
      · simp only [Option.map_some, List.map_map]
        exact ih _ _ _ _ _ _

end Run

end LeanPcs

end
