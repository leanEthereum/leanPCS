-- New here: one committed table a leanPCS root, unless two recorded calls collide.
module

public import Pi1.Complete.Bad.Bus.Unique.Code
public import LeanVM.Pcs.Complete.Deterministic

/-!
# One committed table a root

The calls of a commitment's tree are its tree's calls (`treeLog_sub_treeCalls`). So two commitments on a valid shape at the edges' function, every
call recorded, with the same root, are of the same words, unless some edge is a binding collision
(**`commit_unique`**: the trees' leaves agree, `tree_unique`, and the level-`0` word determines the words,
`stackWordFast_inj`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

attribute [local irreducible] LeanPcs.pcsKit

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd (laneBits)

/-- **The calls of a commitment's tree are its tree's calls** (`treeCalls`). -/
theorem treeLog_sub_treeCalls (g : KeccakState → KeccakState) {shape : LeanPcs.Shape} {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (words : Vector K (2 ^ shape.n))
    {c : KeccakState}
    (hc : c ∈ treeLog g (levelHeight shape.n first.whir) (LeanVM.Prover.stackWordFast shape.n shape.logInvRate
      words.toArray)) :
    c ∈ treeCalls g shape words := by
  unfold treeCalls
  simp only [hl]
  rw [buildTreeM_logForm g _ _ []]
  simpa using hc

/-- **One committed table a root**: two commitments on a valid shape at the edges' function, every call recorded,
with the same root, are of the same words, unless some edge is a binding collision. -/
theorem commit_unique {E : PermutationEdges KeccakState} {shape : LeanPcs.Shape} (hv : shape.Valid)
    (w w' : Vector K (2 ^ shape.n))
    (hrec : ∀ c ∈ treeCalls (gOf E) shape w ++ treeCalls (gOf E) shape w', Recorded E c)
    {c c' : LeanPcs.Prover.Committed shape}
    (hc : Id.run (LeanPcs.Prover.commit (M := Id) (gOf E) shape w) = some c)
    (hc' : Id.run (LeanPcs.Prover.commit (M := Id) (gOf E) shape w') = some c')
    (hr : c.commitment.root = c'.commitment.root) :
    SomeBad BindColl E ∨ w = w' := by
  obtain ⟨first, rest, hl, hfold, hrate, -, -⟩ := exists_ladder hv
  rw [show Id.run (LeanPcs.Prover.commit (M := Id) (gOf E) shape w) =
    LeanPcs.Prover.commit (M := Id) (gOf E) shape w from rfl, commit_eq (gOf E) hl w] at hc
  rw [show Id.run (LeanPcs.Prover.commit (M := Id) (gOf E) shape w') =
    LeanPcs.Prover.commit (M := Id) (gOf E) shape w' from rfl, commit_eq (gOf E) hl w'] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  set height := levelHeight shape.n first.whir
  have hheight : height = shape.n - laneBits + shape.logInvRate := by
    simp only [height, levelHeight, hfold, hrate]
  have hroot : (Id.run (LeanPcs.Prover.buildTreeM (pureP (gOf E)) height
      (LeanVM.Prover.stackWordFast shape.n shape.logInvRate w.toArray))).root =
      (Id.run (LeanPcs.Prover.buildTreeM (pureP (gOf E)) height
        (LeanVM.Prover.stackWordFast shape.n shape.logInvRate w'.toArray))).root := hr
  rcases tree_unique height _ _ (fun x _ ↦ by rw [LeanPcs.Zk.Calls.stackWordFast_length,
      LeanPcs.Zk.Calls.stackWordFast_length])
    (fun z hz ↦ hrec z (by
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ (treeLog_sub_treeCalls _ hl w hz)
      · exact List.mem_append_right _ (treeLog_sub_treeCalls _ hl w' hz))) hroot with hb | hw
  · exact Or.inl hb
  · right
    have h6 : laneBits ≤ shape.n := le_trans (by decide) hv.1
    have hn : shape.n ≤ 64 := le_trans hv.2.1 (by decide)
    exact stackWordFast_inj h6 (by have := hv.2.1; have := hv.2.2.2; unfold maxVariables at *; omega) hn w w'
      fun p hp ↦ hw p (by rw [hheight]; exact hp)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.commit_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.commit_unique
