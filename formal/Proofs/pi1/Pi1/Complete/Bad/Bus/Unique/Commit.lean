-- New here: one committed table a leanPCS root, unless two recorded calls collide.
module

public import Pi1.Complete.Bad.Bus.Unique.Code
public import LeanPcs.Complete.Deterministic

/-!
# One committed table a root

The calls of a commitment's tree are its tree's calls (`treeLog_sub_treeCalls`). So two commitments on a valid shape at
the edges' function, every call recorded, with the same root, are of the same words, unless some edge is a binding
collision (**`commit_unique`**: the trees' leaves agree, `tree_unique`, and the level-`0` word determines the words,
`stackWordFast_inj`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

attribute [local irreducible] LeanPcs.pcsKit

open Common Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol
open LeanPcs hiding ladder
open LeanVM.Semantics (KeccakState)
open LeanPcs.Complete
open LeanVM.Protocol.EndToEnd (laneBits)

/-- **The calls of a commitment's tree are its tree's calls** (`treeCalls`). -/
theorem treeLog_sub_treeCalls (g : KeccakState → KeccakState) {n : Nat} {first : Level}
    {rest : List Level} (hl : ladder n = some (first :: rest)) (words : Vector K (2 ^ n))
    {c : KeccakState}
    (hc : c ∈ treeLog g (levelHeight n first.whir)
      (LeanVM.Prover.stackWordFast n LeanPcs.logInvRate LeanPcs.lanes words.toArray)) :
    c ∈ treeCalls g n words := by
  unfold treeCalls
  simp only [hl]
  rw [buildTreeM_logForm g _ _ []]
  simpa using hc

/-- **One committed table a root**: two commitments on a valid shape at the edges' function, every call recorded,
with the same root, are of the same words, unless some edge is a binding collision. -/
theorem commit_unique {E : PermutationEdges KeccakState} {n : Nat} (hv : ValidSize n)
    (w w' : Vector K (2 ^ n))
    (hrec : ∀ c ∈ treeCalls (gOf E) n w ++ treeCalls (gOf E) n w', Recorded E c)
    {c c' : Spec.LeanPcs.Prover.Committed n}
    (hc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w) = some c)
    (hc' : Id.run (Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w') = some c')
    (hr : c.commitment.root = c'.commitment.root) :
    SomeBad BindColl E ∨ w = w' := by
  obtain ⟨first, rest, hl, hfold, hrate, -, -⟩ := exists_ladder hv
  rw [show Id.run (Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w) =
    Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w from rfl, commit_eq (gOf E) hl w] at hc
  rw [show Id.run (Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w') =
    Spec.LeanPcs.Prover.commit (M := Id) (gOf E) n w' from rfl, commit_eq (gOf E) hl w'] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  set height := levelHeight n first.whir
  have hheight : height = n - laneBits + LeanPcs.logInvRate := by
    simp only [height, levelHeight, hfold, hrate]
  have hroot : (Id.run (Spec.LeanPcs.Prover.buildTreeM (permOf (gOf E)) height
      (LeanVM.Prover.stackWordFast n LeanPcs.logInvRate LeanPcs.lanes w.toArray))).root =
      (Id.run (Spec.LeanPcs.Prover.buildTreeM (permOf (gOf E)) height
        (LeanVM.Prover.stackWordFast n LeanPcs.logInvRate LeanPcs.lanes w'.toArray))).root := hr
  rcases tree_unique height _ _ (fun x _ ↦ by rw [LeanPcs.Zk.Calls.stackWordFast_length,
      LeanPcs.Zk.Calls.stackWordFast_length])
    (fun z hz ↦ hrec z (by
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ (treeLog_sub_treeCalls _ hl w hz)
      · exact List.mem_append_right _ (treeLog_sub_treeCalls _ hl w' hz))) hroot with hb | hw
  · exact Or.inl hb
  · right
    have h6 : laneBits ≤ n := le_trans (by decide) hv.1
    have hn : n ≤ 64 := le_trans hv.2 (by decide)
    exact stackWordFast_inj h6 (by have := hv.2; unfold maxVariables at *; show n - laneBits + 1 ≤ 64; omega) hn
      w w' fun p hp ↦ hw p (by rw [hheight]; exact hp)

end Pi1.Complete.Bad

end
