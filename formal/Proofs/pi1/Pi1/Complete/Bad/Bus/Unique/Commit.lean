-- New here: one committed table a leanPCS root, unless two recorded calls collide.
module

public import Pi1.Complete.Bad.Bus.Unique.Code
public import LeanVM.Pcs.Complete.Deterministic

/-!
# One committed table a root

The calls of a commitment's tree are calls of the commitment (`treeLog_sub_commitCalls`: the out-of-domain point's
Keccak-256 calls come after them, `ood_logForm`). So two commitments on a valid shape at the edges' function, every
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

/-- **Some logged form**: from every log, some value and some calls prepended. -/
def Logs {α : Type} (c : StateM (List KeccakState) α) : Prop := ∃ v ℓ, LogForm c v ℓ

theorem logs_pure {α : Type} (v : α) : Logs (pure v : StateM (List KeccakState) α) := ⟨v, [], LogForm.pure v⟩

theorem logs_bind {α β : Type} {c : StateM (List KeccakState) α} {k : α → StateM (List KeccakState) β}
    (hc : Logs c) (hk : ∀ v, Logs (k v)) : Logs (c >>= k) := by
  obtain ⟨v, ℓ, hv⟩ := hc
  obtain ⟨w, ℓ', hw⟩ := hk v
  exact ⟨w, _, hv.bind hw⟩

theorem logs_mapM {α β : Type} {f : α → StateM (List KeccakState) β} (hf : ∀ a, Logs (f a)) :
    ∀ l : List α, Logs (l.mapM f)
  | [] => logs_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact logs_bind (hf a) fun _ ↦ logs_bind (logs_mapM hf l) fun _ ↦ logs_pure _

/-- The out-of-domain point's calls are logged. -/
theorem ood_logForm (g : KeccakState → KeccakState) (shape : LeanPcs.Shape) (root : Digest320) :
    Logs (oodPointWith (logPerm g) shape root) := by
  unfold oodPointWith
  exact logs_mapM (fun _ ↦ logs_bind ⟨_, _, keccak_logForm g _⟩ fun _ ↦ logs_pure _) _

/-- A call logged by the first part of a bind is logged by the bind, the rest only prepending. -/
theorem mem_bind_log {α β : Type} {X : StateM (List KeccakState) α} {k : α → StateM (List KeccakState) β}
    {v : α} {ℓ : List KeccakState} (hX : LogForm X v ℓ) (hk : ∀ L, ∃ ℓ', ((k v).run L).2 = ℓ' ++ L)
    {c : KeccakState} (hc : c ∈ ℓ) (L : List KeccakState) : c ∈ ((X >>= k).run L).2 := by
  rw [StateT.run_bind, hX L]
  obtain ⟨ℓ', h⟩ := hk (ℓ ++ L)
  show c ∈ ((k v).run (ℓ ++ L)).2
  rw [h]
  exact List.mem_append_right _ (List.mem_append_left _ hc)

/-- **The calls of a commitment's tree are the commitment's calls.** -/
theorem treeLog_sub_commitCalls (g : KeccakState → KeccakState) {shape : LeanPcs.Shape} {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (words : Vector K (2 ^ shape.n))
    {c : KeccakState}
    (hc : c ∈ treeLog g (levelHeight shape.n first.whir) (LeanVM.Prover.stackWordFast shape.n shape.logInvRate
      words.toArray)) :
    c ∈ commitCalls g shape words := by
  unfold commitCalls LeanPcs.Prover.commit
  simp only [hl]
  refine mem_bind_log (buildTreeM_logForm g _ _) (fun L ↦ ?_) hc []
  obtain ⟨v, ℓ, hℓ⟩ := ood_logForm g shape
    (Id.run (LeanPcs.Prover.buildTreeM (pureP g) (levelHeight shape.n first.whir)
      (LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray))).root
  exact ⟨ℓ, by rw [StateT.run_bind, hℓ L]; rfl⟩

/-- **One committed table a root**: two commitments on a valid shape at the edges' function, every call recorded,
with the same root, are of the same words, unless some edge is a binding collision. -/
theorem commit_unique {E : PermutationEdges KeccakState} {shape : LeanPcs.Shape} (hv : shape.Valid)
    (w w' : Vector K (2 ^ shape.n))
    (hrec : ∀ c ∈ commitCalls (gOf E) shape w ++ commitCalls (gOf E) shape w', Recorded E c)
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
      · exact List.mem_append_left _ (treeLog_sub_commitCalls _ hl w hz)
      · exact List.mem_append_right _ (treeLog_sub_commitCalls _ hl w' hz))) hroot with hb | hw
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
