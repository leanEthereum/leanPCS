-- New here: one tree of leaves a root, unless two recorded calls collide.
module

public import Pi1.Complete.Bad.Bus.Unique.Tree
public import LeanVM.Pcs.OpenPruned

/-!
# One tree of leaves a root

Two Merkle trees at the edges' function whose calls are recorded and whose tops agree have the same nodes, level by
level from the top (**`topOf_unique`**: two parents of equal digests have equal children, `shake_unique`), and so the
same leaves' words (**`tree_unique`**), unless some edge is a binding collision.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

attribute [local irreducible] LeanPcs.pcsKit

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-! ## `mapM` in `Id` -/

theorem idMapM_list {α β : Type} (f : α → Id β) :
    ∀ l : List α, Id.run (l.mapM f) = l.map fun a ↦ Id.run (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, List.map_cons, ← idMapM_list f l]; rfl

theorem idMapM_range {β : Type} (f : ℕ → Id β) (n : ℕ) {j : ℕ} (hj : j < n) (d : β) :
    (Id.run ((Array.range n).mapM f)).getD j d = Id.run (f j) := by
  rw [Array.mapM_eq_mapM_toList]
  show (Id.run ((Array.range n).toList.mapM f)).toArray.getD j d = _
  rw [idMapM_list, Array.toList_range]
  simp [Array.getD_eq_getD_getElem?, hj]

/-- A parent at `g` is the hash of its children's bytes. -/
theorem parentsOf_getD (g : KeccakState → KeccakState) (k : ℕ) (level : Array Digest320) {j : ℕ}
    (hj : j < 2 ^ k) :
    (parentsOf g k level).getD j default = Id.run (shake256_320With (pureP g) (pairMsg level j)) :=
  idMapM_range _ _ hj _

/-- A leaf at `g` is the hash of its words' bytes. -/
theorem leavesOf_getD (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word) {x : ℕ}
    (hx : x < 2 ^ height) :
    (leavesOf g height word).getD x default = Id.run (shake256_320With (pureP g) (leafMsg word x)) :=
  idMapM_range _ _ hx _

/-! ## The logs' calls -/

theorem mem_flatMap_range_rev {f : ℕ → List KeccakState} {n j : ℕ} (hj : j < n) {c : KeccakState}
    (hc : c ∈ f j) : c ∈ (Array.range n).toList.reverse.flatMap f :=
  List.mem_flatMap.mpr ⟨j, by simp [Array.toList_range, hj], hc⟩

/-- The calls of each node's hash on a level are in `levelLog`. -/
theorem pair_sub_levelLog (g : KeccakState → KeccakState) (k : ℕ) (level : Array Digest320) {j : ℕ}
    (hj : j < 2 ^ k) {c : KeccakState} (hc : c ∈ shakeCalls g (pairMsg level j)) : c ∈ levelLog g (k + 1) level :=
  List.mem_append_right _ (mem_flatMap_range_rev hj (List.mem_reverse.mpr hc))

/-- The calls above the parents' level are among those above the level. -/
theorem parents_sub_levelLog (g : KeccakState → KeccakState) (k : ℕ) (level : Array Digest320) {c : KeccakState}
    (hc : c ∈ levelLog g k (parentsOf g k level)) : c ∈ levelLog g (k + 1) level :=
  List.mem_append_left _ hc

/-! ## Two equal digests of children -/

/-- A node's message is `80` bytes. -/
theorem length_pairMsg (level : Array Digest320) (j : ℕ) : (pairMsg level j).length = 80 := by
  simp [pairMsg, Pi1.Bytes.length_digestBytes]

/-- `digestBytes` is injective. -/
theorem digestBytes_inj {a b : Digest320} (h : digestBytes a = digestBytes b) : a = b := by
  rw [← digestOfBytes_digestBytes a, h, digestOfBytes_digestBytes]

/-- **One hash, its children**: two parents at `g` of recorded calls and equal digests have equal children, unless
some edge is a binding collision. -/
theorem pair_unique {E : PermutationEdges KeccakState} (L L' : Array Digest320) (j : ℕ)
    (hrec : ∀ c ∈ shakeCalls (gOf E) (pairMsg L j) ++ shakeCalls (gOf E) (pairMsg L' j), Recorded E c)
    (h : Id.run (shake256_320With (pureP (gOf E)) (pairMsg L j)) =
      Id.run (shake256_320With (pureP (gOf E)) (pairMsg L' j))) :
    SomeBad BindColl E ∨ (L.getD (2 * j) default = L'.getD (2 * j) default ∧
      L.getD (2 * j + 1) default = L'.getD (2 * j + 1) default) := by
  rcases noColl_or_someBad (shakeBlocks (pairMsg L j)) (shakeBlocks (pairMsg L' j)) hrec with hnc | hb
  · right
    have hm := shake_unique (gOf E) (by rw [length_pairMsg, length_pairMsg]) hnc h
    unfold pairMsg at hm
    obtain ⟨h1, h2⟩ := List.append_inj hm (by rw [Pi1.Bytes.length_digestBytes, Pi1.Bytes.length_digestBytes])
    exact ⟨digestBytes_inj h1, digestBytes_inj h2⟩
  · exact Or.inl hb

/-- **One level of `2^k` nodes a top**, unless some edge is a binding collision. -/
theorem topOf_unique {E : PermutationEdges KeccakState} :
    ∀ (k : ℕ) (L L' : Array Digest320),
      (∀ c ∈ levelLog (gOf E) k L ++ levelLog (gOf E) k L', Recorded E c) →
      topOf (gOf E) k L = topOf (gOf E) k L' →
      SomeBad BindColl E ∨ ∀ i < 2 ^ k, L.getD i default = L'.getD i default
  | 0, L, L', _, h => Or.inr fun i hi ↦ by
    rw [show i = 0 by simpa using hi]
    exact h
  | k + 1, L, L', hrec, h => by
    have hrecP : ∀ c ∈ levelLog (gOf E) k (parentsOf (gOf E) k L) ++ levelLog (gOf E) k (parentsOf (gOf E) k L'),
        Recorded E c := fun c hc ↦ hrec c (by
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (parents_sub_levelLog _ k L hc)
          · exact List.mem_append_right _ (parents_sub_levelLog _ k L' hc))
    rcases topOf_unique k _ _ hrecP h with hb | hP
    · exact Or.inl hb
    · by_cases hb : SomeBad BindColl E
      · exact Or.inl hb
      · right
        have hpair : ∀ j < 2 ^ k, L.getD (2 * j) default = L'.getD (2 * j) default ∧
            L.getD (2 * j + 1) default = L'.getD (2 * j + 1) default := by
          intro j hj
          have hj' := hP j hj
          rw [parentsOf_getD _ k L hj, parentsOf_getD _ k L' hj] at hj'
          refine (pair_unique L L' j (fun c hc ↦ hrec c ?_) hj').resolve_left hb
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (pair_sub_levelLog _ k L hj hc)
          · exact List.mem_append_right _ (pair_sub_levelLog _ k L' hj hc)
        intro i hi
        have hj : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · have : i = 2 * (i / 2) := by omega
          rw [this]; exact (hpair _ hj).1
        · have : i = 2 * (i / 2) + 1 := by omega
          rw [this]; exact (hpair _ hj).2

/-! ## The leaves -/

/-- The bytes of equal-length lists of `K` words determine the lists. -/
theorem flatMap_toBytes_inj : ∀ {a b : List K}, a.length = b.length → a.flatMap K.toBytes = b.flatMap K.toBytes →
    a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [K.toBytes, wordBytes_length])
    have hxy : x = y := K.lane_injective (wordBytes_injective h1)
    rw [hxy, flatMap_toBytes_inj (by simpa using hl) h2]

/-- The calls of each leaf's hash are in `treeLog`. -/
theorem leaf_sub_treeLog (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word)
    {x : ℕ}
    (hx : x < 2 ^ height) {c : KeccakState} (hc : c ∈ shakeCalls g (leafMsg word x)) : c ∈ treeLog g height word :=
  List.mem_append_right _ (mem_flatMap_range_rev hx (List.mem_reverse.mpr hc))

/-- The calls of the tree's levels are in `treeLog`. -/
theorem levels_sub_treeLog (g : KeccakState → KeccakState) (height : ℕ) (word : LeanVM.Protocol.Compile.Word)
    {c : KeccakState} (hc : c ∈ levelLog g height (leavesOf g height word)) : c ∈ treeLog g height word :=
  List.mem_append_left _ hc

/-- **One word a root**: two words of equal leaf lengths whose trees' calls at the edges' function are recorded and
whose roots agree are equal on every leaf, unless some edge is a binding collision. -/
theorem tree_unique {E : PermutationEdges KeccakState} (height : ℕ) (w w' : LeanVM.Protocol.Compile.Word)
    (hlen : ∀ x < 2 ^ height, (w x).length = (w' x).length)
    (hrec : ∀ c ∈ treeLog (gOf E) height w ++ treeLog (gOf E) height w', Recorded E c)
    (h : (Id.run (LeanPcs.Prover.buildTreeM (pureP (gOf E)) height w)).root =
      (Id.run (LeanPcs.Prover.buildTreeM (pureP (gOf E)) height w')).root) :
    SomeBad BindColl E ∨ ∀ x < 2 ^ height, w x = w' x := by
  rw [root_buildTreeM, root_buildTreeM] at h
  rcases topOf_unique height _ _ (fun c hc ↦ hrec c (by
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ (levels_sub_treeLog _ height w hc)
      · exact List.mem_append_right _ (levels_sub_treeLog _ height w' hc))) h with hb | hL
  · exact Or.inl hb
  · by_cases hb : SomeBad BindColl E
    · exact Or.inl hb
    · right
      intro x hx
      have hx' := hL x hx
      rw [leavesOf_getD _ height w hx, leavesOf_getD _ height w' hx] at hx'
      rcases noColl_or_someBad (E := E) (shakeBlocks (leafMsg w x)) (shakeBlocks (leafMsg w' x))
          (fun c hc ↦ hrec c (by
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (leaf_sub_treeLog _ height w hx hc)
          · exact List.mem_append_right _ (leaf_sub_treeLog _ height w' hx hc))) with hnc | hb'
      · have hm := shake_unique (gOf E) (by simp [leafMsg, K.toBytes, wordBytes_length, hlen x hx]) hnc hx'
        exact flatMap_toBytes_inj (hlen x hx) hm
      · exact absurd hb' hb

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.tree_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.tree_unique
