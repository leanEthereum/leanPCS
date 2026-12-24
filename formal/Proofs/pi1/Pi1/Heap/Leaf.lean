-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.Heap.Tree
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-!
# Leaves, blocks and the root

SPEC §5.2: a leaf is a ratio, the product of a row's push fingerprints over the product of its
pull fingerprints, checked in cross-multiplied form, `leaf · P = P'` (`P` the pulls' product,
`P'` the pushes'). Hence:

* **`prod_leaves_mul`**: the leaves' product times the pulls' product is the pushes' product,
  with no hypothesis; **`prod_leaves_eq_div`**: when no pull fingerprint is zero, the leaves'
  product is the pushes' over the pulls'.
* The leaves come in **blocks** (`LeafBlock`), `2^r` consecutive leaves each with its push and pull
  tuples, laid end to end (`LeavesHold`, `total`): a table's block has its executed rows'
  tuples and nothing on its padding rows (`LeafBlock.ofRows`, whose leaf identity is `leaf = 1`
  there, `leafHolds_ofRows`), a pair of boundary blocks has one tuple on each side per row, and an
  unused block has none (`leaf = 1`).
* **`heap_prod_eq`**: the tree identity, every block's leaf identity and the root identity
  `T(1) · fp(init) = fp(fin)` give `Π_{push} fp · fp(init) = Π_{pull} fp · fp(fin)`, the state
  boundary included, by multiplications only: **no fingerprint need be nonzero**. A zero pull
  fingerprint on a row makes, by that row's leaf identity, a push fingerprint of that row zero, so
  both products are zero.

Generic in the commutative monoid of the values and the type of the tuples.
-/

namespace Heap

open Finset

/-! ## The leaf lemma -/

section LeafLemma

variable {M : Type*} [CommMonoid M] {ι : Type*}

/-- **The leaf lemma, multiplied out.** If every leaf satisfies `leaf · P = P'`, the leaves'
product times the pulls' product is the pushes' product. -/
theorem prod_leaves_mul (s : Finset ι) (leaf P P' : ι → M) (h : ∀ k ∈ s, leaf k * P k = P' k) :
    (∏ k ∈ s, leaf k) * ∏ k ∈ s, P k = ∏ k ∈ s, P' k := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl h

end LeafLemma

/-! ## Blocks of leaves -/

/-- **A block of leaves**: `2^r` consecutive leaves; leaf `k` has the push tuples `push k` and
the pull tuples `pull k`. -/
structure LeafBlock (τ : Type*) where
  /-- The block's variables: `2^r` leaves. -/
  r : ℕ
  /-- The push tuples of leaf `k`. -/
  push : ℕ → List τ
  /-- The pull tuples of leaf `k`. -/
  pull : ℕ → List τ

namespace LeafBlock

variable {τ : Type*}

/-- The number of leaves of a block. -/
abbrev size (b : LeafBlock τ) : ℕ := 2 ^ b.r

/-- Every push tuple of a block, leaf by leaf. -/
def pushes (b : LeafBlock τ) : List τ := (List.range b.size).flatMap b.push

/-- Every pull tuple of a block, leaf by leaf. -/
def pulls (b : LeafBlock τ) : List τ := (List.range b.size).flatMap b.pull

/-- **A pair of boundary blocks**: `2^r` rows, row `k` pushing `push k` and pulling `pull k`
(the memory's seed and finalize tuples of cell `k`, or the bytecode's of instruction `k`). -/
def pair (r : ℕ) (push pull : ℕ → τ) : LeafBlock τ where
  r := r
  push k := [push k]
  pull k := [pull k]

/-- **An unused block**: `2^r` leaves with no tuple. -/
def unused (r : ℕ) : LeafBlock τ where
  r := r
  push _ := []
  pull _ := []

/-- A pair block's pushes are `push` on its `2^r` rows. -/
theorem pushes_pair (r : ℕ) (push pull : ℕ → τ) :
    (pair r push pull).pushes = (List.range (2 ^ r)).map push :=
  List.map_eq_flatMap.symm

/-- A pair block's pulls are `pull` on its `2^r` rows. -/
theorem pulls_pair (r : ℕ) (push pull : ℕ → τ) :
    (pair r push pull).pulls = (List.range (2 ^ r)).map pull :=
  List.map_eq_flatMap.symm

/-- An unused block has no pushes. -/
theorem pushes_unused (r : ℕ) : (unused r : LeafBlock τ).pushes = [] := by
  simp [pushes, unused]

/-- An unused block has no pulls. -/
theorem pulls_unused (r : ℕ) : (unused r : LeafBlock τ).pulls = [] := by
  simp [pulls, unused]

end LeafBlock

variable {τ : Type*} {M : Type*} [CommMonoid M]

/-- The product of the fingerprints of a list of tuples. -/
def fpProd (fp : τ → M) (l : List τ) : M := (l.map fp).prod

theorem fpProd_append (fp : τ → M) (l₁ l₂ : List τ) :
    fpProd fp (l₁ ++ l₂) = fpProd fp l₁ * fpProd fp l₂ := by
  simp [fpProd]

theorem fpProd_flatMap_range (fp : τ → M) (g : ℕ → List τ) :
    ∀ m, fpProd fp ((List.range m).flatMap g) = ∏ k ∈ range m, fpProd fp (g k)
  | 0 => by simp [fpProd]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, fpProd_append, fpProd_flatMap_range fp g m,
      prod_range_succ]
    simp [fpProd]

theorem LeafBlock.fpProd_pushes (fp : τ → M) (b : LeafBlock τ) :
    fpProd fp b.pushes = ∏ k ∈ range b.size, fpProd fp (b.push k) :=
  fpProd_flatMap_range fp b.push _

theorem LeafBlock.fpProd_pulls (fp : τ → M) (b : LeafBlock τ) :
    fpProd fp b.pulls = ∏ k ∈ range b.size, fpProd fp (b.pull k) :=
  fpProd_flatMap_range fp b.pull _

/-- **A block's leaf identity** at offset `o`: leaf `k` at position `o + k`, `leaf · P = P'`. -/
def LeafBlock.Holds (fp : τ → M) (T : ℕ → M) (o : ℕ) (b : LeafBlock τ) : Prop :=
  ∀ k < b.size, T (o + k) * fpProd fp (b.pull k) = fpProd fp (b.push k)

/-- The leaves of the blocks laid end to end. -/
def total (bs : List (LeafBlock τ)) : ℕ := (bs.map LeafBlock.size).sum

/-- **Every block's leaf identity**, the blocks laid end to end from position `o`. -/
def LeavesHold (fp : τ → M) (T : ℕ → M) : ℕ → List (LeafBlock τ) → Prop
  | _, [] => True
  | o, b :: bs => b.Holds fp T o ∧ LeavesHold fp T (o + b.size) bs

/-- Every push tuple of the blocks. -/
def allPush (bs : List (LeafBlock τ)) : List τ := bs.flatMap LeafBlock.pushes

/-- Every pull tuple of the blocks. -/
def allPull (bs : List (LeafBlock τ)) : List τ := bs.flatMap LeafBlock.pulls

/-- **The blocks' leaves, multiplied out**: the leaves `[o, o + total)` times every pull
fingerprint is every push fingerprint. -/
theorem prod_leaves_mul_blocks (fp : τ → M) (T : ℕ → M) :
    ∀ (bs : List (LeafBlock τ)) (o : ℕ), LeavesHold fp T o bs →
      (∏ i ∈ Ico o (o + total bs), T i) * fpProd fp (allPull bs) = fpProd fp (allPush bs)
  | [], o, _ => by simp [total, allPull, allPush, fpProd]
  | b :: bs, o, ⟨hb, hbs⟩ => by
    have ih := prod_leaves_mul_blocks fp T bs (o + b.size) hbs
    have htot : total (b :: bs) = b.size + total bs := by simp [total]
    rw [htot, ← add_assoc, ← prod_Ico_consecutive _ (Nat.le_add_right o b.size)
      (Nat.le_add_right _ _)]
    simp only [allPull, allPush, List.flatMap_cons] at ih ⊢
    rw [fpProd_append, fpProd_append, ← ih, LeafBlock.fpProd_pulls, LeafBlock.fpProd_pushes,
      prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    have hblock := prod_leaves_mul (range b.size) (fun k ↦ T (o + k))
      (fun k ↦ fpProd fp (b.pull k)) (fun k ↦ fpProd fp (b.push k))
      (fun k hk ↦ hb k (mem_range.mp hk))
    rw [← hblock]
    ac_rfl

/-- **The heap holds**: the tree identity on positions, every block's leaf identity, the blocks
laid end to end from the first leaf `2^(n-1)`, and the root identity `T(1)·fp(init) = fp(fin)`
(SPEC §5.2: `init` the state boundary's push, `fin` its pull). -/
structure HeapHolds (n : ℕ) (bs : List (LeafBlock τ)) (init fin : τ) (fp : τ → M) (T : ℕ → M) :
    Prop where
  tree : TreeHolds n T
  leaves : LeavesHold fp T (2 ^ (n - 1)) bs
  root : T 1 * fp init = fp fin

/-- The heap's push tuples: the blocks', then the state boundary's push. -/
def heapPush (bs : List (LeafBlock τ)) (init : τ) : List τ := allPush bs ++ [init]

/-- The heap's pull tuples: the blocks', then the state boundary's pull. -/
def heapPull (bs : List (LeafBlock τ)) (fin : τ) : List τ := allPull bs ++ [fin]

/-- **The heap's products are equal.** If the blocks fill the `2^(n-1)` leaves and the heap
holds, the push fingerprints' product equals the pull fingerprints' product, the state boundary
included. No fingerprint need be nonzero. -/
theorem heap_prod_eq {n : ℕ} (hn : 1 ≤ n) {bs : List (LeafBlock τ)} (hbs : total bs = 2 ^ (n - 1))
    {init fin : τ} {fp : τ → M} {T : ℕ → M} (h : HeapHolds n bs init fin fp T) :
    fpProd fp (heapPush bs init) = fpProd fp (heapPull bs fin) := by
  have hleaves := prod_leaves_mul_blocks fp T bs _ h.leaves
  have hend : 2 ^ (n - 1) + total bs = 2 ^ n := by
    rw [hbs, ← two_mul, ← pow_succ', Nat.sub_add_cancel hn]
  rw [hend, ← root_eq_prod_leaves hn h.tree] at hleaves
  rw [heapPush, heapPull, fpProd_append, fpProd_append, ← hleaves]
  simp only [fpProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← h.root]
  ac_rfl

end Heap

end

/-- info: 'Heap.heap_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Heap.heap_prod_eq
