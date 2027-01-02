module

public import VerifierCircuit.Proof.MerklePruned
public import VerifierCircuit.Proof.PoolFits
public import VerifierCircuit.Proof.PoolValues
import Mathlib.Data.List.Nodup

/-!
# The honest pool

The stock walk hashes, at each level, one pair for each parent of the nodes of the level below,
from the distinct positions up (`walkLevels`). `pathNodes` lists these parents, and
`pathNodes_length_le` bounds their count by the union bound, so the pool of
`poolSize_le_capacity` holds them.

`balanced_of_labelled` turns an opening that the stock reader accepts (the labellings of
`openWith_labelled`) into a balanced pool. The pool has one unit for each parent of the walk and one
free claim for each child that the walk does not hold. The units give back the labellings on the
pruned siblings, so the serializer writes the stock bytes.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanPcs.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Prover (sibling)

variable {L I : Type}

/-- The levels of the stock walk of `k` levels above the nodes `is` at level `l`, from the bottom.
Each entry is a level above the leaves and its nodes. -/
def walkLevels : ℕ → ℕ → List ℕ → List (ℕ × List ℕ)
  | _, 0, _ => []
  | l, k + 1, is => (l, is) :: walkLevels (l + 1) k (parentsOf is)

/-- The internal nodes of the paths of the positions `ps` in a tree of height `h`, as the stock
walk hashes them. They are the parents of each level, as pairs of the level above the leaves and
the index. -/
def pathNodes (h : ℕ) (ps : List ℕ) : List (ℕ × ℕ) :=
  (walkLevels 0 h (distinctPositions ps)).flatMap fun (l, is) ↦ (parentsOf is).map (l + 1, ·)

/-- The child of the parent `p` that the nodes `is` do not hold. -/
def freeChild (is : List ℕ) (p : ℕ) : Option ℕ :=
  if 2 * p ∉ is then some (2 * p) else if 2 * p + 1 ∉ is then some (2 * p + 1) else none

/-- The claim on the node of tree `τ` of height `h` at level `l` above the leaves and index `i`,
with the digest of the labelling `node`. -/
def nodeClaim (e : Encoding L I) (τ h : ℕ) (node : ℕ → ℕ → Digest256) (l i : ℕ) : Claim L I :=
  ⟨e.level τ (h - l), e.index i, node l i⟩

/-- The honest unit of tree `τ` of height `h` on the parent `p` of a node at level `l`, with the
children of `p` in the labelling `node`. -/
def honestNode (e : Encoding L I) (τ h : ℕ) (node : ℕ → ℕ → Digest256) (l p : ℕ) : Node L I :=
  ⟨e.level τ (h - (l + 1)), e.index p, node l (2 * p), node l (2 * p + 1)⟩

/-! ## The union bound -/

private theorem unionBound_succ (h q : ℕ) :
    unionBound (h + 1) q = unionBound h q + min (2 ^ h) q := by
  simp [unionBound, List.range_succ]

private theorem unionBound_mono {q q' : ℕ} (hq : q ≤ q') : ∀ h, unionBound h q ≤ unionBound h q'
  | 0 => Nat.le_refl _
  | h + 1 => by
    rw [unionBound_succ, unionBound_succ]
    have := unionBound_mono hq h
    omega

private theorem walk_length_le : ∀ (h l : ℕ) (is : List ℕ), is.Pairwise (· < ·) →
    (∀ i ∈ is, i < 2 ^ h) →
    ((walkLevels l h is).flatMap fun (l, is) ↦ (parentsOf is).map (l + 1, ·)).length ≤
      unionBound h is.length
  | 0, _, _, _, _ => Nat.le_refl _
  | h + 1, l, is, hasc, inside => by
    have nodup : (parentsOf is).Nodup := (parentsOf_pairwise hasc).imp Nat.ne_of_lt
    have few := nodup.length_le_of_subset (l₂ := is.map (· / 2)) fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      exact List.mem_map_of_mem hq
    have below : ∀ p ∈ parentsOf is, p < 2 ^ h := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := inside q hq
      rw [Nat.pow_succ] at this
      omega
    have narrow := nodup.length_le_of_subset (l₂ := List.range (2 ^ h)) fun p hp ↦
      List.mem_range.mpr (below p hp)
    rw [List.length_map] at few
    rw [List.length_range] at narrow
    have := walk_length_le h (l + 1) _ (parentsOf_pairwise hasc) below
    have := unionBound_mono few h
    rw [walkLevels, List.flatMap_cons, List.length_append, List.length_map, unionBound_succ]
    omega

/-- The stock walk of the positions `ps` in a tree of height `h` hashes at most
`unionBound h ps.length` pairs. -/
theorem pathNodes_length_le (h : ℕ) (ps : List ℕ) (inside : ∀ q ∈ ps, q < 2 ^ h) :
    (pathNodes h ps).length ≤ unionBound h ps.length :=
  Nat.le_trans
    (walk_length_le h 0 _ (distinctPositions_pairwise ps) fun q hq ↦
      inside q (mem_distinctPositions.mp hq))
    (unionBound_mono (length_distinctPositions_le ps) h)

/-! ## The walk -/

/-- A node `j` levels above the nodes `is` is the quotient of one of them by `2 ^ j`. -/
theorem mem_iterate_parentsOf : ∀ (j : ℕ) {is : List ℕ} {p : ℕ},
    p ∈ parentsOf^[j] is ↔ ∃ q ∈ is, q / 2 ^ j = p
  | 0, is, p => by simp
  | j + 1, is, p => by
    rw [Function.iterate_succ_apply, mem_iterate_parentsOf j]
    constructor
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
      exact ⟨q, hq, by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q / 2, mem_parentsOf.mpr ⟨q, hq, rfl⟩, by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']⟩

/-- The nodes above ascending nodes ascend. -/
theorem iterate_pairwise : ∀ (j : ℕ) {is : List ℕ}, is.Pairwise (· < ·) →
    (parentsOf^[j] is).Pairwise (· < ·)
  | 0, _, h => h
  | j + 1, _, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_pairwise j (parentsOf_pairwise h)

/-- The walk of a tree's positions ends at the root. -/
private theorem top_eq {is : List ℕ} {h : ℕ} (hasc : is.Pairwise (· < ·)) {q : ℕ} (hq : q ∈ is)
    (inside : ∀ i ∈ is, i < 2 ^ h) : parentsOf^[h] is = [0] := by
  have zero : ∀ p ∈ parentsOf^[h] is, p = 0 := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := (mem_iterate_parentsOf h).mp hp
    exact Nat.div_eq_of_lt (inside q hq)
  have top : 0 ∈ parentsOf^[h] is :=
    (mem_iterate_parentsOf h).mpr ⟨q, hq, Nat.div_eq_of_lt (inside q hq)⟩
  have hasc' := iterate_pairwise h hasc
  rcases ht : parentsOf^[h] is with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [ht] at top
    exact absurd top List.not_mem_nil
  · rw [ht] at zero
    rw [zero a List.mem_cons_self]
  · rw [ht] at zero hasc'
    have := List.rel_of_pairwise_cons hasc' List.mem_cons_self
    rw [zero a List.mem_cons_self, zero b (by simp)] at this
    exact absurd this (Nat.lt_irrefl 0)

/-! ## One level -/

private theorem freeChild_div {is : List ℕ} {p x : ℕ} (h : freeChild is p = some x) :
    x / 2 = p ∧ x ∉ is := by
  unfold freeChild at h
  split at h
  · next hx => cases h; exact ⟨by omega, hx⟩
  · split at h
    · next hx => cases h; exact ⟨by omega, hx⟩
    · cases h

/-- The nodes of a level and the children that they do not hold are the children of their
parents. -/
private theorem level_perm {is : List ℕ} (hasc : is.Pairwise (· < ·)) :
    (is ++ (parentsOf is).flatMap fun p ↦ (freeChild is p).toList).Perm
      ((parentsOf is).flatMap fun p ↦ [2 * p, 2 * p + 1]) := by
  have parents := parentsOf_pairwise hasc
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
  · refine List.nodup_append.mpr ⟨hasc.imp Nat.ne_of_lt, ?_, fun a ha b hb hab ↦ ?_⟩
    · refine List.pairwise_flatMap.mpr ⟨fun p _ ↦ by cases freeChild is p <;> simp, ?_⟩
      refine parents.imp fun hlt x hx y hy hxy ↦ ?_
      have := (freeChild_div (Option.mem_toList.mp hx)).1
      have := (freeChild_div (Option.mem_toList.mp hy)).1
      omega
    · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp hb
      exact (freeChild_div (Option.mem_toList.mp hp)).2 (hab ▸ ha)
  · refine List.pairwise_flatMap.mpr ⟨fun p _ ↦ by simp, parents.imp fun hlt x hx y hy ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    omega
  · simp only [List.mem_append, List.mem_flatMap, Option.mem_toList, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact ⟨x / 2, mem_parentsOf.mpr ⟨x, hx, rfl⟩, by omega⟩
      · have := (freeChild_div hx).1
        exact ⟨p, hp, by omega⟩
    · rintro ⟨p, hp, hx⟩
      by_cases mem : x ∈ is
      · exact Or.inl mem
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      refine Or.inr ⟨q / 2, hp, ?_⟩
      have child : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
      unfold freeChild
      rcases hx with rfl | rfl
      · simp [mem]
      · have even : 2 * (q / 2) ∈ is := by
          rcases child with h | h
          · rw [← h]
            exact hq
          · exact (mem (by rw [← h]; exact hq)).elim
        simp [even, mem]

private theorem flatMap_congr {α β : Type} {l : List α} {f f' : α → List β}
    (h : ∀ a ∈ l, f a = f' a) : l.flatMap f = l.flatMap f' := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- One level of the walk balances. Its units, its free children and its nodes give the claims
that its units take and the claims of its parents. -/
private theorem level_balanced [DecidableEq L] [DecidableEq I] {e : Encoding L I} (he : e.Exact)
    {τ h l : ℕ} {node : ℕ → ℕ → Digest256} {is : List ℕ} (hasc : is.Pairwise (· < ·)) (hl : l < h)
    (small : ∀ p ∈ parentsOf is, p < 2 ^ 63)
    (hash : ∀ p ∈ parentsOf is, node (l + 1) p =
      keccak256 (digestBytes (node l (2 * p)) ++ digestBytes (node l (2 * p + 1)))) :
    (((parentsOf is).map (honestNode e τ h node l)).map Node.gives ++
        ((parentsOf is).flatMap fun p ↦ (freeChild is p).toList).map (nodeClaim e τ h node l) ++
        is.map (nodeClaim e τ h node l)).Perm
      (((parentsOf is).map (honestNode e τ h node l)).flatMap (Node.takes e) ++
        (parentsOf is).map (nodeClaim e τ h node (l + 1))) := by
  have gives : ((parentsOf is).map (honestNode e τ h node l)).map Node.gives =
      (parentsOf is).map (nodeClaim e τ h node (l + 1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    simp [Node.gives, Node.hash, honestNode, nodeClaim, hash p hp,
      show h - (l + 1) = h - l - 1 by omega]
  have takes : ((parentsOf is).map (honestNode e τ h node l)).flatMap (Node.takes e) =
      ((parentsOf is).flatMap fun p ↦ [2 * p, 2 * p + 1]).map (nodeClaim e τ h node l) := by
    rw [List.map_flatMap, List.flatMap_map]
    refine flatMap_congr fun p hp ↦ ?_
    simp only [Node.takes, honestNode, nodeClaim, he.below_level,
      he.child_index _ (small p hp), show h - (l + 1) + 1 = h - l by omega, List.map_cons,
      List.map_nil, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  have level := (level_perm hasc).map (nodeClaim e τ h node l)
  rw [gives, takes]
  refine List.perm_iff_count.mpr fun c ↦ ?_
  have := level.count_eq c
  simp only [List.map_append, List.count_append] at *
  omega

/-! ## One tree -/

/-- The walk of `k` levels above the nodes `is` at level `l` balances. Its units, its free
children and the nodes `is` give the claims that its units and its top level take. -/
private theorem walk_balanced [DecidableEq L] [DecidableEq I] {e : Encoding L I} (he : e.Exact)
    {τ h : ℕ} {node : ℕ → ℕ → Digest256} : ∀ (k l : ℕ) (is : List ℕ),
    is.Pairwise (· < ·) → l + k ≤ h → h ≤ 64 → (∀ i ∈ is, i < 2 ^ (h - l)) →
    (∀ j < k, ∀ q ∈ is, node (l + j + 1) (q / 2 ^ (j + 1)) =
      keccak256 (digestBytes (node (l + j) (2 * (q / 2 ^ (j + 1)))) ++
        digestBytes (node (l + j) (2 * (q / 2 ^ (j + 1)) + 1)))) →
    ((((walkLevels l k is).flatMap fun (l, is) ↦
        (parentsOf is).map (honestNode e τ h node l)).map Node.gives) ++
      ((walkLevels l k is).flatMap fun (l, is) ↦
        ((parentsOf is).flatMap fun p ↦ (freeChild is p).toList).map (nodeClaim e τ h node l)) ++
      is.map (nodeClaim e τ h node l)).Perm
      (((walkLevels l k is).flatMap fun (l, is) ↦
        (parentsOf is).map (honestNode e τ h node l)).flatMap (Node.takes e) ++
        (parentsOf^[k] is).map (nodeClaim e τ h node (l + k)))
  | 0, l, is, _, _, _, _, _ => by simp [walkLevels]
  | k + 1, l, is, hasc, hk, h64, inside, hash => by
    have below : ∀ p ∈ parentsOf is, p < 2 ^ (h - (l + 1)) := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := inside q hq
      rw [show h - l = h - (l + 1) + 1 by omega, Nat.pow_succ] at this
      omega
    have level := level_balanced he (τ := τ) (h := h) (l := l) (node := node) hasc (by omega)
      (fun p hp ↦ Nat.lt_of_lt_of_le (below p hp) (Nat.pow_le_pow_right (by decide) (by omega)))
      fun p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
        simpa using hash 0 (by omega) q hq
    have rest := walk_balanced he (τ := τ) k (l + 1) (parentsOf is) (parentsOf_pairwise hasc)
      (by omega) h64 below fun j hj p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
        have := hash (j + 1) (by omega) q hq
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show l + 1 + j = l + (j + 1) by omega]
        exact this
    rw [walkLevels, Function.iterate_succ_apply, show l + (k + 1) = l + 1 + k by omega]
    refine List.perm_iff_count.mpr fun c ↦ ?_
    have := level.count_eq c
    have := rest.count_eq c
    simp only [List.flatMap_cons, List.map_append, List.flatMap_append, List.count_append] at *
    omega

/-- One opening balances. Its units, its free claims and its leaves give the claims that its units
and its root take. -/
theorem tree_balanced [DecidableEq L] [DecidableEq I] {e : Encoding L I} (he : e.Exact)
    {t : Tree} {node : ℕ → ℕ → Digest256} (h64 : t.height ≤ 64)
    (inside : ∀ q ∈ t.positions, q < 2 ^ t.height) (nonempty : t.positions ≠ [])
    (leaves : ∀ q ∈ t.positions, node 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes))
    (parents : ∀ k < t.height, ∀ q ∈ t.positions, node (k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (roots : ∀ q ∈ t.positions, node t.height (q / 2 ^ t.height) = t.root) :
    ((((walkLevels 0 t.height (distinctPositions t.positions)).flatMap fun (l, is) ↦
        (parentsOf is).map (honestNode e t.number t.height node l)).map Node.gives) ++
      ((walkLevels 0 t.height (distinctPositions t.positions)).flatMap fun (l, is) ↦
        ((parentsOf is).flatMap fun p ↦ (freeChild is p).toList).map
          (nodeClaim e t.number t.height node l)) ++
      t.leaves e).Perm
      (((walkLevels 0 t.height (distinctPositions t.positions)).flatMap fun (l, is) ↦
        (parentsOf is).map (honestNode e t.number t.height node l)).flatMap (Node.takes e) ++
        [t.rootClaim e]) := by
  have hasc := distinctPositions_pairwise t.positions
  have hmem {q : ℕ} : q ∈ distinctPositions t.positions ↔ q ∈ t.positions := mem_distinctPositions
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ nonempty
  have hleaves : t.leaves e =
      (distinctPositions t.positions).map (nodeClaim e t.number t.height node 0) := by
    refine List.map_congr_left fun q hq ↦ ?_
    simp [nodeClaim, leaves q (hmem.mp hq)]
  have hroot : (parentsOf^[t.height] (distinctPositions t.positions)).map
      (nodeClaim e t.number t.height node (0 + t.height)) = [t.rootClaim e] := by
    rw [top_eq hasc (hmem.mpr hq) fun i hi ↦ inside i (hmem.mp hi)]
    have := roots q hq
    rw [Nat.div_eq_of_lt (inside q hq)] at this
    simp [nodeClaim, Tree.rootClaim, this]
  have walk := walk_balanced he (τ := t.number) (node := node) t.height 0 _ hasc (by omega)
    h64 (fun i hi ↦ by simpa using inside i (hmem.mp hi))
    fun j hj q hq ↦ by simpa using parents j hj q (hmem.mp hq)
  rw [hleaves, ← hroot]
  exact walk

/-! ## The trees -/

/-- Claims that balance for each opening balance together. -/
theorem perm_flatMap_append {α β : Type} [DecidableEq β] {A B C D E : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (A x ++ B x ++ C x).Perm (D x ++ E x)) →
      (xs.flatMap A ++ xs.flatMap B ++ xs.flatMap C).Perm (xs.flatMap D ++ xs.flatMap E)
  | [], _ => .nil
  | x :: xs, h => by
    refine List.perm_iff_count.mpr fun c ↦ ?_
    have := (h x List.mem_cons_self).count_eq c
    have := (perm_flatMap_append fun y hy ↦ h y (List.mem_cons_of_mem x hy)).count_eq c
    simp only [List.flatMap_cons, List.count_append] at *
    omega

/-- Labellings that agree on the siblings of the paths give the same pruned siblings. -/
theorem prunedSiblings_congr {node node' : ℕ → ℕ → Digest256} : ∀ (h l : ℕ) (is : List ℕ),
    (∀ k < h, ∀ q ∈ is, node (l + k) (sibling (q / 2 ^ k)) = node' (l + k) (sibling (q / 2 ^ k))) →
    prunedSiblings node l h is = prunedSiblings node' l h is
  | 0, _, _, _ => rfl
  | h + 1, l, is, agree => by
    have up := prunedSiblings_congr (node := node) (node' := node') h (l + 1) (parentsOf is)
      fun k hk p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
        have := agree (k + 1) (by omega) q hq
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show l + (k + 1) = l + 1 + k by omega] at this
        exact this
    rw [prunedSiblings, prunedSiblings, up]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have := agree 0 (by omega) i (List.mem_filter.mp hi).1
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at this
    rw [this]

end VerifierCircuit.Proof.HashPool
