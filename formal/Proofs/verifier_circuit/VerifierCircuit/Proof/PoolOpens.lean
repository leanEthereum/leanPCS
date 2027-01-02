module

public import VerifierCircuit.Proof.PoolChain
public import VerifierCircuit.Proof.MerklePruned
public import VerifierCircuit.Proof.PoolField

/-!
# A balanced pool opens each of its trees

If the pool balances, the stock reader accepts the pruned opening that `labels` gives for each tree of the pool and
returns the leaves of the tree (`Pool.Balanced.opens`). The proof checks the three conditions of `openWith_pruned` on
`labels` with the facts of `PoolChain`. It assumes nothing about the hash. The encoding of the circuit has the facts
that the proof reads (`Encoding.field_exact`, from the field facts of `PoolField`).

`Witness` holds one pool that satisfies all the hypotheses together, at the encoding of the circuit and at the plain
encoding. It also holds two pools that do not balance. In the first the units of one tree serve the leaf of another
tree, and in the second a free claim takes the place of a unit.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable {L I : Type} [DecidableEq L] [DecidableEq I] {e : Encoding L I} {p : Pool L I}

omit [DecidableEq L] [DecidableEq I] in
/-- The child `i mod 2` of the unit at the index word of `i / 2` is a taken claim at the index word of `i`. -/
private theorem child_mem_takes (he : e.Exact) {n : Node L I} (hn : n ∈ p.nodes) {τ d i : ℕ} (hi : i < 2 ^ 64)
    (hplace : n.place = (e.level τ d, e.index (i / 2))) :
    (⟨e.level τ (d + 1), e.index i, if i % 2 = 0 then n.left else n.right⟩ : Claim L I) ∈ p.takes e := by
  obtain ⟨hl, hx⟩ := Prod.mk.inj hplace
  refine Pool.child_mem hn ?_
  have hi2 : i / 2 < 2 ^ 63 := by omega
  rw [Node.takes, hl, hx, he.below_level, he.child_index _ hi2, he.child_index _ hi2]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [ite_eq_left h, show 2 * (i / 2) + false.toNat = i by simp; omega]
    exact List.mem_cons_self ..
  · rw [ite_eq_right (by omega), show 2 * (i / 2) + true.toNat = i by simp; omega]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem labels_eq {t : Tree} {k i j : ℕ} (hk : k < t.height)
    (hi : i / 2 = j) {n : Node L I}
    (hn : p.nodes.find? (fun n ↦ n.level = e.level t.number (t.height - (k + 1)) ∧ n.index = e.index j) = some n) :
    labels e p.nodes t k i = if i % 2 = 0 then n.left else n.right := by
  rw [labels, ite_eq_left hk, hi, hn]

/-- A balanced pool opens each of its trees. The stock reader accepts the pruned opening that the units give for
a tree of the pool, and returns the leaves of the tree with the paths of the units. -/
theorem Pool.Balanced.opens (he : e.Exact) (balanced : p.Balanced e) (fewNodes : p.nodes.length < 2 ^ 32)
    (numbers : (p.trees.map Tree.number).Nodup) (fewTrees : ∀ t ∈ p.trees, t.number < 2 ^ 31)
    {t : Tree} (ht : t ∈ p.trees) (height : t.height ≤ 64) (positions : ∀ q ∈ t.positions, q < 2 ^ 64)
    {width : ℕ} (shape : ∀ q ∈ t.positions, (t.leafAt q).length = width) (rest : Bytes) :
    Id.run (openWith (m := Id) keccakF1600 t.root t.height width t.positions
        (rest ++ prunedBytes (labels e p.nodes t) t.leafAt t.height t.positions)) =
      some (t.positions.map fun q ↦ ⟨q, t.leafAt q, pathAt (labels e p.nodes t) t.height q⟩, rest) := by
  have inside (q : ℕ) (hq : q ∈ t.positions) : q < 2 ^ t.height :=
    balanced.position_lt he fewNodes fewTrees ht height hq (positions q hq)
  have found (q : ℕ) (hq : q ∈ t.positions) (k : ℕ) (hk : k < t.height) : ∃ n ∈ p.nodes,
      p.nodes.find? (fun n ↦ n.level = e.level t.number (t.height - (k + 1)) ∧
        n.index = e.index (q / 2 ^ (k + 1))) = some n ∧
      n.place = (e.level t.number (t.height - (k + 1)), e.index (q / 2 ^ (k + 1))) := by
    obtain ⟨n, hn, hplace⟩ := balanced.exists_node he fewNodes fewTrees ht height hq (positions q hq)
      (d := t.height - (k + 1)) (by omega)
    rw [show t.height - (t.height - (k + 1)) = k + 1 by omega] at hplace
    have some : (p.nodes.find? fun n ↦ n.level = e.level t.number (t.height - (k + 1)) ∧
        n.index = e.index (q / 2 ^ (k + 1))).isSome :=
      List.find?_isSome.mpr ⟨n, hn, by simpa [Node.place] using hplace⟩
    obtain ⟨n', hfind⟩ := Option.isSome_iff_exists.mp some
    exact ⟨n', List.mem_of_find?_eq_some hfind, hfind, by simpa [Node.place] using List.find?_some hfind⟩
  have hash (q : ℕ) (hq : q ∈ t.positions) (k : ℕ) (hk : k < t.height) {n : Node L I} (hn : n ∈ p.nodes)
      (hplace : n.place = (e.level t.number (t.height - (k + 1)), e.index (q / 2 ^ (k + 1))))
      {c : Claim L I} (hc : c ∈ p.takes e) (hcplace : c.place = n.place) : n.hash = c.digest :=
    congrArg Claim.digest (balanced.give_eq_take he fewNodes fewTrees ht height hq (positions q hq) numbers
      (d := t.height - (k + 1)) (by omega) (Pool.gives_mem_of_node hn) hc
      (by rw [show t.height - (t.height - (k + 1)) = k + 1 by omega]; exact hplace) hcplace)
  refine openWith_pruned (labels e p.nodes t) t.leafAt t.root t.height width t.positions rest shape
    (fun q hq ↦ ?_) (fun k hk q hq ↦ ?_) (fun q _ ↦ by rw [labels, ite_eq_right (lt_irrefl _)])
  · have leaf := Pool.leaf_mem (e := e) ht hq
    rcases Nat.eq_zero_or_pos t.height with h0 | hpos
    · have hq0 : q = 0 := by
        have := inside q hq
        rw [h0] at this
        omega
      rw [labels, ite_eq_right (by omega)]
      have := balanced.give_eq_take he fewNodes fewTrees ht height hq (positions q hq) numbers (d := 0)
        (by omega) leaf (Pool.rootClaim_mem ht) (by simp [Claim.place, h0])
        (by simp [Claim.place, Tree.rootClaim, hq0, h0])
      exact (congrArg Claim.digest this).symm
    · obtain ⟨n, hn, hfind, hplace⟩ := found q hq 0 hpos
      rw [labels_eq hpos (by simp) hfind]
      have take := child_mem_takes he hn (τ := t.number) (d := t.height - 1) (positions q hq)
        (hplace.trans (by simp))
      have := balanced.give_eq_take he fewNodes fewTrees ht height hq (positions q hq) numbers le_rfl leaf take
        (by simp [Claim.place]) (by simp [Claim.place, Nat.sub_add_cancel hpos])
      exact (congrArg Claim.digest this).symm
  · obtain ⟨n, hn, hfind, hplace⟩ := found q hq k hk
    rw [labels_eq hk (by omega) hfind, labels_eq hk (by omega) hfind, ite_eq_left (by omega),
      ite_eq_right (by omega)]
    change labels e p.nodes t (k + 1) (q / 2 ^ (k + 1)) = n.hash
    rcases Nat.lt_or_ge (k + 1) t.height with hk' | hk'
    · obtain ⟨n', hn', hfind', hplace'⟩ := found q hq (k + 1) hk'
      rw [labels_eq hk' (by rw [Nat.div_div_eq_div_mul, ← pow_succ]) hfind']
      have take := child_mem_takes he hn' (i := q / 2 ^ (k + 1))
        (lt_of_le_of_lt (Nat.div_le_self _ _) (positions q hq))
        (hplace'.trans (by rw [Nat.div_div_eq_div_mul, ← pow_succ]))
      refine (hash q hq k hk hn hplace take ?_).symm
      rw [hplace, Claim.place, show t.height - (k + 1 + 1) + 1 = t.height - (k + 1) by omega]
    · replace hk' : k + 1 = t.height := by omega
      rw [labels, ite_eq_right (by omega)]
      refine (hash q hq k hk hn hplace (Pool.rootClaim_mem ht) ?_).symm
      rw [hplace, Tree.rootClaim, Claim.place, ← hk', Nat.sub_self,
        Nat.div_eq_of_lt (by rw [hk']; exact inside q hq)]

/-- The encoding of the circuit has the facts that a balanced pool needs to open its trees. -/
theorem Encoding.field_exact : Encoding.field.Exact where
  below_level τ d := (pow_succ g (2 ^ 32 * τ + d)).symm
  below_injective _ _ := Pool.mul_g_inj
  below_dead := zero_mul g
  level_ne_dead _ _ := pow_ne_zero _ LeanVM.Parameters.g_ne_zero
  level_injective hτ hσ hd hc h := Pool.levelWord_inj (by omega) (by omega) hd hc h
  child_index b hi := by
    cases b
    · exact (add_zero _).trans (Pool.ofBits_mul_g hi)
    · exact Pool.ofBits_mul_g_add hi le_rfl
  index_injective {i j} hi hj h := by
    have := congrArg (fun w : K ↦ w.lane.toNat) (show K.ofBits i = K.ofBits j from h)
    simp only [K.ofBits, UInt64.toNat_ofNat'] at this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-! ## A witness and two rejected pools

One tree of height 2, opened twice at the position 1. The unit `low` at depth 1 hashes the free sibling `sibling` and
the leaf, and the unit `top` at the root hashes `low` and the free sibling `sibling'`. -/

namespace Witness

open LeanVM.Protocol.Compile (distinctPositions distinctPositions_pairwise mem_distinctPositions)

variable {L I : Type} (e : Encoding L I)

def leaf : List K := [K.ofBits 5]
def sibling : Digest256 := #v[1, 2, 3, 4]
def sibling' : Digest256 := #v[5, 6, 7, 8]
def low : Node L I := ⟨e.level 0 1, e.index 0, sibling, keccak256 (leaf.flatMap K.toBytes)⟩
def top : Node L I := ⟨e.level 0 0, e.index 0, (low e).hash, sibling'⟩
def tree (number : ℕ) : Tree := ⟨number, (top e).hash, 2, [1, 1], fun _ ↦ leaf⟩
def frees : List (Claim L I) := [⟨e.level 0 1, e.index 1, sibling'⟩, ⟨e.level 0 2, e.index 0, sibling⟩]
def pool : Pool L I := ⟨[top e, low e], frees e, [], [tree e 0]⟩

private theorem distinct : distinctPositions [1, 1] = [1] := by
  have mem (x : ℕ) : x ∈ distinctPositions [1, 1] ↔ x = 1 := by simp [mem_distinctPositions]
  have sorted := distinctPositions_pairwise [1, 1]
  rcases hl : distinctPositions [1, 1] with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simpa [hl] using (mem 1).mpr rfl
  · rw [(mem a).mp (by simp [hl])]
  · rw [hl, List.pairwise_cons] at sorted
    have := sorted.1 b (by simp)
    rw [(mem a).mp (by simp [hl]), (mem b).mp (by simp [hl])] at this
    omega

/-- The witness balances at the plain encoding. -/
theorem balanced_plain : (pool Encoding.plain).Balanced Encoding.plain := by
  simp only [Pool.Balanced, Pool.gives, Pool.takes, pool, frees, tree, Tree.leaves, Tree.rootClaim, distinct,
    List.map, List.flatMap_cons, List.flatMap_nil, Node.takes, Node.gives, List.append_nil, List.cons_append,
    List.nil_append]
  exact (List.perm_append_singleton _ [_, _, _, _]).symm

/-- The witness balances at the encoding of the circuit. -/
theorem balanced_field : (pool Encoding.field).Balanced Encoding.field := by
  have below0 : Encoding.field.below (Encoding.field.level 0 0) = Encoding.field.level 0 1 := by decide +kernel
  have below1 : Encoding.field.below (Encoding.field.level 0 1) = Encoding.field.level 0 2 := by decide +kernel
  have left : Encoding.field.child (Encoding.field.index 0) false = Encoding.field.index 0 := by decide +kernel
  have right : Encoding.field.child (Encoding.field.index 0) true = Encoding.field.index 1 := by decide +kernel
  simp only [Pool.Balanced, Pool.gives, Pool.takes, pool, frees, tree, top, low, Tree.leaves, Tree.rootClaim,
    distinct, List.map, List.flatMap_cons, List.flatMap_nil, Node.takes, Node.gives, List.append_nil,
    List.cons_append, List.nil_append, below0, below1, left, right]
  exact (List.perm_append_singleton _ [_, _, _, _]).symm

/-- The hypotheses of `Pool.Balanced.opens` hold together at the encoding of the circuit. -/
theorem fits : Encoding.field.Exact ∧ (pool Encoding.field).Balanced Encoding.field ∧
    (pool Encoding.field).nodes.length < 2 ^ 32 ∧
    ((pool Encoding.field).trees.map Tree.number).Nodup ∧ (∀ t ∈ (pool Encoding.field).trees, t.number < 2 ^ 31) ∧
    tree Encoding.field 0 ∈ (pool Encoding.field).trees ∧ (tree Encoding.field 0).height ≤ 64 ∧
    (∀ q ∈ (tree Encoding.field 0).positions, q < 2 ^ 64) ∧ ∀ q ∈ (tree Encoding.field 0).positions,
      ((tree Encoding.field 0).leafAt q).length = 1 :=
  ⟨Encoding.field_exact, balanced_field, by decide, by decide, by simp [pool, tree], by simp [pool], by decide,
    by simp [tree], fun _ _ ↦ rfl⟩

/-- At the plain encoding the stock reader accepts the opening of the witness. -/
theorem opens :
    Id.run (openWith (m := Id) keccakF1600 (top Encoding.plain).hash 2 1 [1, 1]
        (prunedBytes (labels Encoding.plain (pool Encoding.plain).nodes (tree Encoding.plain 0)) (fun _ ↦ leaf) 2
          [1, 1])) =
      some ([1, 1].map fun q ↦ ⟨q, leaf, pathAt (labels Encoding.plain (pool Encoding.plain).nodes
        (tree Encoding.plain 0)) 2 q⟩, []) :=
  balanced_plain.opens (t := tree Encoding.plain 0) (width := 1) Encoding.plain_exact (by decide) (by decide)
    (by simp [pool, tree]) (by simp [pool]) (by decide) (by simp [tree]) (fun _ _ ↦ rfl) []

/-- The units of tree 0 do not serve the leaf of tree 1. -/
theorem mixed_unbalanced :
    ¬ (⟨[top Encoding.plain, low Encoding.plain], frees Encoding.plain, [], [tree Encoding.plain 1]⟩ :
      Pool _ _).Balanced Encoding.plain := by
  intro balanced
  have leaf : (some (1, 2), 1) ∈ (Pool.gives Encoding.plain ⟨[top Encoding.plain, low Encoding.plain],
      frees Encoding.plain, [], [tree Encoding.plain 1]⟩).map Claim.place := by
    simp only [Pool.gives, List.flatMap_cons, List.flatMap_nil, Tree.leaves, tree, distinct]
    decide
  exact absurd ((balanced.map Claim.place).subset leaf) (by decide)

/-- A free claim at the place of the unit `low` leaves the leaf claim with no taker. -/
theorem free_unbalanced :
    ¬ (⟨[top Encoding.plain], ⟨Encoding.plain.level 0 1, Encoding.plain.index 0, (low Encoding.plain).hash⟩ ::
      frees Encoding.plain, [], [tree Encoding.plain 0]⟩ : Pool _ _).Balanced Encoding.plain := by
  intro balanced
  have := balanced.length_eq
  simp only [Pool.gives, Pool.takes, List.flatMap_cons, List.flatMap_nil, Tree.leaves, tree, distinct, frees,
    Node.takes] at this
  simp at this

end Witness

end VerifierCircuit.Proof.HashPool
