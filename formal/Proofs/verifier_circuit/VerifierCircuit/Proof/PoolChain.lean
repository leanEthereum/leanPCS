module

public import VerifierCircuit.Proof.PoolValues

/-!
# The chain argument of the hash pool

In a balanced pool each claim that a unit gives has a taker, which is a unit, a sink or a root (`Pool.take_cases`).
Along a chain of takers the depth of the level word goes down by one at each unit. A unit above the root of a tree
would need a chain of more units than the pool has (`not_below_root`). So the takers of a unit at depth `d` reach the
root of its tree in `d` steps, and its index word is the word of an index below `2 ^ d` (`index_of_level`). The claims
taken at a node of a tree are then the claim of the root or the child claims of the units at its parent
(`count_root`, `count_succ`).

From a leaf up, each node of its path has a unit (`Pool.Balanced.exists_node`), and the position is below
`2 ^ height` (`Pool.Balanced.position_lt`). From the root down, each node of a path has one taken claim and thus one
given claim (`count_path`). So a second unit at a node cannot balance and two trees do not mix. The given claim at a
node of a path is the taken claim (`Pool.Balanced.give_eq_take`), and no free claim stands at a node of a path
(`Pool.Balanced.free_off_path`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (distinctPositions mem_distinctPositions)

variable {L I : Type} {e : Encoding L I} {p : Pool L I}

/-- The place of a claim, its level word and its index word. -/
def Claim.place (c : Claim L I) : L × I := (c.level, c.index)

/-- The place of the node of a unit. -/
def Node.place (n : Node L I) : L × I := (n.level, n.index)

/-- The level word `m` depths below the level word of depth `d` is the level word of depth `d + m`. -/
theorem Encoding.Exact.iterate_below_level (he : e.Exact) (τ d : ℕ) :
    ∀ m, e.below^[m] (e.level τ d) = e.level τ (d + m)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', he.iterate_below_level τ d m, he.below_level]
    rfl

/-- A unit gives the claim of its node. -/
theorem Pool.gives_mem_of_node {n : Node L I} (hn : n ∈ p.nodes) : n.gives ∈ p.gives e :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hn))

/-- An opened position gives the claim of its leaf. -/
theorem Pool.leaf_mem {t : Tree} (ht : t ∈ p.trees) {q : ℕ} (hq : q ∈ t.positions) :
    (⟨e.level t.number t.height, e.index q, keccak256 ((t.leafAt q).flatMap K.toBytes)⟩ : Claim L I) ∈
      p.gives e :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨q, mem_distinctPositions.mpr hq, rfl⟩⟩)

/-- A unit takes the claims of its children. -/
theorem Pool.child_mem {n : Node L I} (hn : n ∈ p.nodes) {c : Claim L I} (hc : c ∈ n.takes e) :
    c ∈ p.takes e :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨n, hn, hc⟩))

/-- A tree takes the claim of its root. -/
theorem Pool.rootClaim_mem {t : Tree} (ht : t ∈ p.trees) : t.rootClaim e ∈ p.takes e :=
  List.mem_append_right _ (List.mem_map_of_mem ht)

/-- A taken claim is the claim of a child of a unit, a claim at the dead level word, or a claim at the place of a
root. -/
theorem Pool.take_cases {c : Claim L I} (hc : c ∈ p.takes e) :
    (∃ n ∈ p.nodes, ∃ b, e.below n.level = c.level ∧ e.child n.index b = c.index) ∨ c.level = e.dead ∨
      ∃ t ∈ p.trees, c.level = e.level t.number 0 ∧ c.index = e.index 0 := by
  simp only [Pool.takes, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with (⟨n, hn, hc⟩ | ⟨s, -, rfl⟩) | ⟨t, ht, rfl⟩
  · simp only [Node.takes, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ⟨n, hn, false, rfl, rfl⟩
    · exact Or.inl ⟨n, hn, true, rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨t, ht, rfl, rfl⟩)

section Chain

variable [DecidableEq L] [DecidableEq I] (he : e.Exact) (balanced : p.Balanced e) (fewNodes : p.nodes.length < 2 ^ 32)
  (fewTrees : ∀ t ∈ p.trees, t.number < 2 ^ 31)
include he balanced fewNodes fewTrees

omit [DecidableEq I] in
/-- No unit has its children at the depth of a root. Its chain of takers would reach a root after more steps than the
pool has units, and each unit of the chain has a level word of its own. -/
private theorem not_below_root {τ : ℕ} (hτ : τ < 2 ^ 31) {v : Node L I} (hv : v ∈ p.nodes) :
    e.below v.level ≠ e.level τ 0 := by
  intro hv0
  have reach : ∀ m ≤ p.nodes.length, ∃ n ∈ p.nodes, e.below^[m + 1] n.level = e.level τ 0 := by
    intro m hm
    induction m with
    | zero => exact ⟨v, hv, hv0⟩
    | succ m ih =>
      obtain ⟨n, hn, hreach⟩ := ih (by omega)
      rcases Pool.take_cases (balanced.subset (Pool.gives_mem_of_node hn)) with
        ⟨w, hw, -, hbelow, -⟩ | hdead | ⟨t, ht, hroot, -⟩
      · refine ⟨w, hw, ?_⟩
        rw [Function.iterate_succ_apply, hbelow]
        exact hreach
      · rw [show n.level = e.dead from hdead, Function.iterate_fixed he.below_dead] at hreach
        exact (he.level_ne_dead τ 0 hreach.symm).elim
      · rw [show n.level = _ from hroot, he.iterate_below_level] at hreach
        have := (he.level_injective (fewTrees t ht) hτ (by omega) (by omega) hreach).2
        omega
  have offset {ℓ : L} {a b : ℕ} (hab : a ≤ b) (hb : b - a < 2 ^ 32) (ha : e.below^[a] ℓ = e.level τ 0)
      (hb' : e.below^[b] ℓ = e.level τ 0) : a = b := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
    rw [Function.iterate_add_apply, ha, he.iterate_below_level] at hb'
    have := (he.level_injective hτ hτ (by omega) (by omega) hb').2
    omega
  have pick (m : ℕ) : ∃ ℓ : L, m ≤ p.nodes.length →
      ℓ ∈ p.nodes.map Node.level ∧ e.below^[m + 1] ℓ = e.level τ 0 := by
    by_cases hm : m ≤ p.nodes.length
    · obtain ⟨n, hn, h⟩ := reach m hm
      exact ⟨n.level, fun _ ↦ ⟨List.mem_map_of_mem hn, h⟩⟩
    · exact ⟨v.level, fun h ↦ absurd h hm⟩
  choose f hf using pick
  have injective : ∀ a ∈ List.range (p.nodes.length + 1), ∀ b ∈ List.range (p.nodes.length + 1),
      f a = f b → a = b := by
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have ha' := (hf a (by omega)).2
    have hb' := (hf b (by omega)).2
    rw [hab] at ha'
    rcases le_total a b with h | h
    · have := offset (Nat.succ_le_succ h) (by omega) ha' hb'
      omega
    · have := offset (Nat.succ_le_succ h) (by omega) hb' ha'
      omega
  have sub : (List.range (p.nodes.length + 1)).map f ⊆ p.nodes.map Node.level := by
    intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hℓ
    exact (hf m (by rw [List.mem_range] at hm; omega)).1
  have := ((List.nodup_range.map_on injective).subperm sub).length_le
  simp only [List.length_map, List.length_range] at this
  omega

/-- A unit at depth `d` has the index word of an index below `2 ^ d`. Its takers reach the root of its tree in
`d` steps, and the root takes the index word of 0. -/
private theorem index_of_level {τ : ℕ} (hτ : τ < 2 ^ 31) :
    ∀ d ≤ 63, ∀ n ∈ p.nodes, n.level = e.level τ d → ∃ j < 2 ^ d, n.index = e.index j
  | 0, _, n, hn, hlevel => by
    rcases Pool.take_cases (balanced.subset (Pool.gives_mem_of_node hn)) with
      ⟨w, hw, -, hbelow, -⟩ | hdead | ⟨t, ht, -, hindex⟩
    · exact absurd (hbelow.trans hlevel) (not_below_root he balanced fewNodes fewTrees hτ hw)
    · exact absurd (hlevel.symm.trans hdead) (he.level_ne_dead τ 0)
    · exact ⟨0, by omega, hindex⟩
  | d + 1, hd, n, hn, hlevel => by
    rcases Pool.take_cases (balanced.subset (Pool.gives_mem_of_node hn)) with
      ⟨w, hw, b, hbelow, hchild⟩ | hdead | ⟨t, ht, hroot, -⟩
    · have hw' : w.level = e.level τ d :=
        he.below_injective (by rw [he.below_level]; exact hbelow.trans hlevel)
      obtain ⟨j, hj, hwi⟩ := index_of_level hτ d (by omega) w hw hw'
      have hj63 : j < 2 ^ 63 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
      refine ⟨2 * j + b.toNat, ?_, ?_⟩
      · have := Bool.toNat_le b
        rw [pow_succ]
        omega
      · rw [← he.child_index b hj63, ← hwi]
        exact hchild.symm
    · exact absurd (hlevel.symm.trans hdead) (he.level_ne_dead τ (d + 1))
    · have := (he.level_injective hτ (fewTrees t ht) (by omega) (by omega) (hlevel.symm.trans hroot)).2
      omega

/-- A unit with a child at depth `k + 1` and index `i` is the unit at the parent, depth `k` and index `i / 2`. -/
private theorem parent_of_child {τ k i : ℕ} (hτ : τ < 2 ^ 31) (hk : k ≤ 63) (hi : i < 2 ^ 64) {n : Node L I}
    (hn : n ∈ p.nodes) {b : Bool} (hbelow : e.below n.level = e.level τ (k + 1))
    (hchild : e.child n.index b = e.index i) :
    n.place = (e.level τ k, e.index (i / 2)) ∧ i < 2 ^ (k + 1) ∧ b.toNat = i % 2 := by
  have hl : n.level = e.level τ k := he.below_injective (by rw [he.below_level]; exact hbelow)
  obtain ⟨j, hj, hidx⟩ := index_of_level he balanced fewNodes fewTrees hτ k hk n hn hl
  have hj63 : j < 2 ^ 63 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
  have hb := Bool.toNat_le b
  rw [hidx, he.child_index b hj63] at hchild
  have hji : 2 * j + b.toNat = i :=
    he.index_injective (by omega) hi hchild
  refine ⟨?_, by rw [pow_succ]; omega, by omega⟩
  rw [Node.place, hl, hidx, show i / 2 = j by omega]

private theorem take_at_succ {c : Claim L I} (hc : c ∈ p.takes e) {τ k i : ℕ} (hτ : τ < 2 ^ 31) (hk : k ≤ 63)
    (hi : i < 2 ^ 64) (hplace : c.place = (e.level τ (k + 1), e.index i)) :
    i < 2 ^ (k + 1) ∧ ∃ n ∈ p.nodes, n.place = (e.level τ k, e.index (i / 2)) := by
  obtain ⟨hl, hx⟩ := Prod.mk.inj hplace
  rcases Pool.take_cases hc with ⟨n, hn, b, hbelow, hchild⟩ | hdead | ⟨t, ht, hroot, -⟩
  · obtain ⟨hplace, hlt, -⟩ := parent_of_child he balanced fewNodes fewTrees hτ hk hi hn
      (hbelow.trans hl) (hchild.trans hx)
    exact ⟨hlt, n, hn, hplace⟩
  · exact absurd (hl.symm.trans hdead) (he.level_ne_dead τ (k + 1))
  · have := (he.level_injective hτ (fewTrees t ht) (by omega) (by omega) (hl.symm.trans hroot)).2
    omega

omit [DecidableEq I] in
private theorem take_at_root {c : Claim L I} (hc : c ∈ p.takes e) {τ i : ℕ} (hτ : τ < 2 ^ 31) (hi : i < 2 ^ 64)
    (hplace : c.place = (e.level τ 0, e.index i)) : i = 0 := by
  obtain ⟨hl, hx⟩ := Prod.mk.inj hplace
  rcases Pool.take_cases hc with ⟨n, hn, -, hbelow, -⟩ | hdead | ⟨t, -, -, hindex⟩
  · exact absurd (hbelow.trans hl) (not_below_root he balanced fewNodes fewTrees hτ hn)
  · exact absurd (hl.symm.trans hdead) (he.level_ne_dead τ 0)
  · exact he.index_injective hi (by omega) (hx.symm.trans hindex)

/-- The claims taken at depth `k + 1` and index `i` are the child claims of the units at depth `k` and index
`i / 2`, one for each unit. -/
private theorem count_succ {τ k i : ℕ} (hτ : τ < 2 ^ 31) (hk : k ≤ 63) (hi : i < 2 ^ 64) :
    (p.takes e).countP (fun c ↦ c.place = (e.level τ (k + 1), e.index i)) =
      p.nodes.countP (fun n ↦ n.place = (e.level τ k, e.index (i / 2))) := by
  have children : ∀ n ∈ p.nodes, (n.takes e).countP (fun c ↦ c.place = (e.level τ (k + 1), e.index i)) =
      if n.place = (e.level τ k, e.index (i / 2)) then 1 else 0 := by
    intro n hn
    split
    · next hpl =>
      obtain ⟨hl, hx⟩ := Prod.mk.inj hpl
      have hi2 : i / 2 < 2 ^ 63 := by omega
      have same {j : ℕ} (hj : j < 2 ^ 64) : e.index j = e.index i ↔ j = i :=
        ⟨he.index_injective hj hi, fun h ↦ h ▸ rfl⟩
      simp only [Node.takes, Claim.place, hl, hx, he.below_level, he.child_index _ hi2,
        List.countP_cons, List.countP_nil, Prod.mk.injEq, true_and, decide_eq_true_eq, Bool.toNat_false,
        Bool.toNat_true, same (show 2 * (i / 2) + 0 < 2 ^ 64 by omega),
        same (show 2 * (i / 2) + 1 < 2 ^ 64 by omega)]
      split_ifs <;> omega
    · next hpl =>
      refine List.countP_eq_zero.mpr fun c hc hat ↦ hpl ?_
      obtain ⟨hl, hx⟩ := Prod.mk.inj (of_decide_eq_true hat)
      simp only [Node.takes, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact (parent_of_child he balanced fewNodes fewTrees hτ hk hi hn hl hx).1
      · exact (parent_of_child he balanced fewNodes fewTrees hτ hk hi hn hl hx).1
  have flat : ∀ l : List (Node L I), (∀ n ∈ l, (n.takes e).countP
      (fun c ↦ c.place = (e.level τ (k + 1), e.index i)) =
        if n.place = (e.level τ k, e.index (i / 2)) then 1 else 0) →
      (l.flatMap (Node.takes e)).countP (fun c ↦ c.place = (e.level τ (k + 1), e.index i)) =
        l.countP (fun n ↦ n.place = (e.level τ k, e.index (i / 2))) := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons n l ih =>
      intro h
      rw [List.flatMap_cons, List.countP_append, h n (List.mem_cons_self ..),
        ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm), List.countP_cons]
      split <;> simp_all [Nat.add_comm]
  rw [Pool.takes, List.countP_append, List.countP_append, flat p.nodes children,
    (List.countP_eq_zero (l := List.map _ p.sinks)).mpr ?sinks,
    (List.countP_eq_zero (l := p.trees.map (Tree.rootClaim e))).mpr ?roots, Nat.add_zero]
  case roots =>
    intro c hc hat
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (he.level_injective (fewTrees t ht) hτ (by omega) (by omega)
      (Prod.mk.inj (of_decide_eq_true hat)).1).2
    omega
  case sinks =>
    intro c hc hat
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    exact he.level_ne_dead τ (k + 1) (Prod.mk.inj (of_decide_eq_true hat)).1.symm

/-- The place of the root of a tree has one taken claim, the claim of its root. -/
private theorem count_root (numbers : (p.trees.map Tree.number).Nodup) {t : Tree} (ht : t ∈ p.trees) :
    (p.takes e).countP (fun c ↦ c.place = (e.level t.number 0, e.index 0)) = 1 := by
  rw [Pool.takes, List.countP_append, List.countP_append, List.countP_eq_zero.mpr, List.countP_eq_zero.mpr,
    List.countP_map]
  · have same : ∀ s ∈ p.trees, decide ((s.rootClaim e).place = (e.level t.number 0, e.index 0)) =
        decide (s.number = t.number) := by
      intro s hs
      refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [Tree.rootClaim, Claim.place, h]⟩
      exact (he.level_injective (fewTrees s hs) (fewTrees t ht) (by omega) (by omega)
        (Prod.mk.inj h).1).1
    have count := List.count_eq_one_of_mem numbers (List.mem_map_of_mem (f := Tree.number) ht)
    rw [List.count_eq_countP, List.countP_map] at count
    rw [List.countP_congr fun s hs ↦ by rw [Function.comp_apply, same s hs], Nat.zero_add, ← count]
    exact List.countP_congr fun s _ ↦ by simp
  · intro c hc hat
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    exact he.level_ne_dead t.number 0 (Prod.mk.inj (of_decide_eq_true hat)).1.symm
  · intro c hc hat
    obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp hc
    have hl := (Prod.mk.inj (of_decide_eq_true hat)).1
    simp only [Node.takes, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact not_below_root he balanced fewNodes fewTrees (fewTrees t ht) hn hl
    · exact not_below_root he balanced fewNodes fewTrees (fewTrees t ht) hn hl

variable {t : Tree} (ht : t ∈ p.trees) (height : t.height ≤ 64) {q : ℕ} (hq : q ∈ t.positions)
  (hq64 : q < 2 ^ 64)
include ht height hq hq64

/-- The opened positions of a balanced pool are inside their trees. -/
theorem Pool.Balanced.position_lt : q < 2 ^ t.height := by
  have leaf := balanced.subset (Pool.leaf_mem ht hq)
  rcases hh : t.height with _ | k
  · have := take_at_root he balanced fewNodes fewTrees leaf (fewTrees t ht) hq64 (by rw [← hh]; rfl)
    omega
  · exact (take_at_succ he balanced fewNodes fewTrees leaf (fewTrees t ht) (by omega) hq64
      (by rw [← hh]; rfl)).1

/-- Each node of the path of an opened position has a unit. From the leaf up, the given claim of each node has a
taker, the unit at its parent. -/
theorem Pool.Balanced.exists_node {d : ℕ} (hd : d < t.height) :
    ∃ n ∈ p.nodes, n.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d))) := by
  have up : ∀ k < t.height, ∃ n ∈ p.nodes,
      n.place = (e.level t.number (t.height - (k + 1)), e.index (q / 2 ^ (k + 1))) := by
    intro k hk
    induction k with
    | zero =>
      have leaf := balanced.subset (Pool.leaf_mem ht hq)
      have := (take_at_succ he balanced fewNodes fewTrees leaf (fewTrees t ht) (k := t.height - 1) (by omega)
        hq64 (by rw [show t.height - 1 + 1 = t.height by omega]; rfl)).2
      simpa using this
    | succ k ih =>
      obtain ⟨n, hn, hplace⟩ := ih (by omega)
      have hlt : q / 2 ^ (k + 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq64
      obtain ⟨-, n', hn', hplace'⟩ := take_at_succ he balanced fewNodes fewTrees
        (balanced.subset (Pool.gives_mem_of_node hn)) (fewTrees t ht) (k := t.height - (k + 2)) (by omega) hlt
        (by rw [show t.height - (k + 2) + 1 = t.height - (k + 1) by omega]; exact hplace)
      refine ⟨n', hn', ?_⟩
      rw [hplace', Nat.div_div_eq_div_mul, ← pow_succ]
  obtain ⟨n, hn, hplace⟩ := up (t.height - 1 - d) (by omega)
  refine ⟨n, hn, ?_⟩
  rw [hplace, show t.height - (t.height - 1 - d + 1) = d by omega,
    show t.height - 1 - d + 1 = t.height - d by omega]

/-- From the root down, each node of the path of an opened position has one taken claim. It is the claim of the root
or the child claim of the one unit at its parent. -/
private theorem count_path (numbers : (p.trees.map Tree.number).Nodup) :
    ∀ d ≤ t.height, (p.takes e).countP
      (fun c ↦ c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) = 1
  | 0, _ => by
    have hlt := balanced.position_lt he fewNodes fewTrees ht height hq hq64
    rw [Nat.sub_zero, Nat.div_eq_of_lt hlt]
    exact count_root he balanced fewNodes fewTrees numbers ht
  | d + 1, hd => by
    have hlt : q / 2 ^ (t.height - (d + 1)) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq64
    rw [count_succ he balanced fewNodes fewTrees (fewTrees t ht) (by omega) hlt, Nat.div_div_eq_div_mul,
      ← pow_succ, show t.height - (d + 1) + 1 = t.height - d by omega]
    have above := count_path numbers d (by omega)
    have gives : p.nodes.countP (fun n ↦ n.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) ≤
        (p.gives e).countP (fun c ↦ c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) := by
      rw [Pool.gives, List.countP_append, List.countP_append, List.countP_map]
      have same : p.nodes.countP
          ((fun c ↦ decide (c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d))))) ∘ Node.gives) =
          p.nodes.countP (fun n ↦ n.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) := rfl
      omega
    rw [balanced.countP_eq, above] at gives
    obtain ⟨n, hn, hplace⟩ := balanced.exists_node he fewNodes fewTrees ht height hq hq64 (d := d) (by omega)
    have : 0 < p.nodes.countP (fun n ↦ n.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) :=
      List.countP_pos_iff.mpr ⟨n, hn, decide_eq_true hplace⟩
    omega

/-- At a node of the path of an opened position the given claim is the taken claim. -/
theorem Pool.Balanced.give_eq_take (numbers : (p.trees.map Tree.number).Nodup) {d : ℕ} (hd : d ≤ t.height)
    {c c' : Claim L I} (hc : c ∈ p.gives e) (hc' : c' ∈ p.takes e)
    (hplace : c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) (hplace' : c'.place = c.place) :
    c = c' := by
  have count := count_path he balanced fewNodes fewTrees ht height hq hq64 numbers d hd
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at count
  obtain ⟨a, ha⟩ := count
  have hc'a : c' = a := List.mem_singleton.mp (ha ▸ List.mem_filter.mpr ⟨hc', by simpa [hplace'] using hplace⟩)
  have hga := (balanced.filter _).trans (List.Perm.of_eq ha)
  rw [List.perm_singleton] at hga
  exact (List.mem_singleton.mp (hga ▸ List.mem_filter.mpr ⟨hc, by simpa using hplace⟩)).trans hc'a.symm

/-- No free claim has the place of a node of the path of an opened position. A unit or the leaf gives the one claim
there, so a free claim cannot stand in for a unit or a leaf, and a second leaf claim of an opened position cannot
balance. -/
theorem Pool.Balanced.free_off_path (numbers : (p.trees.map Tree.number).Nodup) {d : ℕ} (hd : d ≤ t.height)
    {c : Claim L I} (hc : c ∈ p.frees) : c.place ≠ (e.level t.number d, e.index (q / 2 ^ (t.height - d))) := by
  intro hplace
  have count := count_path he balanced fewNodes fewTrees ht height hq hq64 numbers d hd
  rw [← balanced.countP_eq, Pool.gives, List.countP_append, List.countP_append] at count
  have free : 0 < p.frees.countP (fun c ↦ c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) :=
    List.countP_pos_iff.mpr ⟨c, hc, decide_eq_true hplace⟩
  rcases Nat.lt_or_ge d t.height with hlt | hge
  · obtain ⟨n, hn, hn'⟩ := balanced.exists_node he fewNodes fewTrees ht height hq hq64 hlt
    have : 0 < (p.nodes.map Node.gives).countP
        (fun c ↦ c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) :=
      List.countP_pos_iff.mpr ⟨n.gives, List.mem_map_of_mem hn, decide_eq_true hn'⟩
    omega
  · have : 0 < (p.trees.flatMap (Tree.leaves e)).countP
        (fun c ↦ c.place = (e.level t.number d, e.index (q / 2 ^ (t.height - d)))) :=
      List.countP_pos_iff.mpr ⟨_, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr
        ⟨q, mem_distinctPositions.mpr hq, rfl⟩⟩, by simp [Claim.place, show d = t.height by omega]⟩
    omega

end Chain

end VerifierCircuit.Proof.HashPool
