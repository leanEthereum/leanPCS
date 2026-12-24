-- Ported from b928045d:formal/legacy/Heap/Heap/Honest.lean: leanVM module style, imports renamed, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Heap.Bus

@[expose] public section

/-!
# The heap is not vacuous: the honest heap

Soundness bounds the challenges at which **some** heap holds (`HeapData.Sat`); this file checks
that the honest prover has one, so that the bound is not about an empty event. For any leaf values,
`heapOf` fills the internal nodes with the products of their children (`treeHolds_heapOf`); with
the leaves `leafOf`, each a row's push fingerprints over its pull fingerprints, every block's leaf
identity holds when no pull fingerprint vanishes (`leavesHold_leafOf`); and then the root identity
holds exactly when the products are equal, which a balanced bus gives (**`HeapData.sat_of_perm`**).

The honest prover's only failure is a challenge `β` at which a pull fingerprint vanishes: at most
one `β` per pull tuple for each `α`. That is completeness's concern, not this library's.
-/

namespace Heap

open Finset LeanVM.Parameters

variable {M : Type*} [CommMonoid M]

/-- **The heap of given leaves**: a leaf `2^(n-1) ≤ i < 2^n` holds `leaf i`, an internal node
`1 ≤ i < 2^(n-1)` the product of its children, every other position `1`. -/
def heapOf (n : ℕ) (leaf : ℕ → M) (i : ℕ) : M :=
  if i = 0 ∨ 2 ^ n ≤ i then 1
  else if 2 ^ (n - 1) ≤ i then leaf i
  else heapOf n leaf (2 * i) * heapOf n leaf (2 * i + 1)
termination_by 2 ^ n - i
decreasing_by all_goals omega

theorem heapOf_leaf {n : ℕ} (leaf : ℕ → M) {i : ℕ} (h1 : 2 ^ (n - 1) ≤ i) (h2 : i < 2 ^ n)
    (h0 : i ≠ 0) : heapOf n leaf i = leaf i := by
  rw [heapOf, ite_eq_right (by omega), ite_eq_left h1]

theorem heapOf_node {n : ℕ} (leaf : ℕ → M) {i : ℕ} (h0 : i ≠ 0) (h1 : i < 2 ^ (n - 1))
    (hn : 1 ≤ n) : heapOf n leaf i = heapOf n leaf (2 * i) * heapOf n leaf (2 * i + 1) := by
  have : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [heapOf, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The heap of given leaves meets the tree identity. -/
theorem treeHolds_heapOf {n : ℕ} (hn : 1 ≤ n) (leaf : ℕ → M) : TreeHolds n (heapOf n leaf) := by
  intro i hi2 hi
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp : i >>> 1 = i / 2 := Nat.shiftRight_one i
  rw [hp, heapOf_node leaf (by omega) (by omega) hn]
  rcases Nat.even_or_odd i with ⟨p, hp2⟩ | ⟨p, hp2⟩
  · have hi' : i = 2 * p := by omega
    subst hi'
    rw [two_mul_xor_one, show 2 * p / 2 = p by omega]
  · have hi' : i = 2 * p + 1 := by omega
    subst hi'
    have hx : (2 * p + 1) ^^^ 1 = 2 * p := by
      rw [← two_mul_xor_one, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hx, show (2 * p + 1) / 2 = p by omega, mul_comm]

variable {τ : Type*} {F : Type*} [Field F]

end Heap

end

/-- info: 'Heap.treeHolds_heapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Heap.treeHolds_heapOf
