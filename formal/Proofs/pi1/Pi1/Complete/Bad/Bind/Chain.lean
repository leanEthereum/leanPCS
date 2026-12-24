-- New here: a sponge chain's calls in the edges: in order, or a broken capacity chain.
module

public import Pi1.Complete.Bad.Hits.Reduce

/-!
# A sponge chain's calls in the edges

A sponge's calls `x_0 → y_0, …, x_n → y_n` chain their capacities: `x_0`'s is the zero state's, `x_(i+1)`'s is
`y_i`'s (absorbing a block keeps lanes `17 … 24`). If every call is an edge of the permutation's edges, either the
last call's input has the capacity of an older edge's output (the call before it is older: the honest point draw's
form in `PointQueried`), or some edge broke a capacity chain (**`CapChain`**: its output's capacity is an older input's
or its own input's, and its input's capacity is an older output's or the zero state's): **`chain_or_capChain`**.
`CapChain` is sparse, `(L + 1) · 2^1088` a given end with `L` older edges (**`sparseLen_capChain`**).
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate

/-- The capacity of the zero state, where a sponge starts. -/
@[irreducible] def capZero : Common.KCap := capOf (Vector.replicate 25 0)

/-- **A broken capacity chain**: the output's capacity is an older edge's input's or the edge's own input's, and the
input's capacity is an older edge's output's or the zero state's. -/
def CapChain : EdgeBad := fun E x y ↦
  ((∃ e ∈ E, capOf y = capOf e.1) ∨ capOf y = capOf x) ∧ ((∃ e ∈ E, capOf x = capOf e.2) ∨ capOf x = capZero)

/-- **The states whose capacity is one of a list's** are at most its length times `2^1088` (`cardLe_capIn` of edges
whose outputs have those capacities). -/
theorem cardLe_capMem (cs : List Common.KCap) : CardLe (fun x ↦ capOf x ∈ cs) (cs.length * 2 ^ 1088) := by
  have h := cardLe_capIn (cs.map fun c ↦ ((default : KeccakState),
    pcsKit.state.symm ((pcsKit.state (default : KeccakState)).1, c)))
  rw [List.length_map] at h
  refine CardLe.of_imp h fun x hx ↦ ⟨_, List.mem_map.mpr ⟨capOf x, hx, rfl⟩, ?_⟩
  show capOf x = (pcsKit.state (pcsKit.state.symm ((pcsKit.state (default : KeccakState)).1, capOf x))).2
  rw [Equiv.apply_symm_apply]

/-- **A broken capacity chain is sparse**: `(L + 1) · 2^1088` of either end, given the other and `L` older edges. -/
theorem sparseLen_capChain : SparseLen CapChain fun L ↦ (L + 1) * 2 ^ 1088 := by
  constructor
  · intro E x
    refine CardLe.of_imp ((cardLe_capMem (capOf x :: E.map fun e ↦ capOf e.1)).mono
      (Nat.mul_le_mul_right _ (by rw [List.length_cons, List.length_map]))) fun y hy ↦ ?_
    rcases hy.1 with ⟨e, he, hc⟩ | hc
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩)
    · rw [hc]
      exact List.mem_cons_self
  · intro E y
    refine CardLe.of_imp ((cardLe_capMem (capZero :: E.map fun e ↦ capOf e.2)).mono
      (Nat.mul_le_mul_right _ (by rw [List.length_cons, List.length_map]))) fun x hx ↦ ?_
    rcases hx.2 with ⟨e, he, hc⟩ | hc
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩)
    · rw [hc]
      exact List.mem_cons_self

/-- An element after position `p` is among the elements older than position `p`. -/
theorem mem_drop_of_lt {α : Type} {F : List α} {p j : ℕ} (hj : j < F.length) (hpj : p < j) :
    F[j] ∈ F.drop (p + 1) := by
  have hj' : j - (p + 1) < (F.drop (p + 1)).length := by rw [List.length_drop]; omega
  have e : (F.drop (p + 1))[j - (p + 1)] = F[j] := by
    rw [List.getElem_drop]
    congr 1
    omega
  exact e ▸ List.getElem_mem hj'

/-- A list is cut at a position. -/
theorem split_at {α : Type} {F : List α} {p : ℕ} (hp : p < F.length) :
    F = F.take p ++ F[p] :: F.drop (p + 1) := by
  conv_lhs => rw [← List.take_append_drop p F]
  rw [List.drop_eq_getElem_cons hp]

/-- **A sponge chain's calls in the edges**: if every call `x_i → y_i` (`i ≤ n`, `n ≥ 1`) is an edge, `x_0` has the zero
state's capacity and `x_(i+1)` has `y_i`'s, then either the last call's input has an older edge's output's capacity,
or some edge broke a capacity chain. -/
theorem chain_or_capChain (F : Common.PermutationEdges KeccakState) (x y : ℕ → KeccakState)
    (n : ℕ) (hn : 0 < n) (hmem : ∀ i ≤ n, (x i, y i) ∈ F) (h0 : capOf (x 0) = capZero)
    (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (y i)) :
    SomeBad CapChain F ∨ ∃ A E', F = A ++ (x n, y n) :: E' ∧ ∃ e ∈ E', capOf (x n) = capOf e.2 := by
  let p : ℕ → ℕ := fun i ↦ F.idxOf (x i, y i)
  have hp : ∀ i ≤ n, p i < F.length := fun i hi ↦ List.idxOf_lt_length_iff.mpr (hmem i hi)
  have hget : ∀ i (hi : i ≤ n), F[p i]'(hp i hi) = (x i, y i) := fun i hi ↦ List.getElem_idxOf (hp i hi)
  by_cases hlast : p n < p (n - 1)
  · right
    refine ⟨F.take (p n), F.drop (p n + 1), ?_, (x (n - 1), y (n - 1)), ?_, ?_⟩
    · have := split_at (hp n le_rfl)
      rwa [hget n le_rfl] at this
    · have := mem_drop_of_lt (hp (n - 1) (by omega)) hlast
      rwa [hget (n - 1) (by omega)] at this
    · have := hstep (n - 1) (by omega)
      rwa [Nat.sub_add_cancel hn] at this
  · left
    have hex : ∃ i, i < n ∧ p i ≤ p (i + 1) := ⟨n - 1, by omega, by rw [Nat.sub_add_cancel hn]; omega⟩
    classical
    let i := Nat.find hex
    have hi : i < n ∧ p i ≤ p (i + 1) := Nat.find_spec hex
    have hmin : ∀ j < i, ¬ (j < n ∧ p j ≤ p (j + 1)) := fun j hj ↦ Nat.find_min hex hj
    have hsplit := split_at (hp i (by omega))
    rw [hget i (by omega)] at hsplit
    rw [hsplit]
    refine someBad_of_split _ ⟨?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hi.2 with hlt | heq
      · left
        refine ⟨(x (i + 1), y (i + 1)), ?_, (hstep i hi.1).symm⟩
        have := mem_drop_of_lt (hp (i + 1) (by omega)) hlt
        rwa [hget (i + 1) (by omega)] at this
      · right
        have e1 := hget i (by omega)
        have e2 := hget (i + 1) (by omega)
        have e3 : F[p i]'(hp i (by omega)) = F[p (i + 1)]'(hp (i + 1) (by omega)) := by
          simp only [heq]
        rw [e1, e2] at e3
        rw [← hstep i hi.1, ← (Prod.mk.inj e3).1]
    · rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · right
        rw [hi0] at hsplit ⊢
        exact h0
      · left
        have hlt : p i < p (i - 1) := by
          have := hmin (i - 1) (by omega)
          rw [Nat.sub_add_cancel hipos] at this
          omega
        refine ⟨(x (i - 1), y (i - 1)), ?_, ?_⟩
        · have := mem_drop_of_lt (hp (i - 1) (by omega)) hlt
          rwa [hget (i - 1) (by omega)] at this
        · have := hstep (i - 1) (by omega)
          rwa [Nat.sub_add_cancel hipos] at this

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.sparseLen_capChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparseLen_capChain

/-- info: 'Pi1.Complete.Bad.chain_or_capChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.chain_or_capChain
