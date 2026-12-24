-- New here: a collision of recorded calls as a bad edge of the binding.
module

public import Pi1.Complete.Bad.Bus.Unique.Sponge

/-!
# Collisions of recorded calls

An input is **recorded** if it has an edge (`Recorded`); its **older edges** are those after its first edge
(`olderOf`), and it is a **sponge's input there** (`SpongeOK`) if its capacity is the zero state's or the output's of
one of them (`SpongeIn`, `Bus.Coll`).

* **`chain_spongeOK`**: every call of a recorded sponge chain (the first of the zero state's capacity, each next of
  the previous output's) is a sponge's input at its edge, unless some edge is a binding collision (`BindColl`): if a
  call's edge is newer than the next call's, its output repeats an older input's capacity.
* **`someBad_of_coll`**: two distinct recorded calls, each a sponge's input or after a collision, whose outputs agree
  on their digest part or on their capacity, make some edge a binding collision: the newer one's output repeats the
  older one's.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- **An input with an edge.** -/
def Recorded (E : PermutationEdges KeccakState) (x : KeccakState) : Prop := ∃ y, forwardLookup E x = some y

/-- **The edges older than an input's first edge** (all of them if it has none). -/
def olderOf : PermutationEdges KeccakState → KeccakState → PermutationEdges KeccakState
  | [], _ => []
  | (a, _) :: E, x => if a = x then E else olderOf E x

/-- **A sponge's input at its edge**: its capacity is the zero state's or the output's of an older edge. -/
def SpongeOK (E : PermutationEdges KeccakState) (x : KeccakState) : Prop := SpongeIn (olderOf E x) x

/-- **An input's first edge splits the edges**, its older edges after it. -/
theorem split_first : ∀ (E : PermutationEdges KeccakState) (x y : KeccakState), forwardLookup E x = some y →
    ∃ A : PermutationEdges KeccakState, E = A ++ (x, y) :: olderOf E x
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup] at h
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte, Option.some.injEq] at h
      subst h hax
      exact ⟨[], by simp [olderOf]⟩
    · simp only [hax, ↓reduceIte] at h
      obtain ⟨A, hA⟩ := split_first E x y h
      refine ⟨(a, b) :: A, ?_⟩
      simp only [olderOf, hax, ↓reduceIte, List.cons_append]
      exact congrArg _ hA

/-- **A bad edge at a split is some bad edge.** -/
theorem someBad_at {B : EdgeBad} (x y : KeccakState) (E' : PermutationEdges KeccakState) (h : B E' x y) :
    ∀ A : PermutationEdges KeccakState, SomeBad B (A ++ (x, y) :: E')
  | [] => Or.inl h
  | (_, _) :: A => Or.inr (someBad_at x y E' h A)

/-- **Of two distinct recorded inputs, one's edge is older than the other's first edge.** -/
theorem older_or : ∀ (E : PermutationEdges KeccakState) {x x' y y' : KeccakState},
    forwardLookup E x = some y → forwardLookup E x' = some y' → x ≠ x' →
      (x', y') ∈ olderOf E x ∨ (x, y) ∈ olderOf E x'
  | [], _, _, _, _, h, _, _ => by simp [forwardLookup] at h
  | (a, b) :: E, x, x', y, y', h, h', hne => by
    simp only [forwardLookup] at h h'
    by_cases hax : a = x
    · subst hax
      simp only [hne, ↓reduceIte] at h'
      left
      simp only [olderOf, ↓reduceIte]
      exact mem_of_forwardLookup E x' y' h'
    · simp only [hax, ↓reduceIte] at h
      by_cases hax' : a = x'
      · subst hax'
        right
        simp only [olderOf, ↓reduceIte]
        exact mem_of_forwardLookup E x y h
      · simp only [hax', ↓reduceIte] at h'
        simp only [olderOf, hax, hax', ↓reduceIte]
        exact older_or E h h' hne

/-- A recorded input's value at the edges' function is its edge's output. -/
theorem lookup_gOf {E : PermutationEdges KeccakState} {x : KeccakState} (h : Recorded E x) :
    forwardLookup E x = some (gOf E x) := by
  obtain ⟨y, hy⟩ := h
  rw [gOf_agrees E x y hy, hy]

/-- **A collision of two recorded calls is a binding collision**: two distinct recorded inputs, each a sponge's input
at its edge (or some edge already bad), whose outputs agree on their digest part or their capacity. -/
theorem someBad_of_coll {E : PermutationEdges KeccakState} {x x' : KeccakState} (hx : Recorded E x)
    (hx' : Recorded E x') (hne : x ≠ x') (hs : SpongeOK E x ∨ SomeBad BindColl E)
    (hs' : SpongeOK E x' ∨ SomeBad BindColl E)
    (hc : digestPart (gOf E x) = digestPart (gOf E x') ∨ capOf (gOf E x) = capOf (gOf E x')) :
    SomeBad BindColl E := by
  have hl := lookup_gOf hx
  have hl' := lookup_gOf hx'
  -- the newer one's output repeats the older one's
  have key : ∀ {u v : KeccakState}, forwardLookup E u = some (gOf E u) → (SpongeOK E u ∨ SomeBad BindColl E) →
      (v, gOf E v) ∈ olderOf E u →
      (digestPart (gOf E u) = digestPart (gOf E v) ∨ capOf (gOf E u) = capOf (gOf E v)) →
      SomeBad BindColl E := by
    intro u v hu hsu hmem hcuv
    rcases hsu with hsu | hb
    · obtain ⟨A, hA⟩ := split_first E u _ hu
      rw [hA]
      refine someBad_at u (gOf E u) _ ⟨hsu, ?_⟩ A
      rcases hcuv with hd | hc
      · left
        refine List.mem_flatMap.mpr ⟨(v, gOf E v), hmem, ?_⟩
        rw [hd]
        exact List.mem_cons_self ..
      · right
        refine List.mem_flatMap.mpr ⟨(v, gOf E v), hmem, ?_⟩
        rw [hc]
        simp [capsOfEdge]
    · exact hb
  rcases older_or E hl hl' hne with h | h
  · exact key hl hs h hc
  · exact key hl' hs' h (hc.imp Eq.symm Eq.symm)

/-- **A recorded sponge chain's calls are sponge inputs at their edges**, or some edge is a binding collision: the
calls `x_0 … x_n`, `x_0` of the zero state's capacity, `x_(i+1)` of `x_i`'s output's. -/
theorem chain_spongeOK {E : PermutationEdges KeccakState} (x : ℕ → KeccakState) (n : ℕ)
    (hrec : ∀ i ≤ n, Recorded E (x i)) (h0 : capOf (x 0) = capZero)
    (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (gOf E (x i))) :
    ∀ i ≤ n, SpongeOK E (x i) ∨ SomeBad BindColl E
  | 0, _ => Or.inl (Or.inl h0)
  | i + 1, hi => by
    have ih := chain_spongeOK x n hrec h0 hstep i (by omega)
    by_cases he : x (i + 1) = x i
    · rw [he]; exact ih
    · have hl := lookup_gOf (hrec i (by omega))
      have hl' := lookup_gOf (hrec (i + 1) hi)
      rcases older_or E hl hl' (Ne.symm he) with h | h
      · -- `x_i`'s edge is newer: its output repeats `x_(i+1)`'s input capacity
        right
        rcases ih with ih | hb
        · obtain ⟨A, hA⟩ := split_first E (x i) _ hl
          rw [hA]
          refine someBad_at (x i) (gOf E (x i)) _ ⟨ih, Or.inr ?_⟩ A
          refine List.mem_flatMap.mpr ⟨(x (i + 1), gOf E (x (i + 1))), h, ?_⟩
          rw [← hstep i (by omega)]
          simp [capsOfEdge]
        · exact hb
      · -- `x_i`'s edge is older: `x_(i+1)` has an older output's capacity
        left
        exact Or.inr ⟨(x i, gOf E (x i)), h, hstep i (by omega)⟩

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.someBad_of_coll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.someBad_of_coll

/-- info: 'Pi1.Complete.Bad.chain_spongeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.chain_spongeOK
