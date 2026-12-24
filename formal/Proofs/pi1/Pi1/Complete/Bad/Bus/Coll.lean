-- New here: the binding's collision events on the permutation's edges, counted.
module

public import Pi1.Complete.Bad.Bind.Chain

/-!
# The binding's collisions

The bus draw's message binds `C1`'s root to a trace through leanPCS's Merkle tree of SHAKE256-320 calls and through the
Keccak-256 call of the bus draw. The binding fails only at an edge that confuses a digest or a capacity with an older
edge's (**`BindColl`**): its input is a sponge's input (its capacity the zero state's or an older output's,
`SpongeIn`), and its output's digest part (the first `40` bytes of the rate, `digestPart`) is an older output's digest
part or a `40`-byte window of an older input at offset `0`, `40` (a node's children) or `56` (the bus message's root),
or its output's capacity is an older edge's input's or output's.

**`sparseLen_bindColl`**: given `L` older edges, an input leaves at most `4L · 2^1280 + 2L · 2^1088` bad outputs (the
`40`-byte digest part fixed among `4L` values, the capacity among `2L`), and an output at most `(L + 1) · 2^1088` bad
inputs, and none with no older edge: `L · (2^1282 + 2^1089)` in all.
-/

@[expose] public section

set_option exponentiation.threshold 2048

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Sound.Rate

/-- **An output's digest part**: the first `40` bytes of its rate, on the kit's lanes (the SHAKE256-320 digest of the
call that ends a hash). -/
def digestPart (y : KeccakState) : Common.DigestBytes320 := (pcsKit.state y).1.1

/-- **A `40`-byte window of an input's rate**, at byte `o`. -/
def windowAt (x : KeccakState) (o : ℕ) : List UInt8 := ((Spec.rateBytes x).drop o).take 40

/-- **The digests an edge holds**: its output's digest part, and its input's windows at `0`, `40` (a Merkle node's
children) and `56` (the bus message's root). -/
def digestsOf (e : KeccakState × KeccakState) : List (List UInt8) :=
  [(digestPart e.2).toList, windowAt e.1 0, windowAt e.1 40, windowAt e.1 56]

/-- **The capacities an edge holds**: its input's and its output's. -/
def capsOfEdge (e : KeccakState × KeccakState) : List Common.KCap := [capOf e.1, capOf e.2]

/-- **A sponge's input**: its capacity is the zero state's or an older output's. -/
def SpongeIn (E : Common.PermutationEdges KeccakState) (x : KeccakState) : Prop :=
  capOf x = capZero ∨ ∃ e ∈ E, capOf x = capOf e.2

/-- **The binding's collision**: a sponge's input whose output's digest part is one an older edge holds, or whose
output's capacity is one an older edge holds. -/
def BindColl : EdgeBad := fun E x y ↦
  SpongeIn E x ∧ ((digestPart y).toList ∈ E.flatMap digestsOf ∨ capOf y ∈ E.flatMap capsOfEdge)

open Classical in
/-- **The outputs whose digest part is one of a list's** are at most its length times `2^1280` (the rest of the rate
and the capacity free). -/
theorem cardLe_digestMem (W : List (List UInt8)) :
    CardLe (fun y ↦ (digestPart y).toList ∈ W) (W.length * 2 ^ 1280) := by
  intro s hs
  let D : Finset Common.DigestBytes320 := Finset.univ.filter fun v ↦ v.toList ∈ W
  have hD : D.card ≤ W.length := by
    have himg : D.image (fun v : Common.DigestBytes320 ↦ v.toList) ⊆ W.toFinset := by
      intro l hl
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    calc D.card = (D.image fun v : Common.DigestBytes320 ↦ v.toList).card :=
          (Finset.card_image_of_injective _ fun a b h ↦ Vector.toList_inj.mp h).symm
      _ ≤ W.toFinset.card := Finset.card_le_card himg
      _ ≤ W.length := List.toFinset_card_le _
  have hsub : s.map pcsKit.state.toEmbedding ⊆
      (D ×ˢ (Finset.univ : Finset Common.KRest320)) ×ˢ (Finset.univ : Finset Common.KCap) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_univ _⟩, Finset.mem_univ _⟩
    exact hs y hy
  calc s.card = (s.map pcsKit.state.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = D.card * 2 ^ 768 * 2 ^ 512 := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ, card_kRest320,
          Common.card_kCap]
    _ ≤ W.length * 2 ^ 768 * 2 ^ 512 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
    _ = W.length * 2 ^ 1280 := by rw [mul_assoc, ← pow_add]

theorem length_flatMap_digestsOf (E : Common.PermutationEdges KeccakState) :
    (E.flatMap digestsOf).length = 4 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [List.flatMap_cons, digestsOf, ih]; omega

theorem length_flatMap_capsOfEdge (E : Common.PermutationEdges KeccakState) :
    (E.flatMap capsOfEdge).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [List.flatMap_cons, capsOfEdge, ih]; omega

/-- **The binding's collisions are sparse**: `L · (2^1282 + 2^1089)` of either end, given the other and `L` older
edges. -/
theorem sparseLen_bindColl : SparseLen BindColl fun L ↦ L * (2 ^ 1282 + 2 ^ 1089) := by
  constructor
  · intro E x
    refine CardLe.of_imp (((cardLe_digestMem (E.flatMap digestsOf)).or (cardLe_capMem (E.flatMap capsOfEdge))).mono
      ?_) fun y hy ↦ hy.2
    rw [length_flatMap_digestsOf, length_flatMap_capsOfEdge]
    calc 4 * E.length * 2 ^ 1280 + 2 * E.length * 2 ^ 1088 = E.length * (2 ^ 1282 + 2 ^ 1089) := by ring
      _ ≤ _ := le_rfl
  · intro E y
    by_cases hE : E = []
    · subst hE
      refine (cardLe_of_empty (fun x h ↦ ?_) 0).mono (by simp)
      rcases h.2 with h | h <;> simp at h
    · have hL : 1 ≤ E.length := List.length_pos_iff.mpr hE
      refine CardLe.of_imp ((cardLe_capMem (capZero :: E.map fun e ↦ capOf e.2)).mono ?_) fun x hx ↦ ?_
      · rw [List.length_cons, List.length_map]
        calc (E.length + 1) * 2 ^ 1088 ≤ (2 * E.length) * 2 ^ 1088 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ E.length * (2 ^ 1282 + 2 ^ 1089) := by
              rw [show 2 * E.length * 2 ^ 1088 = E.length * 2 ^ 1089 by ring]
              exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      · rcases hx.1 with hc | ⟨e, he, hc⟩
        · rw [hc]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.cardLe_digestMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.cardLe_digestMem

/-- info: 'Pi1.Complete.Bad.sparseLen_bindColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparseLen_bindColl
