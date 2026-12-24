-- New here: a sponge chain's first input, read back from the older edges.
module

public import Pi1.Complete.Bad.Bind.Chain

/-!
# A sponge chain's first input, from the older edges

Given the permutation's edges (newest first) and an input `x`, **`chainStart`** walks a sponge chain back: an input of
the zero state's capacity is a chain's first; otherwise the oldest edge whose output has `x`'s capacity is the call
before, and the walk goes on from its input among the edges older than it. It is a function of the edges and `x`.

A recorded sponge chain `x_0 → y_0, …, x_n → y_n` (`x_0` of the zero state's capacity, `x_(i+1)` of `y_i`'s, every call
an edge) is walked back from `x_n` to `x_0` among the edges older than `x_n`'s call, unless an edge broke the chain:
a capacity chain out of order (`CapChain`), or a chain call whose output has the zero state's capacity or an older
output's (**`CapOutColl`**, sparse with `(L + 1) · 2^1088` on either end): **`chain_start_or_bad`**.
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Semantics Common

open Classical in
/-- **The first input of the sponge chain ending at `x`**, walked back through the edges `E` (newest first): `x` if
it has the zero state's capacity, else from the input of the oldest edge whose output has `x`'s capacity, among the
edges older than it; `none` if there is no such edge. -/
noncomputable def chainStart : PermutationEdges KeccakState → KeccakState → Option KeccakState
  | [], x => if capOf x = capZero then some x else none
  | e :: older, x =>
    if capOf x = capZero then some x
    else if ∃ e' ∈ older, capOf e'.2 = capOf x then chainStart older x
    else if capOf e.2 = capOf x then chainStart older e.1
    else none

/-- A chain's first input is its own start. -/
theorem chainStart_zero {x : KeccakState} (h : capOf x = capZero) : ∀ E, chainStart E x = some x
  | [] => by simp [chainStart, h]
  | _ :: _ => by simp [chainStart, h]

/-- **The walk passes the newer edges** down to the oldest edge `e` whose output has `x`'s capacity. -/
theorem chainStart_skip {x : KeccakState} {e : KeccakState × KeccakState} (H : PermutationEdges KeccakState)
    (hx : capOf x ≠ capZero) (he : capOf e.2 = capOf x) (hH : ∀ e' ∈ H, capOf e'.2 ≠ capOf x) :
    ∀ B : PermutationEdges KeccakState, chainStart (B ++ e :: H) x = chainStart H e.1
  | [] => by
    have hn : ¬ ∃ e' ∈ H, capOf e'.2 = capOf x := fun ⟨e', he', h⟩ ↦ hH e' he' h
    simp only [List.nil_append, chainStart, hx, ↓reduceIte, hn, he]
  | b :: B => by
    have hm : ∃ e' ∈ B ++ e :: H, capOf e'.2 = capOf x := ⟨e, by simp, he⟩
    rw [List.cons_append, chainStart]
    simp only [hx, hm, ↓reduceIte]
    exact chainStart_skip H hx he hH B

/-- The edges after position `q`, the edge at `q` and the edges after it. -/
theorem drop_split {α : Type} {F : List α} {a b : ℕ} (hab : a < b) (hb : b < F.length) :
    F.drop (a + 1) = (F.drop (a + 1)).take (b - (a + 1)) ++ F[b] :: F.drop (b + 1) := by
  conv_lhs => rw [← List.take_append_drop (b - (a + 1)) (F.drop (a + 1))]
  rw [List.drop_drop, show a + 1 + (b - (a + 1)) = b by omega, List.drop_eq_getElem_cons hb]

/-- **A recorded chain in order is walked back to its first input**, when no chain call's output has the zero
state's capacity or an older output's. -/
theorem chainStart_chain (F : PermutationEdges KeccakState) (x y : ℕ → KeccakState) (n : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i ≤ n, p i < F.length) (hget : ∀ i (hi : i ≤ n), F[p i]'(hp i hi) = (x i, y i))
    (hord : ∀ i < n, p (i + 1) < p i) (h0 : capOf (x 0) = capZero)
    (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (y i)) (hnz : ∀ i < n, capOf (y i) ≠ capZero)
    (hfresh : ∀ i < n, ∀ e ∈ F.drop (p i + 1), capOf e.2 ≠ capOf (y i)) :
    ∀ i ≤ n, chainStart (F.drop (p i + 1)) (x i) = some (x 0)
  | 0, _ => chainStart_zero h0 _
  | i + 1, hi => by
    have hsplit := drop_split (hord i (by omega)) (hp i (by omega))
    rw [hget i (by omega)] at hsplit
    have hs := chainStart_skip (x := x (i + 1)) (e := (x i, y i)) (F.drop (p i + 1))
      (by rw [hstep i (by omega)]; exact hnz i (by omega)) (hstep i (by omega)).symm
      (fun e he ↦ by rw [hstep i (by omega)]; exact hfresh i (by omega) e he)
      ((F.drop (p (i + 1) + 1)).take (p i - (p (i + 1) + 1)))
    rw [hsplit, hs]
    exact chainStart_chain F x y n p hp hget hord h0 hstep hnz hfresh i (by omega)

/-- **A chain call's output of the zero state's capacity or an older output's**, its input of the zero state's
capacity or an older output's. -/
def CapOutColl : EdgeBad := fun E x y ↦
  ((∃ e ∈ E, capOf y = capOf e.2) ∨ capOf y = capZero) ∧ ((∃ e ∈ E, capOf x = capOf e.2) ∨ capOf x = capZero)

/-- The states of the zero state's capacity or an older output's: `(L + 1) · 2^1088`. -/
theorem cardLe_capOut (E : PermutationEdges KeccakState) :
    CardLe (fun x ↦ (∃ e ∈ E, capOf x = capOf e.2) ∨ capOf x = capZero) ((E.length + 1) * 2 ^ 1088) := by
  refine CardLe.of_imp ((cardLe_capMem (capZero :: E.map fun e ↦ capOf e.2)).mono
    (Nat.mul_le_mul_right _ (by rw [List.length_cons, List.length_map]))) fun x hx ↦ ?_
  rcases hx with ⟨e, he, hc⟩ | hc
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩)
  · rw [hc]
    exact List.mem_cons_self

/-- **`CapOutColl` is sparse**: `(L + 1) · 2^1088` of either end. -/
theorem sparseLen_capOutColl : SparseLen CapOutColl fun L ↦ (L + 1) * 2 ^ 1088 :=
  ⟨fun E _ ↦ CardLe.of_imp (cardLe_capOut E) fun _ h ↦ h.1, fun E _ ↦ CardLe.of_imp (cardLe_capOut E) fun _ h ↦ h.2⟩

/-- **A recorded chain's calls are in order, or an edge broke a capacity chain.** -/
theorem chain_ordered_or_capChain (F : PermutationEdges KeccakState) (x y : ℕ → KeccakState) (n : ℕ)
    (p : ℕ → ℕ) (hp : ∀ i ≤ n, p i < F.length) (hget : ∀ i (hi : i ≤ n), F[p i]'(hp i hi) = (x i, y i))
    (h0 : capOf (x 0) = capZero) (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (y i)) :
    SomeBad CapChain F ∨ ∀ i < n, p (i + 1) < p i := by
  by_cases hex : ∃ i, i < n ∧ p i ≤ p (i + 1)
  · left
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
        rw [hi0]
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
  · right
    intro i hi
    by_contra h
    exact hex ⟨i, hi, by omega⟩

/-- **A recorded sponge chain is walked back to its first input**: if every call `x_i → y_i` (`i ≤ n`, `n ≥ 1`) is an
edge, `x_0` of the zero state's capacity and `x_(i+1)` of `y_i`'s, then either an edge broke the chain (`CapChain`,
`CapOutColl`), or the last call's input has an older output's capacity and is walked back to `x_0` among the edges
older than its call. -/
theorem chain_start_or_bad (F : PermutationEdges KeccakState) (x y : ℕ → KeccakState) (n : ℕ) (hn : 0 < n)
    (hmem : ∀ i ≤ n, (x i, y i) ∈ F) (h0 : capOf (x 0) = capZero)
    (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (y i)) :
    SomeBad (fun E a b ↦ CapChain E a b ∨ CapOutColl E a b) F ∨
      ∃ A E', F = A ++ (x n, y n) :: E' ∧ (∃ e ∈ E', capOf (x n) = capOf e.2) ∧ chainStart E' (x n) = some (x 0) := by
  let p : ℕ → ℕ := fun i ↦ F.idxOf (x i, y i)
  have hp : ∀ i ≤ n, p i < F.length := fun i hi ↦ List.idxOf_lt_length_iff.mpr (hmem i hi)
  have hget : ∀ i (hi : i ≤ n), F[p i]'(hp i hi) = (x i, y i) := fun i hi ↦ List.getElem_idxOf (hp i hi)
  rcases chain_ordered_or_capChain F x y n p hp hget h0 hstep with hc | hord
  · exact Or.inl (SomeBad.mono (fun _ _ _ h ↦ Or.inl h) hc)
  · -- the chain's older calls: `x_i`'s capacity an older output's or the zero state's
    have hin : ∀ i ≤ n, (∃ e ∈ F.drop (p i + 1), capOf (x i) = capOf e.2) ∨ capOf (x i) = capZero := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inr h0
      · left
        refine ⟨(x (i - 1), y (i - 1)), ?_, ?_⟩
        · have := mem_drop_of_lt (hp (i - 1) (by omega)) (by
            have := hord (i - 1) (by omega)
            rwa [Nat.sub_add_cancel hipos] at this)
          rwa [hget (i - 1) (by omega)] at this
        · have := hstep (i - 1) (by omega)
          rwa [Nat.sub_add_cancel hipos] at this
    by_cases hbad : ∃ i < n, (∃ e ∈ F.drop (p i + 1), capOf (y i) = capOf e.2) ∨ capOf (y i) = capZero
    · left
      obtain ⟨i, hi, hb⟩ := hbad
      have hsplit := split_at (hp i (by omega))
      rw [hget i (by omega)] at hsplit
      rw [hsplit]
      exact someBad_of_split _ (Or.inr ⟨hb, hin i (by omega)⟩)
    · right
      have hb1 : ∀ i < n, ∀ e ∈ F.drop (p i + 1), capOf (y i) ≠ capOf e.2 :=
        fun i hi e he h ↦ hbad ⟨i, hi, Or.inl ⟨e, he, h⟩⟩
      have hb2 : ∀ i < n, capOf (y i) ≠ capZero := fun i hi h ↦ hbad ⟨i, hi, Or.inr h⟩
      have hsplit := split_at (hp n le_rfl)
      rw [hget n le_rfl] at hsplit
      refine ⟨F.take (p n), F.drop (p n + 1), hsplit, ?_, ?_⟩
      · rcases hin n le_rfl with h | h
        · exact h
        · exfalso
          have := hstep (n - 1) (by omega)
          rw [Nat.sub_add_cancel hn, h] at this
          exact hb2 (n - 1) (by omega) this.symm
      · exact chainStart_chain F x y n p hp hget hord h0 hstep hb2
          (fun i hi e he h ↦ hb1 i hi e he h.symm) n le_rfl

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.sparseLen_capOutColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparseLen_capOutColl

/-- info: 'Pi1.Complete.Bad.chain_start_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.chain_start_or_bad
