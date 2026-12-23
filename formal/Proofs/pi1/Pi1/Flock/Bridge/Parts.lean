module

public import Pi1.Flock.Bridge.Pure

/-!
# The structured terminal's loops and tables, as sums

What the verifier's `structured_terminal` computes on `E` with loops and arrays (`Spec.Pi1.structuredTerminal`, made
pure by `Pi1.Flock.Bridge.Pure`) is the sum `KeccakFlock.Terminal.structuredTerminal` writes:

* an array of a map over `range n`, read in range, is the map's function (`getD_map_range`);
* the slices of a list summed are a range's sum (`esum_take_drop`);
* the memoised partial correlations (`memo_foldl`) and the correlations set one by one (`getD_foldl_set`);
* ι's two accumulators (`rc_foldl`), `g`'s 25 lanes added at their two offsets (`getD_foldl_add2`);
* the constant tables agree, by kernel evaluation (`neededOffsets_eq`, `source_eq`, `rcBits_eq`).
-/

@[expose] public section

namespace Pi1.Flock

open Spec Spec.Pi1 LeanVM.Parameters Finset

/-! ## Arrays and sums -/

theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (d : α) :
    (Array.map f (List.range n).toArray).getD i d = if i < n then f i else d := by
  rw [Array.getD_eq_getD_getElem?]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem getD_map_range_of_lt {α : Type} (f : Nat → α) {n i : Nat} (d : α) (h : i < n) :
    (Array.map f (List.range n).toArray).getD i d = f i := by
  simp [h]

theorem foldl_add (l : List E) (b : E) : l.foldl (· + ·) b = b + l.foldl (· + ·) 0 := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih (b + c), ih (0 + c), zero_add, add_assoc]

theorem esum_cons (a : E) (l : List E) : UniStatement.esum (a :: l) = a + UniStatement.esum l := by
  simp only [UniStatement.esum, List.foldl_cons, zero_add]
  exact foldl_add l a

theorem esum_append (l₁ l₂ : List E) :
    UniStatement.esum (l₁ ++ l₂) = UniStatement.esum l₁ + UniStatement.esum l₂ := by
  induction l₁ with
  | nil => simp [UniStatement.esum]
  | cons a l ih => rw [List.cons_append, esum_cons, esum_cons, ih, add_assoc]

/-- A list's slice summed: a range's sum of its entries, read by `getD`. -/
theorem esum_take_drop (l : List E) (k n : Nat) :
    UniStatement.esum ((l.drop k).take n) = UniStatement.esum ((List.range' k n).map fun i ↦ l.getD i 0) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, esum_cons, ← ih (k + 1)]
    rcases h : l.drop k with _ | ⟨a, t⟩
    · have hk : l.length ≤ k := List.drop_eq_nil_iff.mp h
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, ← List.drop_drop, h]
    · have hk : l.getD k 0 = a := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
      rw [List.take_succ_cons, esum_cons, hk, ← List.drop_drop, h]
      simp

theorem esum_take (l : List E) (n : Nat) :
    UniStatement.esum (l.take n) = UniStatement.esum ((List.range n).map fun i ↦ l.getD i 0) := by
  simpa [List.range_eq_range'] using esum_take_drop l 0 n

theorem esum_map_congr {α : Type} (l : List α) (f g : α → E) (h : ∀ a ∈ l, f a = g a) :
    UniStatement.esum (l.map f) = UniStatement.esum (l.map g) := by
  rw [List.map_congr_left h]

/-! ## The loops -/

/-- `g`'s accumulation: each item adds a term at two offsets. -/
theorem getD_foldl_add2 (o₁ o₂ : Nat → Nat) (t₁ t₂ : Nat → E) (off : Nat) :
    ∀ (l : List Nat) (b : Array E), (∀ i ∈ l, o₁ i < b.size ∧ o₂ i < b.size) →
      (l.foldl (fun b i ↦ (b.set! (o₁ i) (b.getD (o₁ i) 0 + t₁ i)).set! (o₂ i)
          ((b.set! (o₁ i) (b.getD (o₁ i) 0 + t₁ i)).getD (o₂ i) 0 + t₂ i)) b).getD off 0 =
        b.getD off 0 + UniStatement.esum (l.map fun i ↦ (if o₁ i = off then t₁ i else 0) +
          (if o₂ i = off then t₂ i else 0))
  | [], b, _ => by simp [UniStatement.esum]
  | i :: l, b, hb => by
    have hi := hb i (List.mem_cons_self ..)
    rw [List.foldl_cons, getD_foldl_add2 o₁ o₂ t₁ t₂ off l _ (fun j hj ↦ by
      simpa using hb j (List.mem_cons_of_mem _ hj)), List.map_cons, esum_cons, ← add_assoc]
    congr 1
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      Array.size_setIfInBounds, hi.1, hi.2, ite_true]
    by_cases h₂ : o₂ i = off <;> by_cases h₁ : o₁ i = off <;> simp [h₁, h₂, add_assoc]

/-- Values set one by one: the last set at `off`, else the start. -/
theorem getD_foldl_set (C : Nat → E) (off : Nat) :
    ∀ (l : List Nat) (c : Array E), off < c.size →
      (l.foldl (fun c b ↦ c.set! b (C b)) c).getD off 0 = if off ∈ l then C off else c.getD off 0
  | [], c, _ => by simp
  | b :: l, c, h => by
    rw [List.foldl_cons, getD_foldl_set C off l _ (by simpa using h)]
    by_cases hl : off ∈ l
    · simp [hl]
    · simp only [hl, ite_false, List.mem_cons]
      by_cases hb : off = b
      · subst hb; simp [Array.getD_eq_getD_getElem?, h]
      · simp [hb, Array.getD_eq_getD_getElem?, Ne.symm hb]

/-- **The memoised partial correlations**: an entry computed once and kept gives the value it would be computed to. -/
theorem memo_foldl {α : Type} (key : Nat → Nat) (P : Nat → α) (hP : ∀ b b', key b = key b' → P b = P b')
    (C : Nat → α → E) :
    ∀ (l : List Nat) (parts : Array (Option α)) (c : Array E),
      (∀ i q, parts.getD i none = some q → ∃ b, key b = i ∧ q = P b) →
      (l.foldl (fun (st : Array (Option α) × Array E) b ↦ (st.1.getD (key b) default).elim
          (st.1.set! (key b) (some (P b)), st.2.set! b (C b (P b)))
          (fun q ↦ (st.1.set! (key b) (some q), st.2.set! b (C b q)))) (parts, c)).2 =
        l.foldl (fun c b ↦ c.set! b (C b (P b))) c
  | [], _, _, _ => rfl
  | b :: l, parts, c, hparts => by
    rw [List.foldl_cons, List.foldl_cons]
    rcases hq : parts.getD (key b) none with _ | q
    · simp only [show (default : Option α) = none from rfl, Option.elim]
      refine memo_foldl key P hP C l _ _ fun i q hi ↦ ?_
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hi
      split_ifs at hi with h₁ h₂
      · simp at hi; exact ⟨b, h₁, hi.symm⟩
      · simp at hi
      · exact hparts i q (by simpa [Array.getD_eq_getD_getElem?] using hi)
    · obtain ⟨b', hb', rfl⟩ := hparts _ _ hq
      simp only [show (default : Option α) = none from rfl, Option.elim, hP b' b hb']
      refine memo_foldl key P hP C l _ _ fun i q hi ↦ ?_
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hi
      split_ifs at hi with h₁ h₂
      · simp at hi; exact ⟨b, h₁, hi.symm⟩
      · simp at hi
      · exact hparts i q (by simpa [Array.getD_eq_getD_getElem?] using hi)

/-- **ι's two accumulators**: the rounds' sum where a bit is set, the last round's where it is set too. -/
theorem rc_foldl (P Q : Nat → Bool) (a e : Nat → E) :
    ∀ (l : List Nat) (x y : E),
      l.foldl (fun (b : E × E) z ↦ if P z = true then
          (if Q z = true then (b.1 + a z, b.2 + e z) else (b.1 + a z, b.2)) else (b.1, b.2)) (x, y) =
        (x + UniStatement.esum (l.map fun z ↦ if P z then a z else 0),
          y + UniStatement.esum (l.map fun z ↦ if P z && Q z then e z else 0))
  | [], x, y => by simp [UniStatement.esum]
  | z :: l, x, y => by
    rw [List.foldl_cons, List.map_cons, List.map_cons, esum_cons, esum_cons]
    by_cases hP : P z = true <;> by_cases hQ : Q z = true <;>
      simp only [hP, hQ, ite_true, ite_false, Bool.and_true, Bool.and_false, Bool.false_eq_true] <;>
      rw [rc_foldl P Q a e l] <;> simp only [zero_add, add_assoc]

/-! ## The constant tables -/

theorem neededOffsets_eq : Keccak.neededOffsets = (List.range 64).filter KeccakFlock.Terminal.needed := by
  decide +kernel

theorem source_eq : ∀ i < 25, Keccak.source.getD i default = KeccakFlock.Terminal.source.getD i (0, 0) := by
  decide +kernel

theorem source_lt : ∀ i < 25, (KeccakFlock.Terminal.source.getD i (0, 0)).1 < 25 ∧
    (KeccakFlock.Terminal.source.getD i (0, 0)).2 < 63 := by
  decide +kernel

theorem rcBits_eq : ∀ z < 64, (List.range Keccak.rounds).filter (fun j ↦ decide (Keccak.rc j >>> z.toUInt64 &&& 1 = 1)) =
    (List.range 24).filter fun j ↦ KeccakFlock.Terminal.rcBitR j z := by
  decide +kernel

end Pi1.Flock

end
