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

/-- `getD` of a mapped range is `f i` below `n`, else the default. -/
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

/-- The sum of the first `n` entries is the sum of `getD` over `range n`. -/
theorem esum_take (l : List E) (n : Nat) :
    UniStatement.esum (l.take n) = UniStatement.esum ((List.range n).map fun i ↦ l.getD i 0) := by
  simpa [List.range_eq_range'] using esum_take_drop l 0 n

theorem esum_map_congr {α : Type} (l : List α) (f g : α → E) (h : ∀ a ∈ l, f a = g a) :
    UniStatement.esum (l.map f) = UniStatement.esum (l.map g) := by
  rw [List.map_congr_left h]

/-- `getD` of an array's list is `getD` of the array. -/
theorem toList_getD (a : Array E) (i : Nat) : a.toList.getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- Entry `x % 2` of `#[1 + k, k]` is `kindW k (x % 2)`. -/
theorem kd_getD_mod (k : E) (x : Nat) : #[1 + k, k].getD (x % 2) 0 = KeccakFlock.Terminal.kindW k (x % 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

theorem kd_getD_zero (k : E) : #[1 + k, k].getD 0 0 = KeccakFlock.Terminal.kindW k 0 := rfl

theorem kd_getD_one (k : E) : #[1 + k, k].getD 1 0 = KeccakFlock.Terminal.kindW k 1 := rfl

theorem sumRange_eq (a b : Nat) (f : Nat → E) :
    KeccakFlock.Terminal.sumRange a b f = UniStatement.esum ((List.range' a (b - a)).map f) := rfl

/-- `range' 0 n` is `range n`. -/
theorem range'_zero (n : Nat) : List.range' 0 n = List.range n := (List.range_eq_range' ..).symm

/-- An `if` with a true condition is its first branch. -/
theorem ite_of {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

/-- An `if` on a negated boolean swaps the branches. -/
theorem ite_bnot (b : Bool) (x : E) : (if (!b) = true then x else 0) = (if b = true then 0 else x) := by
  cases b <;> rfl

/-- Equal summands give equal sums. -/
theorem add_congr' {a b c d : E} (h₁ : a = c) (h₂ : b = d) : a + b = c + d := by rw [h₁, h₂]

/-- Equal factors give equal products. -/
theorem mul_congr' {a b c d : E} (h₁ : a = c) (h₂ : b = d) : a * b = c * d := by rw [h₁, h₂]

/-- `if`s with equal conditions and branches are equal. -/
theorem ite_congr₂ {c c' : Prop} {h₁ : Decidable c} {h₂ : Decidable c'} {a b x y : E} (hc : c = c') (h : a = b)
    (hx : x = y) : @ite _ c h₁ a x = @ite _ c' h₂ b y := by
  subst hc h hx
  cases Subsingleton.elim h₁ h₂
  rfl

/-- Sums over equal lists of functions equal on them are equal. -/
theorem esum_map_congr2 {α : Type} (l l' : List α) (f g : α → E) (hl : l = l') (h : ∀ a ∈ l, f a = g a) :
    UniStatement.esum (l.map f) = UniStatement.esum (l'.map g) := by
  subst hl
  exact esum_map_congr l f g h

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

theorem size_foldl_set (C : Nat → E) : ∀ (l : List Nat) (c : Array E),
    (l.foldl (fun c b ↦ c.set! b (C b)) c).size = c.size
  | [], _ => rfl
  | b :: l, c => by rw [List.foldl_cons, size_foldl_set C l]; simp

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

/-- `neededOffsets` are the offsets below `64` that are `needed`. -/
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

/-- The rounds with bit `z` of `rc` set are those with `rcBitR j z`. -/
theorem rcBits_eq' {z : Nat} (hz : z < 64) :
    (List.range 24).filter (fun j ↦ decide (Keccak.rc j >>> z.toUInt64 &&& 1 = 1)) =
      (List.range 24).filter fun j ↦ KeccakFlock.Terminal.rcBitR j z := rcBits_eq z hz

/-- `Keccak.source` and the terminal's `source` agree below `25`. -/
theorem source_eq' {i : Nat} (hi : i < 25) :
    Keccak.source.getD i default = KeccakFlock.Terminal.source.getD i (0, 0) := source_eq i hi

/-- Every source lane is below `25`. -/
theorem source_fst_lt (i : Nat) : (KeccakFlock.Terminal.source.getD i (0, 0)).1 < 25 := by
  by_cases hi : i < 25
  · exact (source_lt i hi).1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      have : KeccakFlock.Terminal.source.length = 25 := by decide +kernel
      omega)]
    decide

theorem needed_lt {off : Nat} (h : KeccakFlock.Terminal.needed off = true) : off < 64 := by
  have h63 : ∀ r ∈ KeccakFlock.Terminal.rhoTable, r < 63 := by decide
  obtain ⟨rot, hrot, h⟩ := List.any_eq_true.mp h
  have := h63 rot hrot
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-! ## The correlations and `g` -/

theorem getD_map_range_mod {α : Type} (f : Nat → α) (k x : Nat) (d : α) :
    (Array.map f (List.range (2 ^ k)).toArray).getD (x % 2 ^ k) d = f (x % 2 ^ k) :=
  getD_map_range_of_lt f d (Nat.mod_lt _ (Nat.two_pow_pos k))

/-- **The correlations**, memoised by partial correlation and set at the needed offsets, read at any offset: the
correlation `KeccakFlock.Terminal.correlation` computes. -/
theorem corr_getD (p : Nat) (eLow eHigh sA : Array E) (off : Nat) :
    (List.foldl
        (fun (s_1 : Array (Option (Array E)) × Array E) b ↦
          (s_1.1.getD (b % 2 ^ p) default).elim
            (s_1.1.set! (b % 2 ^ p)
                (some
                  (Array.map
                    (fun x ↦
                      UniStatement.esum
                        (List.map (fun a ↦ eLow.getD a 0 * sA.getD ((2 ^ p * x + a + 64 - b % 2 ^ p) % 64) 0)
                          (List.range (2 ^ p))))
                    (List.range (2 ^ (6 - p))).toArray)),
              s_1.2.set! b
                (UniStatement.esum
                  (List.map
                    (fun a ↦
                      eHigh.getD a 0 *
                        (Array.map
                              (fun x ↦
                                UniStatement.esum
                                  (List.map
                                    (fun a ↦ eLow.getD a 0 * sA.getD ((2 ^ p * x + a + 64 - b % 2 ^ p) % 64) 0)
                                    (List.range (2 ^ p))))
                              (List.range (2 ^ (6 - p))).toArray).getD
                          ((a + 2 ^ (6 - p) - b / 2 ^ p) % 2 ^ (6 - p)) 0)
                    (List.range (2 ^ (6 - p))))))
            fun q ↦
            (s_1.1.set! (b % 2 ^ p) (some q),
              s_1.2.set! b
                (UniStatement.esum
                  (List.map (fun a ↦ eHigh.getD a 0 * q.getD ((a + 2 ^ (6 - p) - b / 2 ^ p) % 2 ^ (6 - p)) 0)
                    (List.range (2 ^ (6 - p)))))))
        (Array.replicate (2 ^ p) none, Array.replicate 64 0) Keccak.neededOffsets).2.getD off 0 =
      if KeccakFlock.Terminal.needed off = true then
        UniStatement.esum
          (List.map
            (fun zh ↦
              eHigh.getD zh 0 *
                UniStatement.esum
                  (List.map
                    (fun zl ↦
                      eLow.getD zl 0 *
                        sA.getD ((2 ^ p * ((zh + 2 ^ (6 - p) - off / 2 ^ p) % 2 ^ (6 - p)) + zl + 64 - off % 2 ^ p) % 64)
                          0)
                    (List.range (2 ^ p))))
            (List.range (2 ^ (6 - p))))
      else 0 := by
  rw [memo_foldl (fun b ↦ b % 2 ^ p) (fun b ↦ Array.map
      (fun x ↦ UniStatement.esum (List.map (fun a ↦ eLow.getD a 0 * sA.getD ((2 ^ p * x + a + 64 - b % 2 ^ p) % 64) 0)
        (List.range (2 ^ p)))) (List.range (2 ^ (6 - p))).toArray)
      (fun b b' h ↦ by simp only [h])
      (fun b q ↦ UniStatement.esum (List.map (fun a ↦ eHigh.getD a 0 * q.getD ((a + 2 ^ (6 - p) - b / 2 ^ p) %
        2 ^ (6 - p)) 0) (List.range (2 ^ (6 - p)))))
      _ _ _ (fun i q h ↦ by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
        split_ifs at h <;> simp at h)]
  by_cases hoff : off < 64
  · rw [getD_foldl_set _ off _ _ (by simpa using hoff), neededOffsets_eq]
    by_cases hn : KeccakFlock.Terminal.needed off = true
    · simp only [hn, ite_true, List.mem_filter, List.mem_range, hoff, and_self, getD_map_range_mod]
    · simp [hn, hoff]
  · have hn : KeccakFlock.Terminal.needed off = false := by
      by_contra h
      exact hoff (needed_lt (by simpa using h))
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [size_foldl_set]; simpa using hoff)]
    simp [hn]

/-- **`g`**, the 25 lanes' terms added at their two offsets, read at any offset. -/
theorem g_getD (t₁ t₂ : Nat → E) (off : Nat) :
    ((List.range Keccak.lanes).foldl (fun b i ↦
        (b.set! (Keccak.source.getD i default).2 (b.getD (Keccak.source.getD i default).2 0 + t₁ i)).set!
          (((Keccak.source.getD i default).2 + 1) % 64)
          ((b.set! (Keccak.source.getD i default).2 (b.getD (Keccak.source.getD i default).2 0 + t₁ i)).getD
            (((Keccak.source.getD i default).2 + 1) % 64) 0 + t₂ i)) (Array.replicate 64 0)).getD off 0 =
      UniStatement.esum ((List.range 25).map fun i ↦
        (if (Keccak.source.getD i default).2 = off then t₁ i else 0) +
          (if ((Keccak.source.getD i default).2 + 1) % 64 = off then t₂ i else 0)) := by
  rw [getD_foldl_add2 _ _ t₁ t₂ off _ _ fun i hi ↦ ?_]
  · have : (Array.replicate 64 (0 : E)).getD off 0 = 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split_ifs <;> rfl
    rw [this, zero_add]
    rfl
  · have hi : i < 25 := List.mem_range.mp hi
    have := (source_lt i hi).2
    rw [source_eq i hi]
    simp only [Array.size_replicate]
    omega

end Pi1.Flock

/-- info: 'Pi1.Flock.esum_take_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.esum_take_drop

/-- info: 'Pi1.Flock.memo_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.memo_foldl

/-- info: 'Pi1.Flock.corr_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.corr_getD

/-- info: 'Pi1.Flock.g_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.g_getD

/-- info: 'Pi1.Flock.rc_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.rc_foldl

/-- info: 'Pi1.Flock.neededOffsets_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Pi1.Flock.neededOffsets_eq

/-- info: 'Pi1.Flock.source_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Pi1.Flock.source_eq

/-- info: 'Pi1.Flock.rcBits_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.rcBits_eq

end
