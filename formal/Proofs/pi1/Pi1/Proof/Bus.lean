module

public import Pi1.Proof.Parts.Bus
public import Pi1.Proof.Stack
public import Pi1.Proof.Sound
public import Pi1.Code.PureHelpers
import Mathlib.Algebra.CharP.Two

/-!
# The bus's weights on the stacks

On `E` each step of `Bus.weights` is `pure`. A point's weight at `r` is the extension of its weight on the words
(`pointAt_eq_rowValue`), and the selector's cache holds the place of each block (`selector_eq`). A map in the order
of its keys keeps them ascending and adds each term once (`sum_foldl_insert`). A term adds its read's extension at
`r` to its stack (`weightTerm_eq`), so each stack gets the extension of `formWeight` (`weightsEq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Points and places -/

/-- `Point.at` on `E`. -/
def pointAt (r : List E) : Point E → E
  | .eq p => (p.zip r).foldl (fun product px ↦ product * (1 + px.1 + px.2)) 1
  | .sum => 1

/-- The place at `r` of block `o` of `2^from_` words in a stack of `2^|r|` words. -/
def placeAt (r : List E) (from_ o : ℕ) : E :=
  ∏ l ∈ Ico from_ r.length, if o.testBit (l - from_) then r.getD l 0 else 1 + r.getD l 0

theorem point_at_eq (point : Point E) (r : List E) : (point.at r : ChannelM m E) = pure (pointAt r point) := by
  cases point with
  | eq p =>
    simp only [Point.at, pointAt, one_eq, add_eq, mul_eq, pure_bind]
    exact foldlM_congr_pure _ _ (fun _ _ ↦ rfl) _ _
  | sum => rfl

theorem rowValue_eqAt_cons (a x : E) (p q : List E) :
    rowValue (eqAt (a :: p)) (x :: q) = (1 + a + x) * rowValue (eqAt p) q := by
  have h : eqAt (a :: p) = fun row ↦ (if row % 2 ^ 1 = 1 then a else 1 + a) * eqAt p (row / 2 ^ 1) := by
    funext row
    rw [pow_one, ← eqAt_cons a p _ _ (Nat.mod_lt row two_pos), Nat.mod_add_div]
  rw [h, rowValue_mul 1 (fun c ↦ if c = 1 then a else 1 + a) (eqAt p) (x :: q) (by simp), List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  congr 1
  simp only [rowValue, eqAt_eq_prod, List.length_singleton, pow_one, sum_range_succ, range_one, sum_singleton,
    prod_singleton, Nat.testBit_zero, List.getD_cons_zero, Nat.zero_mod, Nat.one_mod, zero_ne_one, decide_false,
    decide_true, Bool.false_eq_true, ↓reduceIte]
  linear_combination (a * x) * (CharTwo.two_eq_zero : (2 : E) = 0)

theorem foldl_zip_eq : ∀ (p r : List E) (c : E), p.length ≤ r.length →
    (p.zip r).foldl (fun product px ↦ product * (1 + px.1 + px.2)) c = c * rowValue (eqAt p) (r.take p.length)
  | [], _, c, _ => by simp [rowValue, eqAt_nil]
  | a :: p, x :: r, c, h => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_eq p r _ (by simpa using h), List.length_cons,
      List.take_succ_cons, rowValue_eqAt_cons, mul_assoc]
  | _ :: _, [], _, h => by simp at h

/-- A point whose coordinates cover the `v` variables of its column has the extension of its weight at the low `v`
coordinates of `r`. -/
theorem pointAt_eq_rowValue (r : List E) (v : ℕ) (point : Point E) (hv : v ≤ r.length)
    (hp : ∀ p, point = .eq p → p.length = v) : pointAt r point = rowValue (pointWeight point) (r.take v) := by
  cases point with
  | eq p =>
    obtain rfl := hp p rfl
    rw [pointAt, foldl_zip_eq p r 1 hv, one_mul]
    rfl
  | sum => exact (rowValue_one _).symm

theorem placeAt_succ (r : List E) (from_ offset : ℕ) (h : from_ < r.length) :
    placeAt r from_ (offset >>> from_) = (if (offset >>> from_) % 2 = 1 then r[from_]! else 1 + r[from_]!) *
      placeAt r (from_ + 1) (offset >>> (from_ + 1)) := by
  rw [placeAt, prod_eq_prod_Ico_succ_bot h]
  congr 1
  · simp only [Nat.sub_self, Nat.testBit_zero, decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem!_eq_getElem?_getD, default_E]
  · refine prod_congr rfl fun l hl ↦ ?_
    have hl := (mem_Ico.mp hl).1
    simp only [Nat.testBit_shiftRight]
    rw [show from_ + (l - from_) = from_ + 1 + (l - (from_ + 1)) by omega]

/-! ## The selector's cache -/

/-- The selector's cache holds the place of each block. -/
def Cached (r : List E) (places : List ((ℕ × ℕ) × E)) : Prop := ∀ e ∈ places, e.2 = placeAt r e.1.1 e.1.2

theorem mem_of_lookup {key : ℕ × ℕ} {p : E} : ∀ {l : List ((ℕ × ℕ) × E)}, l.lookup key = some p → (key, p) ∈ l
  | [], h => by simp at h
  | (k, q) :: l, h => by
    by_cases hk : key = k
    · subst hk
      simp_all
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- `selector` from a cache of places gives the place of the block of `offset` above `from_`, and a cache of places. -/
theorem selector_eq (r : List E) (offset from_ : ℕ) (places : List ((ℕ × ℕ) × E)) (h : Cached r places) :
    ∃ places', Cached r places' ∧
      (selector places offset from_ r : ChannelM m _) = pure (placeAt r from_ (offset >>> from_), places') := by
  rw [Spec.Pi1.selector]
  by_cases hr : r.length ≤ from_
  · exact ⟨places, h, by simp [hr, placeAt]⟩
  simp only [hr, ↓reduceIte]
  split
  · next place hp =>
    have hplace : place = placeAt r from_ (offset >>> from_) := h _ (mem_of_lookup hp)
    exact ⟨places, h, by rw [hplace]⟩
  obtain ⟨places', h', hs⟩ := selector_eq r offset (from_ + 1) places h
  have hplace := placeAt_succ r from_ offset (by omega)
  refine ⟨places' ++ [((from_, offset >>> from_), placeAt r from_ (offset >>> from_))], fun e he ↦ ?_, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact h' e he
    · rw [List.mem_singleton.mp he]
  · by_cases hc : (offset >>> from_) % 2 = 1 <;> simp [hc, hs, hplace]
termination_by r.length - from_

/-! ## A term's weight -/

/-- The extension at `r` of a read of the words `offset .. offset + 2^v` is the read's extension at the low `v`
coordinates times its place. -/
theorem rowValue_place (r : List E) (P : ℕ → E) (offset v : ℕ) (hdiv : 2 ^ v ∣ offset)
    (hfit : offset + 2 ^ v ≤ 2 ^ r.length) :
    rowValue P (r.take v) * placeAt r v (offset >>> v) =
      rowValue (fun x ↦ if offset ≤ x ∧ x < offset + 2 ^ v then P (x - offset) else 0) r := by
  have hv : v ≤ r.length := (Nat.pow_le_pow_iff_right one_lt_two).mp (le_of_add_le_right hfit)
  have hw : 0 < 2 ^ v := by positivity
  have hoff : offset >>> v * 2 ^ v = offset := by rw [Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hdiv]
  have hn : 2 ^ r.length = 2 ^ (r.length - v) * 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel hv]
  have ho : offset >>> v < 2 ^ (r.length - v) := by
    rw [hn, ← hoff, ← Nat.succ_mul] at hfit
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hfit hw)
  rw [placeAt, ← rowValue_read r.length v _ hv ho P r le_rfl]
  refine sum_congr rfl fun x hx ↦ congrArg _ ?_
  dsimp only
  have hx : x / 2 ^ v < 2 ^ (r.length - v) := (Nat.div_lt_iff_lt_mul hw).mpr (hn ▸ mem_range.mp hx)
  have hmod := Nat.div_add_mod' x (2 ^ v)
  rw [Nat.mod_eq_of_lt hx]
  by_cases hq : x / 2 ^ v = offset >>> v
  · rw [hq, hoff] at hmod
    have hc : offset ≤ x ∧ x < offset + 2 ^ v := by omega
    simp only [hq, hc, and_self, ↓reduceIte, show x - offset = x % 2 ^ v by omega]
  · have hc : ¬ (offset ≤ x ∧ x < offset + 2 ^ v) := fun h ↦ hq ((Nat.div_eq_iff hw).mpr (by omega))
    simp only [hq, hc, ↓reduceIte]

theorem rowValue_const_mul (k : E) (P : ℕ → E) (r : List E) : rowValue (fun x ↦ k * P x) r = k * rowValue P r := by
  simp only [rowValue, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem rowValue_sum {α : Type} (l : List α) (f : α → ℕ → E) (r : List E) :
    rowValue (fun x ↦ (l.map fun a ↦ f a x).sum) r = (l.map fun a ↦ rowValue (f a) r).sum := by
  induction l with
  | nil => simp [rowValue]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [rowValue, List.map_cons, List.sum_cons, mul_add, sum_add_distrib]

/-- A term with coefficient `k` on a read of stack `stack` adds `k` times the read's extension at `r` to stack `g`
if `stack = g`. -/
theorem weightTerm_eq (points : Array (Point E)) (r : List E) (k : E) (g stack offset v point : ℕ)
    (hpoint : point < points.size) (hdiv : 2 ^ v ∣ offset) (hfit : offset + 2 ^ v ≤ 2 ^ r.length)
    (hp : ∀ p, points.getD point .sum = .eq p → p.length = v) :
    k * (points.toList.map (pointAt r))[point]! * (if stack = g then placeAt r v (offset >>> v) else 0) =
      rowValue (fun x ↦ if stack = g ∧ offset ≤ x ∧ x < offset + 2 ^ v then
        k * pointWeight (points.getD point .sum) (x - offset) else 0) r := by
  by_cases hg : stack = g
  · have hv : v ≤ r.length := (Nat.pow_le_pow_iff_right one_lt_two).mp (le_of_add_le_right hfit)
    have hat : (points.toList.map (pointAt r))[point]! = pointAt r (points.getD point .sum) := by
      simp [hpoint]
    simp only [hg, true_and, ↓reduceIte]
    rw [hat, pointAt_eq_rowValue r v _ hv hp, ← rowValue_const_mul, rowValue_place r _ offset v hdiv hfit]
  · simp [hg, rowValue]

/-! ## Maps in the order of their keys -/

theorem column_compare (a b : Column) : compare a b =
    compareLex (compareOn (·.stack)) (compareLex (compareOn (·.offset)) (compareOn (·.vars))) a b := by
  show (compare a.stack b.stack).then ((compare a.offset b.offset).then ((compare a.vars b.vars).then .eq)) = _
  rw [Ordering.then_eq]; rfl

instance : Std.TransOrd Column := by rw [Std.TransOrd, funext₂ column_compare]; infer_instance

instance : Std.LawfulEqOrd Column where
  eq_of_compare {a b} h := by cases a; cases b; simp_all [column_compare, compareLex_eq_eq, compareOn]

variable {κ : Type} [Ord κ]

/-- The keys of a map are in ascending order. -/
def Ascending (map : List (κ × E)) : Prop := map.Pairwise fun a b ↦ compare a.1 b.1 = .lt

theorem lookupOrdered_cons (head : κ × E) (tail : List (κ × E)) (key : κ) :
    lookupOrdered (head :: tail) key = if compare head.1 key = .eq then some head.2 else lookupOrdered tail key := by
  by_cases h : compare head.1 key = .eq <;> simp [lookupOrdered, h]

theorem lookupOrdered_none [Std.LawfulEqOrd κ] (map : List (κ × E)) (key : κ) (h : ∀ e ∈ map, e.1 ≠ key) :
    lookupOrdered map key = none := by
  simpa [lookupOrdered, List.find?_eq_none, Std.LawfulEqOrd.compare_eq_iff_eq] using h

theorem mem_insertOrdered {entry e : κ × E} : ∀ {map : List (κ × E)}, e ∈ insertOrdered entry map →
    e = entry ∨ e ∈ map
  | [], h => by simpa [insertOrdered] using h
  | head :: tail, h => by
    rw [insertOrdered] at h
    split at h
    · simpa using h
    · simp only [List.mem_cons] at h ⊢; tauto
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inr (.inl h)
      · rcases mem_insertOrdered h with h | h <;> simp [h]

/-- `insertOrdered` keeps the keys ascending and puts `y` in place of the value at its key in a sum over the
entries. -/
theorem insertOrdered_sum [Std.TransOrd κ] [Std.LawfulEqOrd κ] (φ : κ → E) (key : κ) (y : E) :
    ∀ map : List (κ × E), Ascending map → Ascending (insertOrdered (key, y) map) ∧
      ((insertOrdered (key, y) map).map fun e ↦ e.2 * φ e.1).sum + (lookupOrdered map key).getD 0 * φ key =
        (map.map fun e ↦ e.2 * φ e.1).sum + y * φ key
  | [], _ => by simp [insertOrdered, lookupOrdered, Ascending]
  | head :: tail, h => by
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    rw [insertOrdered]
    split
    · next hlt =>
      have hgt : ∀ e ∈ head :: tail, compare key e.1 = .lt := fun e he ↦ by
        rcases List.mem_cons.mp he with rfl | he
        · exact hlt
        · exact Std.TransCmp.lt_trans hlt (hhead e he)
      refine ⟨List.Pairwise.cons hgt h, ?_⟩
      rw [lookupOrdered_none _ _ fun e he h ↦ absurd (hgt e he) (by rw [h, Std.compare_self]; decide)]
      simp only [List.map_cons, List.sum_cons, Option.getD_none, zero_mul, add_zero]
      ring
    · next heq =>
      obtain rfl := Std.LawfulEqOrd.eq_of_compare heq
      refine ⟨List.Pairwise.cons hhead htail, ?_⟩
      simp only [lookupOrdered_cons, Std.compare_self, ↓reduceIte, Option.getD_some, List.map_cons, List.sum_cons]
      ring
    · next hgt =>
      obtain ⟨hasc, hsum⟩ := insertOrdered_sum φ key y tail htail
      refine ⟨List.Pairwise.cons (fun e he ↦ ?_) hasc, ?_⟩
      · rcases mem_insertOrdered he with rfl | he
        · exact Std.OrientedCmp.lt_of_gt hgt
        · exact hhead e he
      · simp only [lookupOrdered_cons, Std.OrientedCmp.lt_of_gt hgt, reduceCtorEq, ↓reduceIte, List.map_cons,
          List.sum_cons]
        linear_combination hsum

/-- A map built by `insertOrdered` from the terms `l` keeps its keys ascending, and its sum is the sum over the
terms. -/
theorem sum_foldl_insert [Std.TransOrd κ] [Std.LawfulEqOrd κ] (φ : κ → E) {α : Type} (key : α → κ) (value : α → E) :
    ∀ (l : List α) (map : List (κ × E)), Ascending map →
      let map' := l.foldl (fun map a ↦ insertOrdered (key a, (lookupOrdered map (key a)).getD 0 + value a) map) map
      Ascending map' ∧ (map'.map fun e ↦ e.2 * φ e.1).sum =
        (map.map fun e ↦ e.2 * φ e.1).sum + (l.map fun a ↦ value a * φ (key a)).sum
  | [], _, h => ⟨h, by simp⟩
  | a :: l, map, h => by
    obtain ⟨h', hsum⟩ := insertOrdered_sum φ (key a) ((lookupOrdered map (key a)).getD 0 + value a) map h
    obtain ⟨hasc, hsum'⟩ := sum_foldl_insert φ key value l _ h'
    refine ⟨hasc, ?_⟩
    rw [List.foldl_cons, hsum', List.map_cons, List.sum_cons]
    linear_combination hsum

theorem entryAdd_eq (map : List (κ × E)) (key : κ) (x : E) :
    (entryAdd map key (pure x) : ChannelM m _) =
      pure (insertOrdered (key, (lookupOrdered map key).getD 0 + x) map) := by
  unfold entryAdd
  cases lookupOrdered map key <;> simp

/-! ## The stacks -/

/-- A `foldlM` whose step is `g` on the first part of its state, and keeps `P` on the second part, gives the `foldl`
of `g` on the first part. -/
theorem foldlM_fst {α σ τ : Type} (P : τ → Prop) (g : σ → α → σ) {f : σ × τ → α → ChannelM m (σ × τ)}
    (h : ∀ s t a, P t → ∃ t', P t' ∧ f (s, t) a = pure (g s a, t')) :
    ∀ (l : List α) (s : σ) {t : τ}, P t → (do let x ← l.foldlM f (s, t); pure x.1 : ChannelM m σ) = pure (l.foldl g s)
  | [], _, _, _ => by simp
  | a :: l, s, t, ht => by
    obtain ⟨t', ht', hf⟩ := h s t a ht
    rw [List.foldlM_cons, hf, pure_bind, foldlM_fst P g h l (g s a) ht', List.foldl_cons]

theorem set_map_range (k i : ℕ) (F : ℕ → E) (x : E) :
    ((List.range k).map F).set i (((List.range k).map F)[i]! + x) =
      (List.range k).map fun g ↦ F g + if i = g then x else 0 := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ ↦ ?_
  simp only [List.length_set, List.length_map, List.length_range] at h₁
  by_cases hij : i = j
  · subst hij
    simp [h₁]
  · simp [hij]

/-- Adding each entry of a map into its stack gives each stack the sum over the entries of that stack. -/
theorem foldl_set (place : Column → E) : ∀ (map : List (Column × E)) (F : ℕ → E),
    map.foldl (fun out e ↦ out.set e.1.stack (out[e.1.stack]! + e.2 * place e.1)) ((List.range 3).map F) =
      (List.range 3).map fun g ↦ F g + (map.map fun e ↦ e.2 * if e.1.stack = g then place e.1 else 0).sum
  | [], F => by simp
  | e :: map, F => by
    rw [List.foldl_cons, set_map_range, foldl_set place map]
    refine List.map_congr_left fun g _ ↦ ?_
    by_cases hg : e.1.stack = g <;> simp [hg, add_assoc]

/-- **The verifier's stack weights are the form's weights at `r`.** -/
theorem weightsEq : WeightsEq := by
  intro m _ _ bus form r hfit
  have hat := mapM_congr_pure (m := m) (·.at r) (pointAt r) (fun point ↦ point_at_eq point r) bus.points.toList
  simp only [Bus.weights, hat, zero_eq, mul_eq, add_eq, entryAdd_eq, pure_bind, foldlM_pure']
  refine (foldlM_fst (m := m) (Cached r) (fun out e ↦ out.set e.1.stack
    (out[e.1.stack]! + e.2 * placeAt r e.1.vars (e.1.offset >>> e.1.vars))) ?_ _ _ (fun _ h ↦ by simp at h)).trans ?_
  · intro out places e hc
    obtain ⟨places', hc', hs⟩ := selector_eq (m := m) r e.1.offset e.1.vars places hc
    exact ⟨places', hc', by simp [hs]⟩
  congr 1
  rw [show List.replicate 3 (0 : E) = (List.range 3).map fun _ ↦ 0 from rfl,
    foldl_set fun c ↦ placeAt r c.vars (c.offset >>> c.vars)]
  refine List.map_congr_left fun g _ ↦ ?_
  rw [zero_add, (sum_foldl_insert (fun c : Column ↦ if c.stack = g then placeAt r c.vars (c.offset >>> c.vars) else 0)
    _ _ _ [] List.Pairwise.nil).2]
  unfold formWeight
  rw [rowValue_sum]
  simp only [List.map_nil, List.sum_nil, zero_add]
  congr 1
  refine List.map_congr_left fun jk hjk ↦ ?_
  obtain ⟨_, hpoint, _, hdiv, hfit, hp⟩ := hfit jk hjk
  exact weightTerm_eq bus.points r jk.2 g _ _ _ _ hpoint hdiv hfit hp

end Pi1.Proof

end
