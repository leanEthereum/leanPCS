-- New here: `linearise`'s known part and terms are the fingerprint's sum, when it drops nothing.
module

public import Pi1.Complete.Core.Rel.Values.Check

/-!
# `linearise` and the fingerprint

At column values `at_` with the sent ones given (`SentAt`: a sent column's value is its column's value), `linearise`
(`Pi1.Sound.Code.lineariseE`) splits `Σ_s w_s · tuple_s(at_)` into a known part and terms `k · column(at_)`
(`lineariseE_val`), when every monomial is one it keeps whole (`monoExact`). The prover's fingerprint
`fingerprintAt tuple weights β at_` is `β` plus that sum (`fingerprintAt_eq`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

section Values

variable (at_ : Nat → E)

/-- The terms' value `Σ k · at_(c)`. -/
def termsVal (terms : List (Nat × E)) : E := (terms.map fun p ↦ p.2 * at_ p.1).sum

/-- `linearise`'s accumulator's value: the known part and the terms'. -/
def accVal (acc : E × Array (Nat × E)) : E := acc.1 + termsVal at_ acc.2.toList

/-- A monomial's value `c · Π_i at_(i)`. -/
def monoVal (mc : List Nat × E) : E := mc.1.foldl (fun x i ↦ x * at_ i) mc.2

/-- The sent columns' values are the columns' values. -/
def SentAt (sent : Array (Option E)) : Prop := ∀ i v, sent[i]?.join = some v → v = at_ i

theorem sum_set_add (f : Nat × E → E) : ∀ (l : List (Nat × E)) (i : Nat) (h : i < l.length) (a : Nat × E),
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a
  | [], _, h, _ => absurd h (by simp)
  | x :: xs, 0, _, a => by simp; ring
  | x :: xs, i + 1, h, a => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    have := sum_set_add f xs i (by simpa using h) a
    linear_combination this

theorem addTermE_val (terms : Array (Nat × E)) (column : Nat) (c : E) :
    termsVal at_ (addTermE terms column c).toList = termsVal at_ terms.toList + c * at_ column := by
  unfold addTermE termsVal
  split
  · rename_i i hi
    have hlt : i < terms.size := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
    have hcol : terms[i].1 = column := by
      have := (Array.findIdx?_eq_some_iff_getElem.mp hi).2.1
      simpa using this
    have hget : terms[i]! = terms[i] := by simp [hlt]
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hget]
    have := sum_set_add (fun p ↦ p.2 * at_ p.1) terms.toList i (by simpa using hlt)
      (column, terms[i].2 + c)
    simp only [Array.getElem_toList] at this
    rw [hcol] at this
    linear_combination this
  · simp [Array.toList_push, List.sum_append]

theorem foldl_mul_zero : ∀ (m : List Nat), m.foldl (fun x i ↦ x * at_ i) (0 : E) = 0
  | [] => rfl
  | i :: m => by simp only [List.foldl_cons, zero_mul, foldl_mul_zero m]

theorem isSome_join' (sent : Array (Option E)) (i : Nat) :
    (sent[i]?.join).isSome = (sent.map Option.isSome).getD i false := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases sent[i]? <;> rfl

/-- **One step of `linearise`**: its value grows by the weight times the monomial's, when it keeps it whole. -/
theorem lineariseStepE_val (sent : Array (Option E)) (hsent : SentAt at_ sent) (width : Nat) (weight : E)
    (acc : E × Array (Nat × E)) (mc : List Nat × E)
    (hex : monoExact (sent.map Option.isSome) width mc = true) :
    accVal at_ (lineariseStepE sent weight acc mc) = accVal at_ acc + weight * monoVal at_ mc := by
  obtain ⟨known, terms⟩ := acc
  obtain ⟨monomial, coefficient⟩ := mc
  by_cases hc : coefficient = 0
  · subst hc
    simp [lineariseStepE, monoVal, foldl_mul_zero]
  · have hc' : (coefficient == 0) = false := by simp [hc]
    rw [monoExact, hc', Bool.false_or] at hex
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hex
    have hex' := hex
    rcases monomial with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
    · simp [lineariseStepE, hc, accVal, monoVal]
      ring
    · simp only [lineariseStepE, hc, ↓reduceIte]
      rcases hs : sent[i]?.join with _ | a
      · simp only [accVal, addTermE_val, monoVal, List.foldl_cons, List.foldl_nil]
        ring
      · simp only [accVal, monoVal, List.foldl_cons, List.foldl_nil, hsent i a hs]
        ring
    · simp only [lineariseStepE, hc, ↓reduceIte]
      rcases hs1 : sent[i]?.join with _ | a <;> rcases hs2 : sent[j]?.join with _ | b
      · exfalso
        have h1 : (sent.map Option.isSome).getD i false = false := by rw [← isSome_join', hs1]; rfl
        have h2 : (sent.map Option.isSome).getD j false = false := by rw [← isSome_join', hs2]; rfl
        have := hex'.2
        simp [h1, h2] at this
      · simp only [accVal, addTermE_val, monoVal, List.foldl_cons, List.foldl_nil, hsent j b hs2]
        ring
      · simp only [accVal, addTermE_val, monoVal, List.foldl_cons, List.foldl_nil, hsent i a hs1]
        ring
      · simp only [accVal, monoVal, List.foldl_cons, List.foldl_nil, hsent i a hs1, hsent j b hs2]
        ring
    · exact absurd hex'.1.1 (by simp)

/-- A form's value as the sum of its monomials' (`formAt`). -/
theorem formAt_eq (f : Form) : formAt f at_ = f.terms.foldl (fun s mc ↦ s + monoVal at_ mc) 0 := rfl

theorem foldl_add_shift {α : Type} (g : α → E) : ∀ (l : List α) (a : E),
    l.foldl (fun s x ↦ s + g x) a = a + l.foldl (fun s x ↦ s + g x) 0
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift g l (a + g x), foldl_add_shift g l (g x)]
    ring

/-- **A form's monomials through `linearise`**: the value grows by the weight times the form's value. -/
theorem formStep_val (sent : Array (Option E)) (hsent : SentAt at_ sent) (width : Nat) (weight : E) :
    ∀ (ts : List (List Nat × E)) (acc : E × Array (Nat × E)),
      (∀ mc ∈ ts, monoExact (sent.map Option.isSome) width mc = true) →
      accVal at_ (ts.foldl (lineariseStepE sent weight) acc) =
        accVal at_ acc + weight * ts.foldl (fun s mc ↦ s + monoVal at_ mc) 0
  | [], acc, _ => by simp
  | mc :: ts, acc, h => by
    simp only [List.foldl_cons]
    rw [formStep_val sent hsent width weight ts _ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)),
      lineariseStepE_val at_ sent hsent width weight acc mc (h mc (List.mem_cons_self ..)), zero_add,
      foldl_add_shift (monoVal at_) ts (monoVal at_ mc)]
    ring

/-- **`linearise`'s value**: the known part plus the terms' value is `Σ_s w_s · tuple_s(at_)`, over the tuple's
forms paired with the weights, when every monomial is kept whole. -/
theorem lineariseE_val (tuple : List Form) (weights : List E) (sent : Array (Option E)) (hsent : SentAt at_ sent)
    (width : Nat) (hex : ∀ f ∈ tuple, ∀ mc ∈ f.terms, monoExact (sent.map Option.isSome) width mc = true) :
    (lineariseE tuple weights sent).1 + termsVal at_ (lineariseE tuple weights sent).2 =
      (tuple.zip weights).foldl (fun s fw ↦ s + fw.2 * formAt fw.1 at_) 0 := by
  have key : ∀ (l : List (Form × E)) (acc : E × Array (Nat × E)), (∀ fw ∈ l, fw.1 ∈ tuple) →
      accVal at_ (l.foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc) acc) =
        accVal at_ acc + l.foldl (fun s fw ↦ s + fw.2 * formAt fw.1 at_) 0 := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons fw l ih =>
      intro acc hl
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)),
        formStep_val at_ sent hsent width fw.2 fw.1.terms acc (hex fw.1 (hl fw (List.mem_cons_self ..))),
        zero_add, foldl_add_shift (fun fw : Form × E ↦ fw.2 * formAt fw.1 at_) l (fw.2 * formAt fw.1 at_),
        formAt_eq]
      ring
  have h := key (tuple.zip weights) ((0 : E), #[]) (fun fw hfw ↦ (List.of_mem_zip hfw).1)
  simp only [accVal, termsVal, List.map_nil, List.sum_nil, add_zero, zero_add] at h
  exact h

/-- The prover's fingerprint's fold on pairs from index `n`, as the tuple zipped with the weights past `n`. -/
theorem zipIdx_fold (ws : List E) (g : Form → E) : ∀ (tuple : List Form) (n : Nat) (a : E),
    (tuple.zipIdx n).foldl (fun acc fs ↦ if fs.2 < ws.length then acc + ws.getD fs.2 0 * g fs.1 else acc) a =
      (tuple.zip (ws.drop n)).foldl (fun s fw ↦ s + fw.2 * g fw.1) a
  | [], _, _ => by simp
  | f :: fs, n, a => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    by_cases hn : n < ws.length
    · simp only [hn, ↓reduceIte]
      rw [List.drop_eq_getElem_cons hn, List.zip_cons_cons, List.foldl_cons,
        zipIdx_fold ws g fs (n + 1), List.getD_eq_getElem _ _ hn]
    · simp only [hn, ↓reduceIte]
      rw [zipIdx_fold ws g fs (n + 1), List.drop_eq_nil_of_le (by omega),
        List.drop_eq_nil_of_le (by omega), List.zip_nil_right, List.zip_nil_right]

/-- **The prover's fingerprint** is `β` plus `Σ_s w_s · tuple_s(at_)` over the tuple zipped with the weights. -/
theorem fingerprintAt_eq (tuple : List Form) (weights : Array E) (beta : E) :
    fingerprintAt tuple weights beta at_ =
      beta + (tuple.zip weights.toList).foldl (fun s fw ↦ s + fw.2 * formAt fw.1 at_) 0 := by
  have h := zipIdx_fold weights.toList (fun f ↦ formAt f at_) tuple 0 beta
  simp only [List.drop_zero, Array.length_toList] at h
  rw [← foldl_add_shift (fun fw : Form × E ↦ fw.2 * formAt fw.1 at_), ← h]
  unfold fingerprintAt
  congr 1
  funext acc fs
  obtain ⟨f, s⟩ := fs
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end Values

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.lineariseE_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.lineariseE_val

/-- info: 'Pi1.Complete.Core.Values.fingerprintAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.fingerprintAt_eq
