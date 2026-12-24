module

public import Pi2.Contract.Sim

/-!
# The replay's arithmetic is the verifier's

Each block of the replay's arithmetic (`Pi2.Contract.Replay`) gives nodes that stand for what the verifier
(`Spec.Pi2.Verifier`) computes of the elements its inputs stand for (`Ctx.Is`, lifted to lists and arrays by
`List.Forall₂`): the field operations, the inversion, `t`'s digits, `Ẑ_s(t)`, the running fractions, `γ`'s powers,
the linear forms and formulas, the public side, the row's cells from the fold values, `W`'s claim.
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

namespace Ctx

variable (C : Ctx)

/-- Nodes standing for a list of elements. -/
abbrev IsL (is : List Nat) (es : List E) : Prop := List.Forall₂ C.Is is es

/-- Nodes standing for an array of elements. -/
abbrev IsA (is : Array Nat) (es : Array E) : Prop := List.Forall₂ C.Is is.toList es.toList

/-! ## Operations -/

/-- A constant node stands for its constant. -/
theorem cnst_is (c : E) : Holds (cnst C.ix c) fun k ↦ C.Is k c := cnst_spec C.hg C.hix C.d c

/-- An add node stands for the sum. -/
theorem add_is {a b : Nat} {x y : E} (ha : C.Is a x) (hb : C.Is b y) :
    Holds (add C.ix a b) fun k ↦ C.Is k (x + y) := by
  refine (add_spec C.hg C.hix C.d ha.2 hb.2).weaken fun k hk ↦ ⟨?_, hk.2⟩
  rw [Ctx.V, hk.1]
  exact congrArg₂ _ ha.1 hb.1

/-- A mul node stands for the product. -/
theorem mul_is {a b : Nat} {x y : E} (ha : C.Is a x) (hb : C.Is b y) :
    Holds (mul C.ix a b) fun k ↦ C.Is k (x * y) := by
  refine (mul_spec C.hg C.hix C.d ha.2 hb.2).weaken fun k hk ↦ ⟨?_, hk.2⟩
  rw [Ctx.V, hk.1]
  exact congrArg₂ _ ha.1 hb.1

/-- `add3` gives the sum of three elements. -/
theorem add3_is {a b c : Nat} {x y z : E} (ha : C.Is a x) (hb : C.Is b y) (hc : C.Is c z) :
    Holds (add3 C.ix a b c) fun k ↦ C.Is k (x + y + z) := by
  unfold add3
  apply Holds.bind
  refine (C.add_is ha hb).weaken fun s hs ↦ ?_
  exact C.add_is hs hc

/-- A list's node `i`, when present, stands for element `i`. -/
theorem getElem?_is {is : List Nat} {es : List E} (h : C.IsL is es) (i : Nat) :
    Holds is[i]? fun k ↦ C.Is k (es.getD i 0) := by
  intro k hk
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.forall₂_iff_get.mp h |>.2 i hi (by omega)

/-- `atR` gives the node of element `i` of an array. -/
theorem atR_is {is : Array Nat} {es : Array E} (h : C.IsA is es) (i : Nat) :
    Holds (atR is i) fun k ↦ C.Is k (at! es i) := by
  intro k hk
  have h1 := C.getElem?_is h i k (by rw [Array.getElem?_toList]; exact hk)
  have e : at! es i = es.toList.getD i 0 := by
    rw [at!, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getD_eq_getElem?_getD]
  rw [e]
  exact h1

/-! ## Loops -/

omit C in
/-- A monadic fold keeps the relation to the verifier's fold. -/
theorem holds_foldlM {α β γ : Type} {f : α → γ → Option α} {F : β → γ → β} {R : α → β → Prop} (l : List γ)
    (hf : ∀ x ∈ l, ∀ a b, R a b → Holds (f a x) fun a' ↦ R a' (F b x)) :
    ∀ a b, R a b → Holds (l.foldlM f a) fun a' ↦ R a' (l.foldl F b) := by
  induction l with
  | nil => exact fun a b h ↦ Holds.some h
  | cons x l ih =>
    intro a b h
    simp only [List.foldlM_cons, List.foldl_cons]
    apply Holds.bind
    exact (hf x List.mem_cons_self a b h).weaken fun a' h' ↦
      ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) a' _ h'

omit C in
/-- A `mapM` gives nodes related to the verifier's `map`. -/
theorem holds_mapM {α β γ : Type} {f : γ → Option α} {F : γ → β} {R : α → β → Prop} (l : List γ)
    (hf : ∀ x ∈ l, Holds (f x) fun a ↦ R a (F x)) : Holds (l.mapM f) fun as ↦ List.Forall₂ R as (l.map F) := by
  induction l with
  | nil => exact Holds.some List.Forall₂.nil
  | cons x l ih =>
    simp only [List.mapM_cons, List.map_cons]
    apply Holds.bind
    refine (hf x List.mem_cons_self).weaken fun a ha ↦ ?_
    apply Holds.bind
    refine (ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)).weaken fun as has ↦ ?_
    exact Holds.pure (List.Forall₂.cons ha has)

omit C in
theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (forall₂_replicate h n)

theorem IsA.push {is : Array Nat} {es : Array E} {k : Nat} {e : E} (h : C.IsA is es) (hk : C.Is k e) :
    C.IsA (is.push k) (es.push e) := by
  simp only [IsA, Array.toList_push]
  exact List.rel_append h (List.Forall₂.cons hk List.Forall₂.nil)

/-- The last node of an array stands for the last element. -/
theorem back?_is {is : Array Nat} {es : Array E} (h : C.IsA is es) :
    Holds is.back? fun k ↦ C.Is k es.back! := by
  intro k hk
  have hl : is.size = es.size := by
    have := h.length_eq; simpa using this
  have hpos : 0 < is.size := by
    rcases Nat.eq_zero_or_pos is.size with h0 | h0
    · simp [Array.back?, h0] at hk
    · exact h0
  have e1 : is.back? = atR is (is.size - 1) := by simp [Array.back?, atR]
  have e2 : es.back! = at! es (es.size - 1) := by
    simp [Array.back!, at!, Array.getD_eq_getD_getElem?, getElem!_def, Array.getElem?_eq_getElem (by omega : es.size - 1 < es.size)]
  rw [e1] at hk
  rw [e2, ← hl]
  exact C.atR_is h _ k hk

/-! ## The blocks of `reduce` -/

/-- `powersR` gives the verifier's powers. -/
theorem powersR_is {x : Nat} {e : E} (hx : C.Is x e) (count : Nat) :
    Holds (powersR C.ix x count) fun r ↦ C.IsA r (powers e count) := by
  unfold powersR powers
  apply Holds.bind
  refine (C.cnst_is 1).weaken fun one hone ↦ ?_
  apply Holds.bind
  refine (holds_foldlM (R := fun (p : Array Nat × Nat) (q : Array E × E) ↦ C.IsA p.1 q.1 ∧ C.Is p.2 q.2)
    (F := fun (q : Array E × E) _ ↦ (q.1.push q.2, q.2 * e)) _ (fun _ _ p q h ↦ ?_) _ _ ⟨List.Forall₂.nil, hone⟩).weaken
    fun r hr ↦ Holds.pure hr.1
  apply Holds.bind
  refine (C.mul_is h.2 hx).weaken fun m hm ↦ Holds.pure ⟨Ctx.IsA.push C h.1 h.2, hm⟩

/-- `digitsR` gives the verifier's digits of `t`. -/
theorem digitsR_is {t : Nat} {e : E} (ht : C.Is t e) (m : Nat) :
    Holds (digitsR C.ix t m) fun r ↦ C.IsA r (digits e m) := by
  unfold digitsR digits
  refine holds_foldlM (R := C.IsA) _ (fun _ _ w we h ↦ ?_) _ _ (List.Forall₂.cons ht List.Forall₂.nil)
  apply Holds.bind
  refine (C.back?_is h).weaken fun x hx ↦ ?_
  apply Holds.bind
  refine (C.mul_is hx hx).weaken fun xx hxx ↦ ?_
  apply Holds.bind
  refine (C.add_is hxx hx).weaken fun y hy ↦ ?_
  exact Holds.pure (Ctx.IsA.push C h hy)

/-- `blockVanishingR` gives the verifier's `block_vanishing`. -/
theorem blockVanishingR_is (spec : VerifierSpec) {t : Nat} {e : E} (ht : C.Is t e) :
    Holds (blockVanishingR C.ix spec t) fun r ↦ C.IsA r (blockVanishing spec e) := by
  unfold blockVanishingR blockVanishing
  refine holds_foldlM (R := C.IsA) _ (fun s _ w we h ↦ ?_) _ _ (List.Forall₂.cons ht List.Forall₂.nil)
  apply Holds.bind
  refine (C.back?_is h).weaken fun z hz ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun c hc ↦ ?_
  apply Holds.bind
  refine (C.mul_is hz hz).weaken fun zz hzz ↦ ?_
  apply Holds.bind
  refine (C.mul_is hc hzz).weaken fun p hp ↦ ?_
  apply Holds.bind
  refine (C.add_is hz hp).weaken fun y hy ↦ ?_
  exact Holds.pure (Ctx.IsA.push C h hy)

/-- A running fraction's nodes. -/
def IsF : Option (Nat × Nat) → Option (E × E) → Prop
  | none, none => True
  | some (a, b), some (x, y) => C.Is a x ∧ C.Is b y
  | _, _ => False

/-- `addFractionR` gives the verifier's running fraction. -/
theorem addFractionR_is {acc : Option (Nat × Nat)} {accE : Option (E × E)} (h : C.IsF acc accE)
    {v d : Nat} {ve de : E} (hv : C.Is v ve) (hd : C.Is d de) :
    Holds (addFractionR C.ix acc v d) fun r ↦ C.IsF r (addFraction accE ve de) := by
  rcases acc with _ | ⟨a, b⟩ <;> rcases accE with _ | ⟨x, y⟩ <;> simp only [IsF] at h
  · exact Holds.pure ⟨hv, hd⟩
  · unfold addFractionR addFraction
    apply Holds.bind
    refine (C.mul_is h.1 hd).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.mul_is h.2 hv).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.add_is hm1 hm2).weaken fun n hn ↦ ?_
    apply Holds.bind
    refine (C.mul_is h.2 hd).weaken fun m3 hm3 ↦ ?_
    exact Holds.pure ⟨hn, hm3⟩

/-- `fractionOfR` gives the numerator and denominator of the verifier's fraction. -/
theorem fractionOfR_is {acc : Option (Nat × Nat)} {accE : Option (E × E)} (h : C.IsF acc accE) :
    Holds (fractionOfR C.ix acc) fun r ↦ C.Is r.1 (fractionOf accE).1 ∧ C.Is r.2 (fractionOf accE).2 := by
  rcases acc with _ | ⟨a, b⟩ <;> rcases accE with _ | ⟨x, y⟩ <;> simp only [IsF] at h
  · unfold fractionOfR
    apply Holds.bind
    refine (C.cnst_is 0).weaken fun z hz ↦ ?_
    apply Holds.bind
    refine (C.cnst_is 1).weaken fun o ho ↦ ?_
    exact Holds.pure ⟨hz, ho⟩
  · exact Holds.pure h

/-! ## Linear forms and formulas -/

variable {gs : Array Nat} {ge : Array E}

/-- `coeffR` gives the value of a coefficient at `γ`'s powers. -/
theorem coeffR_is (hg : C.IsA gs ge) (c : Coeff) :
    Holds (coeffR C.ix gs c) fun k ↦ C.Is k (c.eval (at! ge)) := by
  unfold coeffR Coeff.eval
  apply Holds.bind
  refine (C.cnst_is _).weaken fun v hv ↦ ?_
  apply Holds.bind
  refine (C.atR_is hg _).weaken fun x hx ↦ ?_
  exact C.mul_is hv hx

/-- `linR` gives the value of a linear form on the cells. -/
theorem linR_is (hg : C.IsA gs ge) (l : Lin) {cell : Nat → Option Nat} {cellE : Nat → E}
    (hc : ∀ i, Holds (cell i) fun k ↦ C.Is k (cellE i)) :
    Holds (linR C.ix l cell gs) fun k ↦ C.Is k (l.eval cellE (at! ge)) := by
  have hfold : ∀ init e, C.Is init e → Holds (l.terms.foldlM (fun acc (c, i) ↦ do
      add C.ix acc (← mul C.ix (← coeffR C.ix gs c) (← cell i))) init)
      fun k ↦ C.Is k (l.terms.foldl (fun acc (c, i) ↦ acc + c.eval (at! ge) * cellE i) e) := by
    intro init e hinit
    refine holds_foldlM (R := C.Is) _ (fun ⟨c, i⟩ _ a b h ↦ ?_) _ _ hinit
    apply Holds.bind
    refine (C.coeffR_is hg c).weaken fun k hk ↦ ?_
    apply Holds.bind
    refine (hc i).weaken fun v hv ↦ ?_
    apply Holds.bind
    refine (C.mul_is hk hv).weaken fun m hm ↦ ?_
    exact C.add_is h hm
  rcases l with ⟨terms, constant⟩
  rcases constant with _ | c
  · unfold linR Lin.eval
    apply Holds.bind
    exact (C.cnst_is 0).weaken fun init hinit ↦ hfold init 0 hinit
  · unfold linR Lin.eval
    apply Holds.bind
    exact (C.coeffR_is hg c).weaken fun init hinit ↦ hfold init _ hinit

/-- `formulaR` gives the value of a formula on the cells. -/
theorem formulaR_is (hg : C.IsA gs ge) (f : Formula) {cell : Nat → Option Nat} {cellE : Nat → E}
    (hc : ∀ i, Holds (cell i) fun k ↦ C.Is k (cellE i)) :
    Holds (formulaR C.ix f cell gs) fun k ↦ C.Is k (f.eval cellE (at! ge)) := by
  unfold formulaR Formula.eval
  apply Holds.bind
  refine (C.linR_is hg f.lin hc).weaken fun init hinit ↦ ?_
  refine holds_foldlM (R := C.Is) _ (fun ⟨c, a, b⟩ _ x y h ↦ ?_) _ _ hinit
  apply Holds.bind
  refine (C.linR_is hg a hc).weaken fun la hla ↦ ?_
  apply Holds.bind
  refine (C.linR_is hg b hc).weaken fun lb hlb ↦ ?_
  apply Holds.bind
  refine (C.mul_is hla hlb).weaken fun p hp ↦ ?_
  apply Holds.bind
  refine (C.coeffR_is hg c).weaken fun k hk ↦ ?_
  apply Holds.bind
  refine (C.mul_is hk hp).weaken fun m hm ↦ ?_
  refine (C.add_is h hm).weaken fun r hr ↦ ?_
  show C.Is r (y + c.eval (at! ge) * a.eval cellE (at! ge) * b.eval cellE (at! ge))
  rw [mul_assoc]
  exact hr

/-- `publicSideR` gives the verifier's public side. -/
theorem publicSideR_is (hg : C.IsA gs ge) (spec : VerifierSpec) {sc : Array Nat} {se : Array E}
    (hs : C.IsA sc se) {alpha : Nat} {ae : E} (ha : C.Is alpha ae) :
    Holds (publicSideR C.ix spec sc alpha gs) fun r ↦
      C.Is r.1 (publicSide spec se ae (at! ge)).1 ∧ C.Is r.2 (publicSide spec se ae (at! ge)).2 := by
  unfold publicSideR publicSide
  apply Holds.bind
  refine (holds_foldlM (R := C.IsF) _ (fun j _ acc accE h ↦ ?_) _ _ (by simp [IsF])).weaken
    fun acc hacc ↦ C.fractionOfR_is hacc
  apply Holds.bind
  refine (C.linR_is hg j.value (C.atR_is hs)).weaken fun v hv ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun p hp ↦ ?_
  apply Holds.bind
  refine (C.add_is ha hp).weaken fun d hd ↦ ?_
  exact C.addFractionR_is h hv hd

/-- `kappaShareR` gives the verifier's `κ` share. -/
theorem kappaShareR_is (spec : VerifierSpec) {t : Nat} {te : E} (ht : C.Is t te)
    {acc : Option (Nat × Nat)} {accE : Option (E × E)} (h : C.IsF acc accE) :
    Holds (kappaShareR C.ix spec t acc) fun r ↦ C.IsF r (kappaShare spec te accE) := by
  unfold kappaShareR kappaShare
  refine holds_foldlM (R := C.IsF) _ (fun ⟨pair, k⟩ _ a b h ↦ ?_) _ _ h
  apply Holds.bind
  refine (C.cnst_is _).weaken fun v hv ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun z hz ↦ ?_
  apply Holds.bind
  refine (C.add_is ht hz).weaken fun d hd ↦ ?_
  exact C.addFractionR_is h hv hd

/-- `paddedR` gives the verifier's padded point. -/
theorem paddedR_is {is : List Nat} {es : List E} (h : C.IsL is es) (vars : Nat) :
    Holds (paddedR C.ix is vars) fun r ↦ C.IsL r (padded es vars) := by
  unfold paddedR padded
  apply Holds.bind
  refine (C.cnst_is 0).weaken fun z hz ↦ Holds.pure ?_
  rw [h.length_eq]
  exact List.rel_append h (forall₂_replicate hz _)

/-! ## The inversion -/

omit C in
/-- `x + (Y + Y²)(x >> 64) + (1 + Y²)(x >> 128)` is `x^(2^64)`. -/
theorem frob_identity (e : E) :
    e + (yE + yE * yE) * ⟨e.c1, e.c2, 0⟩ + (1 + yE * yE) * ⟨e.c2, 0, 0⟩ = E.frobenius e := by
  have := instCharPK
  obtain ⟨a, b, c⟩ := e
  refine E.ext_c ?_ ?_ ?_ <;>
    simp only [yE, E.add_def, E.mul_def, E.one_def, E.frobenius_def, E.c0_ofLimbs, E.c1_ofLimbs,
      E.c2_ofLimbs] <;> ring_nf <;> reduce_mod_char!

theorem frobR_is {x : Nat} {e : E} (hx : C.Is x e) : Holds (frobR C.ix x) fun k ↦ C.Is k (E.frobenius e) := by
  unfold frobR
  apply Holds.bind
  intro u hu
  have hun := look_spec C.hix hu
  have hU : C.Is u ⟨e.c1, e.c2, 0⟩ := ⟨by rw [Ctx.V, V_bits64 C.hg C.d hun hx.2, show Base.Evm.V C.g C.d x = e from hx.1], by simp [isWord, hun]⟩
  apply Holds.bind
  intro v hv
  have hvn := look_spec C.hix hv
  have hV : C.Is v ⟨e.c2, 0, 0⟩ := ⟨by rw [Ctx.V, V_bits128 C.hg C.d hvn hx.2, show Base.Evm.V C.g C.d x = e from hx.1], by simp [isWord, hvn]⟩
  apply Holds.bind
  refine (C.cnst_is _).weaken fun c1 hc1 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hc1 hU).weaken fun cu hcu ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun c2 hc2 ↦ ?_
  apply Holds.bind
  refine (C.mul_is hc2 hV).weaken fun cv hcv ↦ ?_
  apply Holds.bind
  refine (C.add_is hx hcu).weaken fun s hs ↦ ?_
  refine (C.add_is hs hcv).weaken fun r hr ↦ ?_
  rwa [frob_identity] at hr

/-- `inverseR` gives the inverse. -/
theorem inverseR_is {x : Nat} {e : E} (hx : C.Is x e) : Holds (inverseR C.ix x) fun k ↦ C.Is k e⁻¹ := by
  unfold inverseR
  refine (inverseWith_spec C.hg C.hix C.d (fun a ha k hk ↦ ?_) hx.2).weaken fun k hk ↦ ⟨by rw [Ctx.V, hk.1, show Base.Evm.V C.g C.d x = e from hx.1], hk.2⟩
  have := C.frobR_is (x := a) ⟨rfl, ha⟩ k hk
  exact ⟨this.1, this.2⟩

/-! ## The row's cells and `W`'s claim (the fold values) -/

omit C in
/-- A `mapM` over inputs related to the verifier's gives nodes related to its `map`. -/
theorem holds_mapM₂ {α β γ δ : Type} {f : γ → Option α} {F : δ → β} {S : γ → δ → Prop} {R : α → β → Prop}
    {l : List γ} {lE : List δ} (hl : List.Forall₂ S l lE)
    (hf : ∀ x y, S x y → Holds (f x) fun a ↦ R a (F y)) :
    Holds (l.mapM f) fun as ↦ List.Forall₂ R as (lE.map F) := by
  induction hl with
  | nil => exact Holds.some List.Forall₂.nil
  | cons hxy _ ih =>
    simp only [List.mapM_cons, List.map_cons]
    apply Holds.bind
    refine (hf _ _ hxy).weaken fun a ha ↦ ?_
    apply Holds.bind
    exact ih.weaken fun as has ↦ Holds.pure (List.Forall₂.cons ha has)

omit C in
/-- Related lists stay related, with equal indices, after `zipIdx`. -/
theorem forall₂_zipIdx {α β : Type} {S : α → β → Prop} {l : List α} {lE : List β} (h : List.Forall₂ S l lE)
    (n : Nat) : List.Forall₂ (fun x y ↦ S x.1 y.1 ∧ x.2 = y.2) (l.zipIdx n) (lE.zipIdx n) := by
  induction h generalizing n with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons ⟨hxy, rfl⟩ (ih (n + 1))

/-- In bounds, node `j` of a list stands for element `j`. -/
theorem getD_is {is : List Nat} {es : List E} (h : C.IsL is es) {j : Nat} (hj : j < is.length) :
    C.Is (is.getD j 0) (es.getD j 0) := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  exact List.forall₂_iff_get.mp h |>.2 j hj (by omega)

omit C in
/-- A parent's two children in the verifier's fold of the row's cells. -/
def parentCells (we : Array E) (l : Nat) : Array E × Nat → List (Array E)
  | (parent, k) =>
    let half := 2 ^ l
    let z := at! we l + kE (point (2 * k))
    let d := (List.range half).map fun j ↦ at! parent j + at! parent (j + half)
    let even := (List.range half).map fun j ↦ at! parent j + z * d.getD j 0
    let odd := (List.range half).map fun j ↦ even.getD j 0 + d.getD j 0
    [even.toArray, odd.toArray]

omit C in
theorem foldCells_eq (we ae : Array E) (r : Nat) : foldCells we ae r =
    (((List.range r).reverse.foldl (fun layer l ↦ layer.zipIdx.flatMap (parentCells we l)) [ae]).map
      fun v ↦ at! v 0).toArray := rfl

/-- `parentCellsR` gives the verifier's parent cells. -/
theorem parentCellsR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) (l : Nat) {p : Array Nat × Nat}
    {pe : Array E × Nat} (hp : C.IsA p.1 pe.1) (hk : p.2 = pe.2) :
    Holds (parentCellsR C.ix w l p) fun cs ↦ List.Forall₂ C.IsA cs (parentCells we l pe) := by
  obtain ⟨parent, k⟩ := p
  obtain ⟨pe, k'⟩ := pe
  simp only at hp hk
  subst hk
  unfold parentCellsR parentCells
  apply Holds.bind
  refine (C.atR_is hw l).weaken fun x hx ↦ ?_
  apply Holds.bind
  refine (C.cnst_is _).weaken fun c hc ↦ ?_
  apply Holds.bind
  refine (C.add_is hx hc).weaken fun z hz ↦ ?_
  apply Holds.bind
  refine (holds_mapM (R := C.Is) (F := fun j ↦ at! pe j + at! pe (j + 2 ^ l)) _ fun j _ ↦
    Holds.bind ((C.atR_is hp j).weaken fun x hx ↦ Holds.bind ((C.atR_is hp _).weaken fun y hy ↦
      C.add_is hx hy))).weaken fun d hd ↦ ?_
  apply Holds.bind
  have hdl : d.length = 2 ^ l := by have := hd.length_eq; simpa using this
  refine (holds_mapM (R := C.Is) (F := fun j ↦ at! pe j + (at! we l + kE (point (2 * k))) *
      ((List.range (2 ^ l)).map fun j ↦ at! pe j + at! pe (j + 2 ^ l)).getD j 0) _ ?_).weaken
    fun even he ↦ ?_
  · intro j hj
    have hj' : j < d.length := by rw [hdl]; simpa using hj
    apply Holds.bind
    refine (C.atR_is hp j).weaken fun x hx ↦ ?_
    apply Holds.bind
    refine (C.mul_is hz (C.getD_is hd hj')).weaken fun y hy ↦ ?_
    exact C.add_is hx hy
  have hel : even.length = 2 ^ l := by have := he.length_eq; simpa using this
  apply Holds.bind
  refine (holds_mapM (R := C.Is) _ fun j hj ↦ C.add_is
    (C.getD_is he (by rw [hel]; simpa using hj))
    (C.getD_is hd (by rw [hdl]; simpa using hj))).weaken fun odd ho ↦ ?_
  exact Holds.pure (List.Forall₂.cons (by simpa [IsA] using he)
    (List.Forall₂.cons (by simpa [IsA] using ho) List.Forall₂.nil))

omit C in
/-- Flattening keeps two lists of lists related. -/
theorem forall₂_flatten {α β : Type} {R : α → β → Prop} {xss : List (List α)} {yss : List (List β)}
    (h : List.Forall₂ (List.Forall₂ R) xss yss) : List.Forall₂ R xss.flatten yss.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.rel_append hxy ih

/-- `foldCellsR` gives the verifier's cells from the fold values. -/
theorem foldCellsR_is {w : Array Nat} {we : Array E} (hw : C.IsA w we) {a : Array Nat} {ae : Array E}
    (ha : C.IsA a ae) (r : Nat) : Holds (foldCellsR C.ix w a r) fun k ↦ C.IsA k (foldCells we ae r) := by
  rw [foldCells_eq]
  unfold foldCellsR
  apply Holds.bind
  refine (holds_foldlM (R := List.Forall₂ C.IsA)
    (F := fun layer l ↦ layer.zipIdx.flatMap (parentCells we l)) _ (fun l _ layer layerE h ↦ ?_) _ _
    (List.Forall₂.cons ha List.Forall₂.nil)).weaken fun layers hl ↦ ?_
  · apply Holds.bind
    refine (holds_mapM₂ (forall₂_zipIdx h 0) (R := List.Forall₂ C.IsA) (F := parentCells we l)
      fun p pe hpe ↦ C.parentCellsR_is hw l hpe.1 hpe.2).weaken fun next hn ↦ Holds.pure ?_
    rw [List.flatMap_def]
    exact forall₂_flatten hn
  · refine Holds.map ?_
    refine (holds_mapM₂ hl (R := C.Is) (F := fun v ↦ at! v 0) fun v ve hv ↦ C.atR_is hv 0).weaken
      fun ks hks ↦ ?_
    simpa [IsA] using hks

omit C in
/-- `ρ, ρ², …`, `n` squarings. -/
def sqFold (rho : E) (n : Nat) : Array E :=
  (List.range n).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[rho]

omit C in
theorem size_sqFold (rho : E) (n : Nat) : (sqFold rho n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sqFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_push,
                     Nat.add_right_cancel_iff] at ih ⊢; exact ih

omit C in
theorem sqFold_take (rho : E) {r : Nat} (hr : 1 ≤ r) : (sqFold rho r).take r = sqFold rho (r - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e : sqFold rho (n + 1) = (sqFold rho n).push (let x := (sqFold rho n).back!; x * x) := by
    simp [sqFold, List.range_succ, List.foldl_append]
  rw [e, Nat.add_sub_cancel]
  apply Array.ext'
  rw [Array.take_eq_extract, Array.toList_extract, Array.toList_push, List.extract_eq_take_drop]
  simp only [Nat.sub_zero, List.drop_zero]
  rw [List.take_append_of_le_length (by simp [size_sqFold]), List.take_of_length_le (by simp [size_sqFold])]

/-- `witnessByValuesR` gives the point and value of the verifier's claim on `W`. -/
theorem witnessByValuesR_is {a : Array Nat} {ae : Array E} (ha : C.IsA a ae) {rho : Nat} {re : E}
    (hrho : C.Is rho re) {w : Array Nat} {we : Array E} (hw : C.IsA w we) {r : Nat} (hr : 1 ≤ r) (mm : Nat) :
    Holds (witnessByValuesR C.ix a rho w r mm) fun c ↦
      C.IsL c.1 (witnessByValues ae re we r mm).1 ∧ C.Is c.2 (witnessByValues ae re we r mm).2 := by
  unfold witnessByValuesR witnessByValues
  have hrhos : Holds ((List.range (r - 1)).foldlM (fun (out : Array Nat) _ ↦ do
      let x ← out.back?
      pure (out.push (← mul C.ix x x))) #[rho]) fun k ↦ C.IsA k (sqFold re (r - 1)) := by
    refine holds_foldlM (R := C.IsA) _ (fun _ _ out oe h ↦ ?_) _ _ (List.Forall₂.cons hrho List.Forall₂.nil)
    apply Holds.bind
    refine (C.back?_is h).weaken fun x hx ↦ ?_
    apply Holds.bind
    refine (C.mul_is hx hx).weaken fun y hy ↦ Holds.pure (Ctx.IsA.push C h hy)
  rw [show ((List.range r).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[re]).take r =
    sqFold re (r - 1) from sqFold_take re hr]
  apply Holds.bind
  refine hrhos.weaken fun rhos hrh ↦ ?_
  simp only [stackVars]
  apply Holds.bind
  refine (holds_foldlM (R := C.IsA) (F := fun f l ↦ ((List.range (2 ^ l)).map fun j ↦
      at! f j + at! (sqFold re (r - 1)) l * (at! f j + at! f (j + 2 ^ l))).toArray) _
    (fun l _ f fe h ↦ ?_) _ _ ha).weaken fun fold hf ↦ ?_
  · apply Holds.bind
    refine (holds_mapM (R := C.Is) _ fun j _ ↦ ?_).weaken fun next hn ↦ Holds.pure (by simpa [IsA] using hn)
    apply Holds.bind
    refine (C.atR_is h j).weaken fun x hx ↦ ?_
    apply Holds.bind
    refine (C.atR_is hrh l).weaken fun q hq ↦ ?_
    apply Holds.bind
    refine (C.atR_is h j).weaken fun x' hx' ↦ ?_
    apply Holds.bind
    refine (C.atR_is h _).weaken fun y hy ↦ ?_
    apply Holds.bind
    refine (C.add_is hx' hy).weaken fun s hs ↦ ?_
    apply Holds.bind
    refine (C.mul_is hq hs).weaken fun m hm ↦ ?_
    exact C.add_is hx hm
  · apply Holds.bind
    refine (C.paddedR_is (List.rel_append hrh (List.forall₂_take _ (List.forall₂_drop _ hw))) _).weaken
      fun pt hpt ↦ ?_
    apply Holds.bind
    exact (C.atR_is hf 0).weaken fun v hv ↦ Holds.pure ⟨hpt, hv⟩

end Ctx

end Pi2.Contract

end
