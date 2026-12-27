-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Shake.Gadgets
public import Mldsa.Bits.Gadgets
public import Mathlib.Algebra.CharP.Two
import Base.Facts

@[expose] public section

/-!
# What the rows compute, over a ring of characteristic two

The meaning of a builder is relational, over any commutative ring `R` of characteristic two (the cells' field `K` or
`E`): a valuation `val` of the sources *satisfies* a builder (`Sat val b`) when it reads the constants zero and one
as `0` and `1` and every row from the anchors on holds its gate's value, `V = Y + C + X·C`. Only the rows' values
are constrained, not their shape: an input row `(r, r, r)` makes `V = V²`, a free cell `(0, r, 0)` nothing, so the
whole ML-DSA circuit's rows may be satisfied this way. A gadget only appends rows (`RowsExt`), so a valuation
satisfying a later builder satisfies every earlier one (`Sat.of_rowsExt`).

`Spec m b P`: from a builder past its anchors, the run of `m` only appends rows and its result satisfies `P`
(`Spec.bind`, `Spec.mapM_range`; a fold, `Mldsa.Shake.Spec.foldlM_range`). The gadgets' values, for every
satisfying valuation and whatever their inputs read (`spec_row`, `spec_notG`, `spec_xor`, `spec_chi`, the constant
folding and `Gb::xor`'s `a = b` arm included): `1 + a`, `a + c`, `a + c + b·c`. On bits (`Computes b a f`: `a`
reads the bit `f val` under every satisfying `val`), they are NOT, XOR and χ (`computes_notG`, `computes_xor`,
`computes_chi`). No loop-freeness is needed: these are statements about every satisfying valuation, the soundness
direction.
-/

namespace Mldsa.Shake

open Membership.F0.ChiCircuit
open Membership.F0.ChiCircuit.Builder (row notG)
open Mldsa.Bits (bitF)

variable {R : Type} [CommRing R] [CharP R 2]

/-! ## Bits in the ring -/

/-- XOR is addition. -/
theorem bitF_xor (p q : Bool) : bitF (R := R) p + bitF (R := R) q = bitF (R := R) (p ^^ q) := by
  cases p <;> cases q <;> simp [bitF, CharTwo.add_self_eq_zero]

/-- NOT is adding one. -/
theorem bitF_not (p : Bool) : 1 + bitF (R := R) p = bitF (R := R) (!p) := by
  cases p <;> simp [bitF, CharTwo.add_self_eq_zero]

/-- χ's row `(b, a, c)`: `a + c + b·c` is `a ⊕ (¬b ∧ c)`. -/
theorem bitF_chi (a b c : Bool) :
    (bitF a : R) + bitF c + bitF b * bitF c = bitF (a ^^ (!b && c)) := by
  cases a <;> cases b <;> cases c <;> simp [bitF, CharTwo.add_self_eq_zero]

/-! ## Satisfying valuations -/

/-- `b'` has the rows of `b` first. -/
structure RowsExt (b b' : Builder) : Prop where
  size_le : b.rows.size ≤ b'.rows.size
  rows_eq : ∀ r < b.rows.size, b'.rows.getD r .idle = b.rows.getD r .idle

/-- `RowsExt` is reflexive. -/
theorem RowsExt.refl (b : Builder) : RowsExt b b := ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- `RowsExt` is transitive. -/
theorem RowsExt.trans {b b' b'' : Builder} (h : RowsExt b b') (h' : RowsExt b' b'') : RowsExt b b'' :=
  ⟨Nat.le_trans h.size_le h'.size_le,
    fun r hr => (h'.rows_eq r (Nat.lt_of_lt_of_le hr h.size_le)).trans (h.rows_eq r hr)⟩

/-- The gate's value, `V = Y + C + X·C`, of a row under `val`. -/
def gate (val : Src → R) (r : Row) : R := Bits.gate (val r.x) (val r.y) (val r.c)

/-- `val` reads the constants zero and one as `0` and `1`, and every row of `b` from the anchors on holds its gate's
value. -/
def Sat (val : Src → R) (b : Builder) : Prop :=
  val .zero = 0 ∧ val .one = 1 ∧
    ∀ r, publicRows ≤ r → r < b.rows.size → val (.row r) = gate val (b.rows.getD r .idle)

omit [CharP R 2] in
/-- A valuation satisfying a builder satisfies every builder whose rows it extends. -/
theorem Sat.of_rowsExt {val : Src → R} {b b' : Builder} (h : RowsExt b b') (hv : Sat val b') : Sat val b :=
  ⟨hv.1, hv.2.1, fun r h1 h2 => by rw [hv.2.2 r h1 (Nat.lt_of_lt_of_le h2 h.size_le), h.rows_eq r h2]⟩

/-- `a` reads the bit `f val` under every valuation satisfying `b`. -/
def Computes (b : Builder) (a : Src) (f : (Src → R) → Bool) : Prop :=
  ∀ val : Src → R, Sat val b → val a = bitF (R := R) (f val)

omit [CharP R 2] in
/-- `Computes` survives an extension of the rows. -/
theorem Computes.of_rowsExt {b b' : Builder} {a : Src} {f : (Src → R) → Bool} (h : RowsExt b b')
    (ha : Computes b a f) : Computes b' a f :=
  fun val hv => ha val (hv.of_rowsExt h)

omit [CharP R 2] in
/-- `Computes` of a bit equal to the computed one under every satisfying valuation. -/
theorem Computes.congr {b : Builder} {a : Src} {f g : (Src → R) → Bool} (ha : Computes b a f)
    (h : ∀ val, Sat val b → f val = g val) : Computes b a g :=
  fun val hv => (ha val hv).trans (by rw [h val hv])

omit [CharP R 2] in
/-- The source zero computes `false`. -/
theorem computes_zero (b : Builder) : Computes (R := R) b .zero fun _ => false := fun _ hv => hv.1

omit [CharP R 2] in
/-- The source one computes `true`. -/
theorem computes_one (b : Builder) : Computes (R := R) b .one fun _ => true := fun _ hv => hv.2.1

/-! ## Runs -/

/-- From a builder past its anchors, the run of `m` only appends rows, and its result satisfies `P`. -/
def Spec {α : Type} (m : BuildM α) (b : Builder) (P : α → Builder → Prop) : Prop :=
  publicRows ≤ b.rows.size → RowsExt b (runBuild m b).2 ∧ P (runBuild m b).1 (runBuild m b).2

/-- Running a bind. -/
theorem runBuild_bind {α β : Type} (m : BuildM α) (f : α → BuildM β) (b : Builder) :
    runBuild (m >>= f) b = runBuild (f (runBuild m b).1) (runBuild m b).2 := rfl

/-- `pure` meets any postcondition its value and builder meet. -/
theorem Spec.pure {α : Type} {a : α} {b : Builder} {P : α → Builder → Prop} (h : P a b) :
    Spec (Pure.pure a : BuildM α) b P :=
  fun _ => ⟨RowsExt.refl b, h⟩

/-- Specifications compose along a bind. -/
theorem Spec.bind {α β : Type} {m : BuildM α} {f : α → BuildM β} {b : Builder}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hm : Spec m b P)
    (hf : ∀ a b', RowsExt b b' → P a b' → Spec (f a) b' Q) : Spec (m >>= f) b Q := by
  intro hb
  obtain ⟨he, hp⟩ := hm hb
  obtain ⟨he', hq⟩ := hf _ _ he hp (Nat.le_trans hb he.size_le)
  rw [runBuild_bind]
  exact ⟨he.trans he', hq⟩

/-- A specification's postcondition may be weakened. -/
theorem Spec.mono {α : Type} {m : BuildM α} {b : Builder} {P Q : α → Builder → Prop}
    (hm : Spec m b P) (h : ∀ a b', RowsExt b b' → P a b' → Q a b') : Spec m b Q :=
  fun hb => ⟨(hm hb).1, h _ _ (hm hb).1 (hm hb).2⟩

/-- A property of a result that appending rows keeps. -/
def Mono {α : Type} (P : α → Builder → Prop) : Prop := ∀ a b b', RowsExt b b' → P a b → P a b'

/-- **A loop of gadgets.** `mapM` of a gadget that, from any extension of `b`, gives a result satisfying `P x`
(kept by extensions): the results, one an element, satisfy `P`. -/
theorem Spec.mapM {α β : Type} (f : β → BuildM α) (l : List β) (b : Builder)
    (P : β → α → Builder → Prop) (hP : ∀ x, Mono (P x))
    (hf : ∀ x ∈ l, ∀ b', RowsExt b b' → Spec (f x) b' (P x)) :
    Spec (l.mapM f) b fun as b' =>
      as.length = l.length ∧ ∀ i (hi : i < l.length) (hi' : i < as.length), P l[i] as[i] b' := by
  induction l generalizing b with
  | nil => exact Spec.pure ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons x l ih =>
    rw [List.mapM_cons]
    refine Spec.bind (hf x (by simp) b (RowsExt.refl b)) fun a b' he ha => ?_
    refine Spec.bind (ih b' (fun y hy b'' he' => hf y (by simp [hy]) b'' (he.trans he')))
      fun as b'' he' ⟨hlen, has⟩ => Spec.pure ⟨by simp [hlen], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact hP x a b' b'' he' ha
    | succ i => exact has i (by simpa using hi) (by simpa using hi')

/-- `mapM` over `List.range n`, the element `k` specified by `P k`. -/
theorem Spec.mapM_range {α : Type} (f : Nat → BuildM α) (n : Nat) (b : Builder)
    (P : Nat → α → Builder → Prop) (hP : ∀ x, Mono (P x))
    (hf : ∀ x < n, ∀ b', RowsExt b b' → Spec (f x) b' (P x)) :
    Spec ((List.range n).mapM f) b fun as b' =>
      as.length = n ∧ ∀ i (hi : i < as.length), P i as[i] b' := by
  have := Spec.mapM f (List.range n) b P hP (fun x hx b' he => hf x (List.mem_range.mp hx) b' he)
  refine this.mono fun as b' _ ⟨hlen, has⟩ => ⟨by simpa using hlen, fun i hi => ?_⟩
  have hi' : i < (List.range n).length := by rw [hlen] at hi; exact hi
  have := has i hi' hi
  simpa using this

/-! ## The gadgets' values -/

/-- Running `row`: the next row index, the row appended. -/
theorem runBuild_row (x y c : Src) (b : Builder) :
    runBuild (row x y c) b = (.row b.rows.size, { b with rows := b.rows.push ⟨x, y, c⟩ }) := rfl

omit [CharP R 2] in
/-- **A row** holds its gate's value. -/
theorem spec_row (x y c : Src) (b : Builder) :
    Spec (row x y c) b fun o b' => ∀ val : Src → R, Sat val b' → val o = val y + val c + val x * val c := by
  intro hb
  rw [runBuild_row]
  refine ⟨⟨by simp, fun r hr => by simp only [Base.getD_push, hr.ne, ite_false]⟩, fun val hv => ?_⟩
  have := hv.2.2 b.rows.size hb (by simp)
  simpa [Base.getD_push, gate, Bits.gate] using this

/-- **NOT** (`Gb::not`): `1 + a`. -/
theorem spec_notG (a : Src) (b : Builder) :
    Spec (notG a) b fun o b' => ∀ val : Src → R, Sat val b' → val o = 1 + val a := by
  cases a with
  | zero => exact Spec.pure fun val hv => by rw [hv.1, hv.2.1, add_zero]
  | one => exact Spec.pure fun val hv => by rw [hv.1, hv.2.1, CharTwo.add_self_eq_zero]
  | three => exact (spec_row _ _ _ b).mono fun o b' _ h val hv => by rw [h val hv, hv.1, hv.2.1]; ring
  | row r => exact (spec_row _ _ _ b).mono fun o b' _ h val hv => by rw [h val hv, hv.1, hv.2.1]; ring
  | free => exact (spec_row _ _ _ b).mono fun o b' _ h val hv => by rw [h val hv, hv.1, hv.2.1]; ring

/-- The last arm of `Gb::xor`: the constant zero when `a = c`, else the row `(0, a, c)`; `a + c` either way. -/
theorem spec_xorLast (a c : Src) (b : Builder) :
    Spec (if a = c then pure .zero else row .zero a c) b
      fun o b' => ∀ val : Src → R, Sat val b' → val o = val a + val c := by
  by_cases h : a = c
  · subst h
    rw [ite_eq_left rfl]
    exact Spec.pure fun val hv => by rw [hv.1, CharTwo.add_self_eq_zero]
  · rw [ite_eq_right h]
    exact (spec_row _ _ _ b).mono fun o b' _ h val hv => by rw [h val hv, hv.1]; ring

/-- **XOR** (`Gb::xor`): `a + c`, its constant folding and its `a = c` arm included. -/
theorem spec_xor (a c : Src) (b : Builder) :
    Spec (Gb.xor a c) b fun o b' => ∀ val : Src → R, Sat val b' → val o = val a + val c := by
  have nz : ∀ (s : Src) (b : Builder), Spec (notG s) b fun o b' => ∀ val : Src → R, Sat val b' →
      val o = val s + val .one := fun s b =>
    (spec_notG s b).mono fun o b' _ h val hv => by rw [h val hv, hv.2.1, add_comm]
  have no : ∀ (s : Src) (b : Builder), Spec (notG s) b fun o b' => ∀ val : Src → R, Sat val b' →
      val o = val .one + val s := fun s b =>
    (spec_notG s b).mono fun o b' _ h val hv => by rw [h val hv, hv.2.1]
  cases a <;> cases c
  all_goals first
    | exact Spec.pure fun val hv => by simp only [hv.1, hv.2.1, zero_add, add_zero, CharTwo.add_self_eq_zero]
    | exact nz _ b
    | exact no _ b
    | exact spec_xorLast _ _ b

/-- **χ** (`Gb::chi`): `a + c + b·c`, its constant folding included. -/
theorem spec_chi (a bb c : Src) (b : Builder) :
    Spec (Gb.chi a bb c) b fun o b' => ∀ val : Src → R, Sat val b' → val o = val a + val c + val bb * val c := by
  cases bb <;> cases c
  all_goals try first
    | exact Spec.pure fun val hv => by
        simp only [hv.1, hv.2.1, mul_zero, add_zero, one_mul, add_assoc, CharTwo.add_self_eq_zero]
    | exact (spec_xor a _ b).mono fun o b' _ h val hv => by rw [h val hv, hv.1]; ring
    | exact (spec_row _ _ _ b).mono fun o b' _ h val hv => h val hv
  -- the NOT and the XOR when `c` is one
  all_goals
    show Spec (notG _ >>= fun nb => Gb.xor a nb) b _
    refine Spec.bind (spec_notG (R := R) _ b) fun nb b1 _ hnb =>
      (spec_xor (R := R) a nb b1).mono fun o b' he h val hv => ?_
    rw [h val hv, hnb val (hv.of_rowsExt he), hv.2.1]
    ring

/-! ## On bits -/

/-- NOT on bits. -/
theorem computes_notG {a : Src} {b : Builder} {f : (Src → R) → Bool} (ha : Computes b a f) :
    Spec (notG a) b fun o b' => Computes b' o fun val => !f val :=
  (spec_notG a b).mono fun o b' he h val hv => by rw [h val hv, ha val (hv.of_rowsExt he), bitF_not]

/-- XOR on bits. -/
theorem computes_xor {a c : Src} {b : Builder} {f g : (Src → R) → Bool} (ha : Computes b a f)
    (hc : Computes b c g) : Spec (Gb.xor a c) b fun o b' => Computes b' o fun val => f val ^^ g val :=
  (spec_xor a c b).mono fun o b' he h val hv => by
    rw [h val hv, ha val (hv.of_rowsExt he), hc val (hv.of_rowsExt he), bitF_xor]

/-- χ on bits: `a ⊕ (¬b ∧ c)`. -/
theorem computes_chi {a bb c : Src} {b : Builder} {fa fb fc : (Src → R) → Bool} (ha : Computes b a fa)
    (hb : Computes b bb fb) (hc : Computes b c fc) :
    Spec (Gb.chi a bb c) b fun o b' => Computes b' o fun val => fa val ^^ (!fb val && fc val) :=
  (spec_chi a bb c b).mono fun o b' he h val hv => by
    rw [h val hv, ha val (hv.of_rowsExt he), hb val (hv.of_rowsExt he), hc val (hv.of_rowsExt he), bitF_chi]

omit [CharP R 2] in
/-- `Computes` is kept by appending rows. -/
theorem computes_mono (f : (Src → R) → Bool) : Mono fun (a : Src) b => Computes b a f :=
  fun _ _ _ h ha => ha.of_rowsExt h

end Mldsa.Shake

end
