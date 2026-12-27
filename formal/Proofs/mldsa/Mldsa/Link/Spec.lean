-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Sat
public import LeanPcs.Common.FieldLaws
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Basic

/-!
# Hoare-style specifications of the ML-DSA builder's runs

`GSpecAt m g P`: from the state `g` whose caches are sound (`CacheOk g`), the run of `m` extends the state (`Ext`),
keeps the caches sound, and its result and final state satisfy `P`. `GSpec m P` is the same from every state. The
caches' soundness is the builder's invariant: `konst`'s cache maps a word `w` to a source reading `K.ofLane w`, and
`squares`' cache maps a row `r` to a chain of sources from `.row r`, each the square of the previous, under every
valuation satisfying the state.

The postconditions are statements about every satisfying valuation (`Forced g p`: every `val` with `GSat val g` has
`p val`; `ForcedR g p`, every `val` satisfying the rows, `RSat val g`, a stronger statement, for the gadgets made of
rows alone), which extensions keep (`Forced.of_ext`, `ForcedR.of_ext`): the soundness direction.
Runs compose (`GSpecAt.bind`, `pure`, `mono`; `result` names the run's result and final state) and loops compose
through an invariant (`GSpecAt.forIn_list`, `GSpecAt.forIn_range`, `GSpecAt.foldlM_list`, `GSpecAt.mapM_list`).

The primitive gadgets (`spec_row`, `spec_bit`, `spec_free`, `spec_assertEq`, `spec_require`),
and the bit gadgets with their constant folding (`spec_not`, `spec_xor`, `spec_mul`, `spec_sqr`, `spec_or`,
`spec_andn`, `spec_mux`, `spec_chi`): each output's value as the gate expression of its inputs' values, for any
inputs (bits or not), the expressions of `Mldsa.Bits.Gadgets` (`notG_eq`, `xorG_eq`, …). A bit's value is a bit
(`spec_bit`: `v² = v`).
-/

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit

/-! ## Forced statements -/

/-- `p` holds at every valuation satisfying `g`. -/
def Forced (g : Gb) (p : (Src → K) → Prop) : Prop := ∀ val, GSat val g → p val

/-- Extensions keep what is forced. -/
theorem Forced.of_ext {g g' : Gb} {p : (Src → K) → Prop} (h : Ext g g') (hp : Forced g p) : Forced g' p :=
  fun val hv => hp val (hv.of_ext h)

/-- Forced statements are monotone. -/
theorem Forced.mono {g : Gb} {p q : (Src → K) → Prop} (hp : Forced g p) (h : ∀ val, GSat val g → p val → q val) :
    Forced g q :=
  fun val hv => h val hv (hp val hv)

/-- `p` holds at every valuation satisfying `g`'s rows (`RSat`): stronger than `Forced`. -/
def ForcedR (g : Gb) (p : (Src → K) → Prop) : Prop := ∀ val, RSat val g → p val

/-- Extensions keep what the rows force. -/
theorem ForcedR.of_ext {g g' : Gb} {p : (Src → K) → Prop} (h : Ext g g') (hp : ForcedR g p) : ForcedR g' p :=
  fun val hv => hp val (hv.of_ext h)

/-- What the rows force is forced. -/
theorem ForcedR.forced {g : Gb} {p : (Src → K) → Prop} (hp : ForcedR g p) : Forced g p :=
  fun val hv => hp val hv.toRSat

/-! ## The caches -/

/-- `sq` is a chain of squares from `y` under every valuation satisfying `g`. -/
def SqChain (g : Gb) (y : Src) (sq : Array Src) : Prop :=
  0 < sq.size ∧ sq.getD 0 .zero = y ∧
    Forced g fun val => ∀ i, i + 1 < sq.size →
      val (sq.getD (i + 1) .zero) = val (sq.getD i .zero) * val (sq.getD i .zero)

/-- Extensions keep a chain of squares. -/
theorem SqChain.of_ext {g g' : Gb} {y : Src} {sq : Array Src} (h : Ext g g') (hs : SqChain g y sq) :
    SqChain g' y sq :=
  ⟨hs.1, hs.2.1, hs.2.2.of_ext h⟩

/-- **The caches are sound**: `konst`'s entry for the word `w` reads `K.ofLane w`, `squares`' entry for row `r` is a
chain of squares from `.row r`, under every valuation satisfying `g`. -/
structure CacheOk (g : Gb) : Prop where
  /-- `konst`'s cache. -/
  consts : ∀ w s, g.consts.get? w = some s → Forced g fun val => val s = K.ofLane w
  /-- `squares`' cache. -/
  squares : ∀ r sq, g.squareCache.get? r = some sq → SqChain g (.row r) sq

/-- An extension with the same caches keeps them sound. -/
theorem CacheOk.of_ext {g g' : Gb} (h : Ext g g') (hc : g'.consts = g.consts)
    (hs : g'.squareCache = g.squareCache) (hok : CacheOk g) : CacheOk g' :=
  ⟨fun w s hw => (hok.consts w s (hc ▸ hw)).of_ext h, fun r sq hr => (hok.squares r sq (hs ▸ hr)).of_ext h⟩

/-- The empty builder's caches are sound. -/
theorem CacheOk.new : CacheOk Gb.new :=
  ⟨fun w s h => by simp [Gb.new] at h, fun r sq h => by simp [Gb.new] at h⟩

/-! ## Runs -/

/-- Run a gadget from a state. -/
def grun {α : Type} (m : GbM α) (g : Gb) : α × Gb := (m.run g).run

/-- Running `pure`. -/
theorem grun_pure {α : Type} (a : α) (g : Gb) : grun (pure a : GbM α) g = (a, g) := rfl

/-- Running a bind. -/
theorem grun_bind {α β : Type} (m : GbM α) (f : α → GbM β) (g : Gb) :
    grun (m >>= f) g = grun (f (grun m g).1) (grun m g).2 := rfl

/-- **From `g`**, with sound caches, the run of `m` extends the state, keeps the caches sound, and its result and
final state satisfy `P`. -/
def GSpecAt {α : Type} (m : GbM α) (g : Gb) (P : α → Gb → Prop) : Prop :=
  CacheOk g → Ext g (grun m g).2 ∧ CacheOk (grun m g).2 ∧ P (grun m g).1 (grun m g).2

/-- **From every state**: `P g` the postcondition from `g`. -/
def GSpec {α : Type} (m : GbM α) (P : Gb → α → Gb → Prop) : Prop := ∀ g, GSpecAt m g (P g)

/-- **`pure`**: its value, the state unchanged. -/
theorem GSpecAt.pure {α : Type} {a : α} {g : Gb} {P : α → Gb → Prop} (h : P a g) :
    GSpecAt (Pure.pure a : GbM α) g P :=
  fun hc => ⟨Ext.refl g, hc, h⟩

/-- **Runs compose**: the continuation's specification from every extension satisfying the first's postcondition. -/
theorem GSpecAt.bind {α β : Type} {m : GbM α} {f : α → GbM β} {g : Gb} {P : α → Gb → Prop}
    {Q : β → Gb → Prop} (hm : GSpecAt m g P)
    (hf : ∀ a g', Ext g g' → CacheOk g' → P a g' → GSpecAt (f a) g' Q) : GSpecAt (m >>= f) g Q := by
  intro hc
  obtain ⟨he, hc', hp⟩ := hm hc
  obtain ⟨he', hc'', hq⟩ := hf _ _ he hc' hp hc'
  rw [grun_bind]
  exact ⟨he.trans he', hc'', hq⟩

/-- A weaker postcondition. -/
theorem GSpecAt.mono {α : Type} {m : GbM α} {g : Gb} {P Q : α → Gb → Prop} (hm : GSpecAt m g P)
    (h : ∀ a g', Ext g g' → CacheOk g' → P a g' → Q a g') : GSpecAt m g Q := fun hc =>
  ⟨(hm hc).1, (hm hc).2.1, h _ _ (hm hc).1 (hm hc).2.1 (hm hc).2.2⟩

/-- A postcondition with the run's result and final state named. -/
theorem GSpecAt.result {α : Type} {m : GbM α} {g : Gb} {P : α → Gb → Prop}
    (hm : GSpecAt m g P) : GSpecAt m g fun a g' => (a, g') = grun m g ∧ P a g' :=
  fun hc => ⟨(hm hc).1, (hm hc).2.1, rfl, (hm hc).2.2⟩

/-- A mapped run. -/
theorem GSpecAt.map {α β : Type} {m : GbM α} {f : α → β} {g : Gb} {P : β → Gb → Prop}
    (hm : GSpecAt m g fun a g' => P (f a) g') : GSpecAt (f <$> m) g P := by
  rw [map_eq_pure_bind]
  exact hm.bind fun _ _ _ _ h => GSpecAt.pure h

/-- Extensions keep `P`. -/
def Mono {α : Type} (P : α → Gb → Prop) : Prop := ∀ a g g', Ext g g' → P a g → P a g'

/-! ## Loops -/

/-- **A `for` loop over a list**, through an invariant `I k s g` after `k` elements. -/
theorem GSpecAt.forIn_list {β δ : Type} (l : List δ) (f : δ → β → GbM (ForInStep β))
    (I : Nat → β → Gb → Prop) :
    ∀ (k : Nat) (init : β) (g : Gb), I k init g →
      (∀ i (hi : i < l.length) s g', Ext g g' → I (k + i) s g' →
        GSpecAt (f l[i] s) g' fun r g'' => ∃ s', r = .yield s' ∧ I (k + i + 1) s' g'') →
      GSpecAt (forIn l init f) g (I (k + l.length)) := by
  induction l with
  | nil => intro k init g h _; exact GSpecAt.pure h
  | cons x l ih =>
    intro k init g h hstep
    rw [List.forIn_cons]
    refine (hstep 0 (by simp) init g (Ext.refl g) h).bind fun r g1 he1 _ ⟨s', hr, hI⟩ => ?_
    subst hr
    have := ih (k + 1) s' g1 hI fun i hi s g' he hI' =>
      (hstep (i + 1) (by simp only [List.length_cons]; omega) s g' (he1.trans he)
        (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hI')).mono
        fun r g'' _ _ ⟨s'', hr', hI''⟩ => ⟨s'', hr', by rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega]; exact hI''⟩
    rw [show k + (x :: l).length = k + 1 + l.length by simp only [List.length_cons]; omega]
    exact this

/-- A `for` loop over `[a:b]` is one over `List.range' a (b − a)`. -/
theorem forIn_range_eq {m : Type → Type} [Monad m] {β : Type} (a b : Nat) (init : β)
    (f : Nat → β → m (ForInStep β)) : forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-- **A `for` loop over `[a:b]`**, through an invariant `I i s g` before the step `i` (`a ≤ i ≤ b`). -/
theorem GSpecAt.forIn_range {β : Type} (a b : Nat) (init : β) (f : Nat → β → GbM (ForInStep β))
    (I : Nat → β → Gb → Prop) (g : Gb) (h0 : I a init g)
    (hstep : ∀ i, a ≤ i → i < b → ∀ s g', Ext g g' → I i s g' →
      GSpecAt (f i s) g' fun r g'' => ∃ s', r = .yield s' ∧ I (i + 1) s' g'') :
    GSpecAt (forIn [a:b] init f) g (I (a + (b - a))) := by
  rw [forIn_range_eq]
  have := GSpecAt.forIn_list (List.range' a (b - a)) f (fun k s g => I k s g) a init g h0
    fun i hi s g' he hI => by
      simp only [List.length_range'] at hi
      simp only [List.getElem_range', Nat.one_mul]
      exact hstep (a + i) (by omega) (by omega) s g' he hI
  simpa only [List.length_range'] using this

/-- **A fold over a list**, through an invariant `I k s g` after `k` elements. -/
theorem GSpecAt.foldlM_list {β δ : Type} (l : List δ) (f : β → δ → GbM β) (I : Nat → β → Gb → Prop) :
    ∀ (k : Nat) (init : β) (g : Gb), I k init g →
      (∀ i (hi : i < l.length) s g', Ext g g' → I (k + i) s g' → GSpecAt (f s l[i]) g' (I (k + i + 1))) →
      GSpecAt (l.foldlM f init) g (I (k + l.length)) := by
  induction l with
  | nil => intro k init g h _; exact GSpecAt.pure h
  | cons x l ih =>
    intro k init g h hstep
    rw [List.foldlM_cons]
    refine (hstep 0 (by simp) init g (Ext.refl g) h).bind fun s1 g1 he1 _ hI => ?_
    have := ih (k + 1) s1 g1 hI fun i hi s g' he hI' => by
      have := hstep (i + 1) (by simp only [List.length_cons]; omega) s g' (he1.trans he)
        (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hI')
      rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega]
      exact this
    rw [show k + (x :: l).length = k + 1 + l.length by simp only [List.length_cons]; omega]
    exact this

/-- **`mapM` over a list**: element `i`'s result satisfies `P i` (kept by extensions). -/
theorem GSpecAt.mapM_list {α δ : Type} (l : List δ) (f : δ → GbM α) (P : Nat → α → Gb → Prop)
    (hP : ∀ i, Mono (P i)) :
    ∀ (g : Gb), (∀ i (hi : i < l.length) g', Ext g g' → GSpecAt (f l[i]) g' (P i)) →
      GSpecAt (l.mapM f) g fun as g' => as.length = l.length ∧ ∀ i (hi : i < as.length), P i as[i] g' := by
  induction l generalizing P with
  | nil => intro g _; exact GSpecAt.pure ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons x l ih =>
    intro g hstep
    rw [List.mapM_cons]
    refine (hstep 0 (by simp) g (Ext.refl g)).bind fun a g1 he1 _ ha => ?_
    refine (ih (fun i => P (i + 1)) (fun i => hP (i + 1)) g1 fun i hi g' he =>
      hstep (i + 1) (by simp only [List.length_cons]; omega) g' (he1.trans he)).bind
      fun as g2 he2 _ ⟨hlen, has⟩ => GSpecAt.pure ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact hP 0 a g1 g2 he2 ha
    | succ i => exact has i (by simpa using hi)

/-! ## The primitive gadgets -/

/-- Running `row`: the next row source, the row appended. -/
theorem grun_row (x y c : Src) (g : Gb) :
    grun (Gb.row x y c) g = (.row (publicRows + g.rows.size), { g with rows := g.rows.push ⟨x, y, c⟩ }) := rfl

/-- Pushing a row extends the state. -/
theorem ext_push_row (g : Gb) (r : Row) : Ext g { g with rows := g.rows.push r } :=
  ⟨by simp, List.prefix_refl _, List.prefix_refl _, id⟩

/-- **A row** holds its gate's value; it is the row `publicRows + |rows|`. -/
theorem spec_row (x y c : Src) (g : Gb) :
    GSpecAt (Gb.row x y c) g fun o g' => o = .row (publicRows + g.rows.size) ∧
      ForcedR g' fun val => val o = val y + val c + val x * val c := by
  intro hc
  rw [grun_row]
  refine ⟨ext_push_row g _, hc.of_ext (ext_push_row g _) rfl rfl, rfl, fun val hv => ?_⟩
  have := hv.rows g.rows.size (by simp)
  simpa [Array.getD_eq_getD_getElem?, gateV, Mldsa.Bits.gate] using this

/-- Running `bit`. -/
theorem grun_bit (g : Gb) :
    grun Gb.bit g = (.row (publicRows + g.rows.size),
      { g with bitRows := g.bitRows.push (publicRows + g.rows.size),
               rows := g.rows.push ⟨.row (publicRows + g.rows.size), .row (publicRows + g.rows.size),
                 .row (publicRows + g.rows.size)⟩ }) := rfl

/-- A bit's row `(v, v, v)` forces `v² = v`. -/
theorem sq_of_bitRow {v : K} (h : v = v + v + v * v) : v * v = v := by
  have h2 : v + v = 0 := CharTwo.add_self_eq_zero v
  rw [h2, zero_add] at h
  exact h.symm

/-- **A free bit**: the row `publicRows + |rows|`, recorded as a bit row, its value a bit (`v² = v`). -/
theorem spec_bit (g : Gb) :
    GSpecAt Gb.bit g fun o g' => o = .row (publicRows + g.rows.size) ∧
      (publicRows + g.rows.size) ∈ g'.bitRows ∧ ForcedR g' fun val => val o * val o = val o := by
  intro hc
  have he : Ext g (grun Gb.bit g).2 := by
    rw [grun_bit]
    exact ⟨by simp, by simp, List.prefix_refl _, id⟩
  refine ⟨he, hc.of_ext he rfl rfl, rfl, by simp [grun_bit], fun val hv => sq_of_bitRow ?_⟩
  rw [grun_bit] at hv ⊢
  have := hv.rows g.rows.size (by simp)
  simpa [Array.getD_eq_getD_getElem?, gateV, Mldsa.Bits.gate] using this

/-- Running `free`. -/
theorem grun_free (g : Gb) :
    grun Gb.free g = (.row (publicRows + g.rows.size),
      { g with rows := g.rows.push ⟨.zero, .row (publicRows + g.rows.size), .zero⟩ }) := rfl

/-- **A free cell**: the row `publicRows + |rows|`, unconstrained. -/
theorem spec_free (g : Gb) :
    GSpecAt Gb.free g fun o _ => o = .row (publicRows + g.rows.size) := by
  intro hc
  rw [grun_free]
  exact ⟨ext_push_row g _, hc.of_ext (ext_push_row g _) rfl rfl, rfl⟩

/-- Running `assertEq`. -/
theorem grun_assertEq (a b : Src) (g : Gb) :
    grun (Gb.assertEq a b) g = ((), { g with equal := g.equal.push (a, b) }) := rfl

/-- **`assert_eq`** forces `a = b`. -/
theorem spec_assertEq (a b : Src) (g : Gb) :
    GSpecAt (Gb.assertEq a b) g fun _ g' => Forced g' fun val => val a = val b := by
  intro hc
  rw [grun_assertEq]
  have he : Ext g { g with equal := g.equal.push (a, b) } := ⟨List.prefix_refl _, List.prefix_refl _, by simp, id⟩
  exact ⟨he, hc.of_ext he rfl rfl, fun val hv => hv.equal (a, b) (by simp)⟩

/-- **A value-free assertion**: if the final state is `ok`, the assertion held. -/
theorem spec_require (b : Bool) (g : Gb) :
    GSpecAt (Gb.require b) g fun _ g' => g'.ok = true → b = true := by
  intro hc
  cases b with
  | true => exact ⟨Ext.refl g, hc, fun _ => rfl⟩
  | false =>
    have hr : grun (Gb.require false) g = ((), { g with ok := false }) := rfl
    have he : Ext g { g with ok := false } := ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
      fun h => absurd h (by simp)⟩
    rw [hr]
    exact ⟨he, hc.of_ext he rfl rfl, fun h => absurd h (by simp)⟩

/-! ## The bit gadgets, constant folding included -/

/-- Characteristic-two ring arithmetic with the constants zero and one read through `hv : GSat val g`. -/
macro "char2" hv:term : tactic => `(tactic| (have := ($hv).zero; have := ($hv).one; grind))

/-- A row's postcondition rewritten to an expression of its inputs. -/
theorem spec_row_eq {x y c : Src} {g : Gb} {e : (Src → K) → K}
    (h : ∀ val, RSat val g → val y + val c + val x * val c = e val) :
    GSpecAt (Gb.row x y c) g fun o g' => ForcedR g' fun val => val o = e val :=
  (spec_row x y c g).mono fun _ _ he _ ⟨_, hf⟩ val hv => (hf val hv).trans (h val (hv.of_ext he))

/-- A folded constant's postcondition. -/
theorem spec_pure_eq {s : Src} {g : Gb} {e : (Src → K) → K} (h : ∀ val, RSat val g → val s = e val) :
    GSpecAt (Pure.pure s : GbM Src) g fun o g' => ForcedR g' fun val => val o = e val :=
  GSpecAt.pure h

/-- **NOT**: `1 + a`. -/
theorem spec_not (a : Src) (g : Gb) :
    GSpecAt (Gb.not a) g fun o g' => ForcedR g' fun val => val o = 1 + val a := by
  cases a
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_row_eq fun val hv => by char2 hv

/-- The last arm of `xor`: the constant zero on equal sources, else the row `(0, a, b)`. -/
theorem spec_xorLast (a b : Src) (g : Gb) :
    GSpecAt (if a = b then Pure.pure .zero else Gb.row .zero a b) g
      fun o g' => ForcedR g' fun val => val o = val a + val b := by
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl]
    exact spec_pure_eq fun val hv => by char2 hv
  · rw [ite_eq_right h]
    exact spec_row_eq fun val hv => by char2 hv

/-- `not` read as another expression. -/
theorem spec_not_eq (a : Src) (g : Gb) {e : (Src → K) → K} (h : ∀ val, RSat val g → 1 + val a = e val) :
    GSpecAt (Gb.not a) g fun o g' => ForcedR g' fun val => val o = e val :=
  (spec_not a g).mono fun _ _ he _ hf val hv => (hf val hv).trans (h val (hv.of_ext he))

/-- **XOR**: `a + b`, its constant folding and its equal-sources arm included. -/
theorem spec_xor (a b : Src) (g : Gb) :
    GSpecAt (Gb.xor a b) g fun o g' => ForcedR g' fun val => val o = val a + val b := by
  cases a <;> cases b
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_not_eq _ g fun val hv => by char2 hv
    | exact spec_xorLast _ _ g

/-- **AND** (`mul`): `a · b`. -/
theorem spec_mul (a b : Src) (g : Gb) :
    GSpecAt (Gb.mul a b) g fun o g' => ForcedR g' fun val => val o = val a * val b := by
  cases a <;> cases b
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_row_eq fun val hv => by char2 hv

/-- **Square**: `a²`. -/
theorem spec_sqr (a : Src) (g : Gb) :
    GSpecAt (Gb.sqr a) g fun o g' => ForcedR g' fun val => val o = val a * val a := by
  cases a
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_row_eq fun val hv => by char2 hv

/-- **OR**: `a + b + a·b`. -/
theorem spec_or (a b : Src) (g : Gb) :
    GSpecAt (Gb.or a b) g fun o g' => ForcedR g' fun val => val o = val a + val b + val a * val b := by
  cases a <;> cases b
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_row_eq fun val hv => by char2 hv

/-- **ANDN** (`b ∧ ¬a`): `(1 + a)·b`. -/
theorem spec_andn (a b : Src) (g : Gb) :
    GSpecAt (Gb.andn a b) g fun o g' => ForcedR g' fun val => val o = (1 + val a) * val b := by
  cases a <;> cases b
  all_goals first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact spec_not_eq _ g fun val hv => by char2 hv
    | exact spec_row_eq fun val hv => by char2 hv

/-- **MUX** (`s ? x1 : x0`): `x0 + s·(x0 + x1)`. -/
theorem spec_mux (s x0 x1 : Src) (g : Gb) :
    GSpecAt (Gb.mux s x0 x1) g fun o g' => ForcedR g' fun val => val o = val x0 + val s * (val x0 + val x1) := by
  unfold Gb.mux
  by_cases h : x0 = x1
  · subst h
    rw [ite_eq_left rfl]
    exact spec_pure_eq fun val hv => by char2 hv
  rw [ite_eq_right h]
  have hd : ∀ s', GSpecAt (do let d ← Gb.xor x0 x1; Gb.row s' x1 d) g
      fun o g' => ForcedR g' fun val => val o = val x0 + val s' * (val x0 + val x1) := fun s' =>
    (spec_xor x0 x1 g).bind fun d g1 _ _ hd => (spec_row s' x1 d g1).mono fun _ _ he _ ⟨_, hf⟩ val hv => by
      have h1 := hf val hv
      have h2 := hd val (hv.of_ext he)
      char2 hv
  cases s with
  | zero => exact spec_pure_eq fun val hv => by char2 hv
  | one => exact spec_pure_eq fun val hv => by char2 hv
  | three => exact hd _
  | row r => exact hd _
  | free => exact hd _

/-- **χ** (`a ⊕ (¬b ∧ c)`): `a + c + b·c`. -/
theorem spec_chi (a b c : Src) (g : Gb) :
    GSpecAt (Gb.chi a b c) g fun o g' => ForcedR g' fun val => val o = val a + val c + val b * val c := by
  cases b <;> cases c
  all_goals try first
    | exact spec_pure_eq fun val hv => by char2 hv
    | exact (spec_xor a _ g).mono fun _ _ he _ hf val hv => by
        have h1 := hf val hv
        have hv' := hv.of_ext he
        char2 hv'
    | exact spec_row_eq fun val hv => by char2 hv
  all_goals
    show GSpecAt (Gb.not _ >>= fun nb => Gb.xor a nb) g _
    refine (spec_not _ g).bind fun nb g1 _ _ hnb => (spec_xor a nb g1).mono fun _ _ he _ hf val hv => ?_
    have h1 := hf val hv
    have h2 := hnb val (hv.of_ext he)
    have hv' := hv.of_ext he
    char2 hv'

end Mldsa.Link

end
