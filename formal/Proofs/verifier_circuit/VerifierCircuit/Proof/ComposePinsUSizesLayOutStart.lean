module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutGreater
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # The start of a group of the layout

`layOut` multiplies the start of a group by `mux [h before g] span_h 1` for each other group `h`. The comparison is
three-valued and each span is a constant power of `x` or a new gate output. So the start is a constant power of `x`, a
new gate output of its own fold, or the cells of one span. In the last case that span lies before the group, each
other group lies after it or has a constant span, and the constant spans before it multiply to 1.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- An element of the fold of a start holds a group as its source and count, its span and its index. -/
abbrev Other := ((Source × Nat) × Val) × Nat

/-- `[group h lies before group g]` read from the order, for the source `a` of `g` and `b` of `h`. -/
def beforeOf (O : Order) (a b : Source) (g h : Nat) : Option Val :=
  if h < g then (recorded O a b).map fun v => ⟨v.cells,1 + v.offset⟩ else recorded O b a

private theorem KeepsCompared.before {O O' : Order} (k : KeepsCompared O O') {a b : Source} {g h : Nat} {v : Val}
    (e : beforeOf O a b g h = some v) : beforeOf O' a b g h = some v := by
  unfold beforeOf at e ⊢
  split at e
  · rename_i lt
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [lt,↓reduceIte,k.lookup hw,Option.map_some]
  · rename_i lt
    simp only [lt,↓reduceIte]; exact k.lookup e

/-- The exponent of the span of a group is its count times `2^low` of its kappa. -/
def weight (T : Std.TreeMap Source Kappa compare) (y : Other) : Nat :=
  y.1.1.2 * 2 ^ ((T[y.1.1.1]?).map (·.oneHot.low)).getD 0

/-- The groups of `L` lie after group `g`, or lie before it with a constant span, and `E` is the sum of the exponents
of the spans before it. -/
def Consts (T : Std.TreeMap Source Kappa compare) (O : Order) (a : Source) (g : Nat) (L : List Other) (E : Nat) :
    Prop :=
  (∀ y ∈ L, beforeOf O a y.1.1.1 g y.2 = some (.constant 0) ∨
    beforeOf O a y.1.1.1 g y.2 = some (.constant 1) ∧ y.1.2 = .constant (LeanVM.Protocol.Verifier.gpow (weight T y))) ∧
  E = (L.map fun y => if beforeOf O a y.1.1.1 g y.2 = some (.constant 1) then weight T y else 0).sum

private theorem Consts.keeps {T : Std.TreeMap Source Kappa compare} {O O' : Order} {a : Source} {g : Nat}
    {L : List Other}
    {E : Nat} (h : Consts T O a g L E) (k : KeepsCompared O O') : Consts T O' a g L E := by
  refine ⟨fun y m => (h.1 y m).imp k.before fun ⟨b,c⟩ => ⟨k.before b,c⟩,?_⟩
  rw [h.2]
  congr 1
  refine List.map_congr_left fun y m => ?_
  rcases h.1 y m with e | ⟨e,_⟩
  · rw [e,k.before e]
  · rw [e,k.before e]

/-- A span is the constant power of `x` of its group or the alone cells of a new gate output since `n`. -/
def SpanOk (T : Std.TreeMap Source Kappa compare) (n : Nat) (t : Builder) (y : Other) : Prop :=
  y.1.2 = .constant (LeanVM.Protocol.Verifier.gpow (weight T y)) ∧ LeanVM.Protocol.Verifier.gpow (weight T y) ≠ 1 ∨
      GateOut n t y.1.2

/-- The start after the groups `pre` is a constant power of `x`, a new gate output since `n`, or the alone cells of the
span of a group before it whose other groups are constant and multiply to 1. -/
def StartOk (T : Std.TreeMap Source Kappa compare) (O : Order) (a : Source) (g n : Nat) (t : Builder)
    (pre : List Other) (acc : Val) : Prop :=
  (∃ E, acc = .constant (LeanVM.Protocol.Verifier.gpow E) ∧ Consts T O a g pre E) ∨ GateOut n t acc ∨
    ∃ y ∈ pre, AloneVal t acc ∧ acc.cells = y.1.2.cells ∧ beforeOf O a y.1.1.1 g y.2 = some (.constant 1) ∧
      ∃ E, LeanVM.Protocol.Verifier.gpow E = 1 ∧ Consts T O a g (pre.filter fun z => z.2 ≠ y.2) E

private theorem add_one_ne_zero {c : E} (h : c ≠ 1) : c + 1 ≠ 0 := fun e => h (by
  have := congrArg (· + 1) e
  simp only [add_assoc,LeanPcs.Field.add_self_E,add_zero,zero_add] at this
  exact this)

private theorem add_one_ne_one {c : E} (h : c ≠ 0) : c + 1 ≠ 1 := fun e => h (by simpa using e)

/-- One factor `mux before span 1` is the constant 1 where `before` is 0, the span where it is 1, else a new alone gate
output. -/
private theorem mux_factor {s t : Builder} {before span m : Val}
    (run : (mux before span (.constant 1)).run s = some (m,t)) (st : PinState s) (hb : Three before)
    (hs : (∃ c, span = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ span.cells ≠ none) :
    before = .constant 0 ∧ m = .constant 1 ∧ t = s ∨ before = .constant 1 ∧ m = span ∧ t = s ∨
      before.cells ≠ none ∧ GateOut s.parent.size t m := by
  rcases hb with rfl | rfl | hc
  · rw [mux_zero] at run; cases run; exact .inl ⟨rfl,rfl,rfl⟩
  · rw [mux_one] at run; cases run; exact .inr (.inl ⟨rfl,rfl,rfl⟩)
  refine .inr (.inr ⟨hc,?_⟩)
  have n1 : before ≠ .constant 1 := fun e => hc (by rw [e]; rfl)
  have n0 : before ≠ .constant 0 := fun e => hc (by rw [e]; rfl)
  unfold mux at run
  simp only [n1,n0,↓reduceIte] at run
  obtain ⟨d,u1,h1,run⟩ := build_bind run
  obtain ⟨p,u2,h2,h3⟩ := build_bind run
  obtain ⟨rfl,e1⟩ := add_none_right h1 rfl
  subst u1
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hc
  have g : GateOut s.parent.size u2 p := by
    rcases hs with ⟨c,rfl,c0,c1⟩ | sc
    · rcases mul_none_right h2 rfl with ⟨h,_⟩ | ⟨y,hy,hsc⟩
      · rw [hx] at h; cases h
      · exact scale_gate hsc st (add_one_ne_zero c1) (add_one_ne_one c0)
    · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp sc
      exact mul_gate h2 st hx hy
  obtain ⟨rfl,e3⟩ := add_none_right h3 rfl
  subst t
  exact g.cells rfl

private theorem Consts.append {T : Std.TreeMap Source Kappa compare} {O : Order} {a : Source} {g : Nat} {L : List Other}
    {E : Nat} (h : Consts T O a g L E) {y : Other} (hy : beforeOf O a y.1.1.1 g y.2 = some (.constant 0) ∨
      beforeOf O a y.1.1.1 g y.2 = some (.constant 1) ∧ y.1.2 = .constant (LeanVM.Protocol.Verifier.gpow (weight T y)))
          :
    Consts T O a g (L ++ [y]) (E + if beforeOf O a y.1.1.1 g y.2 = some (.constant 1) then weight T y else 0) := by
  refine ⟨fun z m => ?_,by rw [h.2,List.map_append,List.sum_append]; simp⟩
  rcases List.mem_append.mp m with m | m
  · exact h.1 z m
  · rw [List.mem_singleton.mp m]; exact hy

private theorem gpow_add (a b : Nat) : LeanVM.Protocol.Verifier.gpow a * LeanVM.Protocol.Verifier.gpow b =
    LeanVM.Protocol.Verifier.gpow (a + b) := by
  simp only [LeanVM.Protocol.Verifier.gpow,pow_add]

private theorem filter_last {pre : List Other} {y : Other} (fresh : ∀ z ∈ pre, z.2 ≠ y.2) :
    (pre ++ [y]).filter (fun z => z.2 ≠ y.2) = pre := by
  rw [List.filter_append,List.filter_eq_self.mpr fun z m => by simpa using fresh z m]; simp

private theorem filter_snoc {pre : List Other} {y : Other} {h : Nat} (ne : y.2 ≠ h) :
    (pre ++ [y]).filter (fun z => z.2 ≠ h) = pre.filter (fun z => z.2 ≠ h) ++ [y] := by
  rw [List.filter_append]; simp [ne]

/-- A value with cells times the constant 1 keeps its cells and the builder. -/
private theorem mul_one_cells {s t : Builder} {a r : Val} {x : Ext} (run : (a.mul (.constant 1)).run s = some (r,t))
    (hx : a.cells = some x) : r.cells = some x ∧ t = s := by
  rcases mul_none_right run rfl with ⟨h,_⟩ | ⟨x',hx',hsc⟩
  · rw [hx] at h; cases h
  · obtain ⟨rfl,rfl⟩ := scale_one hsc; rw [hx] at hx'; cases hx'; exact ⟨rfl,rfl⟩

/-- The start times one factor keeps the form of `StartOk`. -/
private theorem start_mul {T : Std.TreeMap Source Kappa compare} {O : Order} {a : Source} {g n k : Nat}
    {u w t : Builder} {pre : List Other} {acc before m r : Val} {y : Other} (hs : StartOk T O a g n u pre acc)
    (hb : beforeOf O a y.1.1.1 g y.2 = some before) (hy : SpanOk T k u y)
    (hm : before = .constant 0 ∧ m = .constant 1 ∧ w = u ∨ before = .constant 1 ∧ m = y.1.2 ∧ w = u ∨
      before.cells ≠ none ∧ GateOut u.parent.size w m)
    (qw : Quiet u w) (run : (acc.mul m).run w = some (r,t)) (sw : PinState w) (hn : n ≤ u.parent.size)
    (fresh : ∀ z ∈ pre, z.2 ≠ y.2) : StartOk T O a g n t (pre ++ [y]) r := by
  have le : n ≤ w.parent.size := Nat.le_trans hn qw.size
  -- The factor is 1, a constant span, a span with cells or a new gate output.
  have cases : (before = .constant 0 ∧ m = .constant 1 ∧ w = u) ∨
      (before = .constant 1 ∧ m = .constant (LeanVM.Protocol.Verifier.gpow (weight T y)) ∧ m = y.1.2 ∧ w = u ∧
        LeanVM.Protocol.Verifier.gpow (weight T y) ≠ 1) ∨
      (before = .constant 1 ∧ m = y.1.2 ∧ w = u ∧ GateOut k u m) ∨ GateOut u.parent.size w m := by
    rcases hm with h | ⟨h1,rfl,h3⟩ | ⟨_,g⟩
    · exact .inl h
    · rcases hy with ⟨e,hw⟩ | g
      · exact .inr (.inl ⟨h1,e,rfl,h3,hw⟩)
      · exact .inr (.inr (.inl ⟨h1,rfl,h3,g⟩))
    · exact .inr (.inr (.inr g))
  -- A product with cells on the left and a factor other than 1 is a new gate output.
  have gate (x : Ext) (hx : acc.cells = some x) (h1 : ¬(before = .constant 0 ∧ m = .constant 1 ∧ w = u)) :
      GateOut n t r := by
    rcases cases with h | ⟨_,e,_,_,ne1⟩ | ⟨_,_,rfl,g⟩ | g
    · exact absurd h h1
    · rw [e] at run
      exact (mul_constant_gate run sw (by rw [hx]; exact Option.some_ne_none x) (gpow_ne_zero _) ne1).mono le
    · obtain ⟨d,hd,_⟩ := g; exact (mul_gate run sw hx hd).mono le
    · obtain ⟨d,hd,_⟩ := g; exact (mul_gate run sw hx hd).mono le
  rcases hs with ⟨E,rfl,hc⟩ | g0 | ⟨y0,my0,al,cells0,b0,E,e1,hc0⟩
  · -- A constant start stays constant, or takes the cells of the factor.
    rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,em,emy,rfl,_⟩ | hcell
    · rcases mul_none_left run rfl with ⟨_,rfl,rfl⟩ | ⟨_,h,_⟩
      · refine .inl ⟨E,by simp [Val.constant],?_⟩
        simpa [hb,constant_one_ne_zero] using hc.append (.inl hb)
      · cases h
    · subst em
      rcases mul_none_left run rfl with ⟨_,rfl,rfl⟩ | ⟨_,h,_⟩
      · refine .inl ⟨E + weight T y,by simp [Val.constant,gpow_add],?_⟩
        simpa [hb] using hc.append (.inr ⟨hb,emy.symm⟩)
      · cases h
    · have mc : m.cells ≠ none := by
        rcases hcell with ⟨_,_,_,⟨d,hd,_⟩⟩ | ⟨d,hd,_⟩ <;> rw [hd] <;> exact Option.some_ne_none d
      rcases mul_none_left run rfl with ⟨h,_⟩ | ⟨z,hz,hsc⟩
      · exact absurd h mc
      by_cases e1 : LeanVM.Protocol.Verifier.gpow E = 1
      · rw [show (Val.constant (LeanVM.Protocol.Verifier.gpow E)).offset = 1 from e1] at hsc
        obtain ⟨rfl,rfl⟩ := scale_one hsc
        rcases hcell with ⟨rfl,rfl,rfl,g⟩ | g
        · refine .inr (.inr ⟨y,by simp,(g.cells hz.symm).alone,hz.symm,hb,E,e1,?_⟩)
          rw [filter_last fresh]; exact hc
        · exact .inr (.inl ((g.cells hz.symm).mono hn))
      · exact .inr (.inl ((scale_gate hsc sw (gpow_ne_zero E) e1).mono le))
  · -- A new gate output stays one.
    obtain ⟨x,hx,_⟩ := id g0
    by_cases h1 : before = .constant 0 ∧ m = .constant 1 ∧ w = u
    · obtain ⟨_,rfl,rfl⟩ := h1
      obtain ⟨hr,rfl⟩ := mul_one_cells run hx
      exact .inr (.inl (g0.cells (hr.trans hx.symm)))
    · exact .inr (.inl (gate x hx h1))
  · -- The cells of a span stay where the factor is 1.
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (by obtain ⟨x,hx,_⟩ := al; rw [hx]; exact Option.some_ne_none x :
      acc.cells ≠ none)
    by_cases h1 : before = .constant 0 ∧ m = .constant 1 ∧ w = u
    · obtain ⟨rfl,rfl,rfl⟩ := h1
      obtain ⟨hr,rfl⟩ := mul_one_cells run hx
      refine .inr (.inr ⟨y0,List.mem_append_left _ my0,⟨x,hr,?_⟩,hr.trans (hx.symm.trans cells0),b0,E,e1,?_⟩)
      · obtain ⟨x',hx',a'⟩ := al; rw [hx] at hx'; cases hx'; exact a'
      · rw [filter_snoc (fresh y0 my0).symm]
        simpa [hb,constant_one_ne_zero] using hc0.append (.inl hb)
    · exact .inr (.inl (gate x hx h1))

/-- A start of `StartOk` stays one in a later order and a quiet later builder. -/
theorem StartOk.keep {T : Std.TreeMap Source Kappa compare} {O O' : Order} {a : Source} {g n : Nat} {u u' : Builder}
    {pre : List Other} {acc : Val} (h : StartOk T O a g n u pre acc) (k : KeepsCompared O O') (q : Quiet u u') :
    StartOk T O' a g n u' pre acc := by
  rcases h with ⟨E,e,c⟩ | g0 | ⟨y,m,al,ce,b,E,e1,c⟩
  · exact .inl ⟨E,e,c.keeps k⟩
  · exact .inr (.inl (g0.quiet q))
  · exact .inr (.inr ⟨y,m,al.quiet q,ce,k.before b,E,e1,c.keeps k⟩)

/-- A span of `SpanOk` stays one in a quiet later builder. -/
theorem SpanOk.quiet {T : Std.TreeMap Source Kappa compare} {k : Nat} {u u' : Builder} {y : Other}
    (h : SpanOk T k u y) (q : Quiet u u') : SpanOk T k u' y :=
  h.imp_right fun g => g.quiet q

/-- The fold of a start keeps the form of `StartOk` over the groups it reads. -/
theorem start_fold (T : Std.TreeMap Source Kappa compare) (a : Source) (g n k : Nat) {old : List Word}
    {s₀ : Builder} : ∀ (rest pre : List Other) {u : Builder} {O : Order} {acc : Val},
      OrderOk u O → O.kappas = T → n ≤ u.parent.size → (∀ y ∈ rest, SpanOk T k u y) →
      ((pre ++ rest).map (·.2)).Nodup → StartOk T O a g n u pre acc →
      SSteps old s₀ u O (rest.foldlM (fun start (((other, _), span), h) => do
          let before ← if h < g then do (Val.constant 1).add (← Order.greater a other) else Order.greater other a
          start.mul (← mux before span (.constant 1)) : Val → Other → StateT Order Build Val) acc)
        fun t r O' => Quiet u t ∧ OrderOk t O' ∧ O'.kappas = O.kappas ∧ KeepsCompared O O' ∧
          StartOk T O' a g n t (pre ++ rest) r
  | [], pre, u, O, acc, ho, _, _, _, _, hs => by
    simpa using SSteps.pure ⟨Quiet.refl u,ho,rfl,KeepsCompared.refl O,hs⟩
  | (((other,c),span),h) :: rest, pre, u, O, acc, ho, hT, hn, hy, nd, hs => by
    rw [List.foldlM_cons]
    have fresh : ∀ z ∈ pre, z.2 ≠ h := fun z m e => by
      rw [List.map_append,List.nodup_append] at nd
      exact nd.2.2 z.2 (List.mem_map_of_mem m) h (by simp) e
    have hy0 := hy _ List.mem_cons_self
    refine SSteps.bind (R := fun t r O' => Quiet u t ∧ OrderOk t O' ∧ O'.kappas = O.kappas ∧ KeepsCompared O O' ∧
        StartOk T O' a g n t (pre ++ [(((other,c),span),h)]) r) ?_ fun u1 r1 O1 _ ⟨q1,ho1,hT1,k1,hs1⟩ => ?_
    · have hspan : (∃ c, span = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ span.cells ≠ none := by
        rcases hy0 with ⟨e,ne1⟩ | ⟨d,hd,_⟩
        · exact .inl ⟨_,e,gpow_ne_zero _,ne1⟩
        · exact .inr (by simp only at hd; rw [hd]; exact Option.some_ne_none d)
      -- The factor `mux before span 1` and the product, from a comparison read from the order.
      have tail {u2 : Builder} {O2 : Order} {b : Val} (q2 : Quiet u u2) (ho2 : OrderOk u2 O2)
          (hT2 : O2.kappas = O.kappas) (k2 : KeepsCompared O O2) (hb2 : beforeOf O2 a other g h = some b)
          (tb : Three b) :
          SSteps old s₀ u2 O2 (do
            let m ← liftM (mux b span (Val.constant 1))
            liftM (acc.mul m) : StateT Order Build Val) fun t r O' => Quiet u t ∧ OrderOk t O' ∧
              O'.kappas = O.kappas ∧ KeepsCompared O O' ∧ StartOk T O' a g n t (pre ++ [(((other,c),span),h)]) r := by
        refine SSteps.bind (SSteps.quiet (mux_quiet _ _ _) fun m w run st => mux_factor run st tb hspan)
          fun u3 m O3 _ ⟨e3,q3,hm⟩ => ?_
        subst O3
        exact BSteps.mono (SSteps.quiet (Val.mul_quiet _ _) fun r t run st =>
            start_mul (hs.keep k2 q2) hb2 (hy0.quiet q2) hm q3 run st (Nat.le_trans hn q2.size) fresh)
          fun t x ⟨e,q4,hs4⟩ => by
            rw [e]; exact ⟨q2.trans (q3.trans q4),ho2.grow (q3.trans q4).size,hT2,k2,hs4⟩
      dsimp only
      split
      · rename_i lt
        refine SSteps.bind (greater_ok a other ho) fun u3 v O3 _ ⟨q3,ho3,hT3,k3,hv,tv⟩ => ?_
        refine SSteps.bind (SSteps.quiet (p := O3) (Q := fun _ x => x = ⟨v.cells,1 + v.offset⟩) (Val.add_quiet _ _)
          fun x t run _ => (add_none_left run rfl).1) fun u4 b O4 _ ⟨e4,q4,hb⟩ => ?_
        subst O4 hb
        refine tail (q3.trans q4) (ho3.grow q4.size) hT3 k3 (by simp [beforeOf,lt,hv]) ?_
        rcases tv with rfl | rfl | hc
        · exact .inr (.inl rfl)
        · exact .inl (by simp [Val.constant,LeanPcs.Field.add_self_E])
        · exact .inr (.inr hc)
      · rename_i nlt
        exact SSteps.bind (greater_ok other a ho) fun u3 v O3 _ ⟨q3,ho3,hT3,k3,hv,tv⟩ =>
          tail q3 ho3 hT3 k3 (by simp [beforeOf,nlt,hv]) tv
    exact BSteps.mono (start_fold T a g n k rest (pre ++ [(((other,c),span),h)]) ho1 (hT1.trans hT)
        (Nat.le_trans hn q1.size) (fun z m => (hy z (List.mem_cons_of_mem _ m)).quiet q1) (by simpa using nd) hs1)
      fun t x ⟨q,o,e,kk,hs'⟩ => ⟨q1.trans q,o,e.trans hT1,k1.trans kk,by simpa using hs'⟩

/-- A sum of smaller terms is smaller. -/
theorem sum_map_mono {α : Type} {L : List α} {f f' : α → Nat} (h : ∀ y ∈ L, f y ≤ f' y) :
    (L.map f).sum ≤ (L.map f').sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h y (by simp)) (ih fun z m => h z (by simp [m]))

/-- A term is at most the sum. -/
theorem le_sum_map {α : Type} {L : List α} {f : α → Nat} {y : α} (m : y ∈ L) : f y ≤ (L.map f).sum := by
  induction L with
  | nil => simp at m
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

/-- With the exponents below the order, the constant spans before a start multiply to 1 only where no group of `L`
lies before it. -/
theorem consts_zero {T : Std.TreeMap Source Kappa compare} {O : Order} {a : Source} {g : Nat} {L : List Other}
    {E : Nat} (h : Consts T O a g L E) (e1 : LeanVM.Protocol.Verifier.gpow E = 1)
    (hb : (L.map (weight T)).sum < 2 ^ 64 - 1) (pos : ∀ y ∈ L, 0 < weight T y) :
    ∀ y ∈ L, beforeOf O a y.1.1.1 g y.2 = some (.constant 0) := by
  have le : E ≤ (L.map (weight T)).sum := by
    rw [h.2]; exact sum_map_mono fun y _ => by split <;> omega
  have zero : E = 0 := by
    by_contra ne
    exact gpow_ne_one (Nat.pos_of_ne_zero ne) (Nat.lt_of_le_of_lt le hb) e1
  intro y m
  rcases h.1 y m with e | ⟨e,_⟩
  · exact e
  · have := le_sum_map (f := fun y => if beforeOf O a y.1.1.1 g y.2 = some (.constant 1) then weight T y else 0) m
    simp only [e,↓reduceIte,← h.2] at this
    have := pos y m; omega

/-- `[h before g]` and `[g before h]` are a recorded comparison and its sum with 1, so not both are 0. -/
theorem before_both_zero {O : Order} {a b : Source} {g k : Nat} (ne : g ≠ k)
    (h1 : beforeOf O a b g k = some (.constant 0)) (h2 : beforeOf O b a k g = some (.constant 0)) : False := by
  unfold beforeOf at h1 h2
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have nlt : ¬ k < g := Nat.not_lt.mpr (Nat.le_of_lt lt)
    simp only [nlt,lt,↓reduceIte] at h1 h2
    simp [h1,Val.constant] at h2
  · have nlt : ¬ g < k := Nat.not_lt.mpr (Nat.le_of_lt lt)
    simp only [nlt,lt,↓reduceIte] at h1 h2
    simp [h2,Val.constant] at h1

end VerifierCircuit.Proof.Pins.Front
