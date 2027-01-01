module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.ComposePinsUSizesSelect
public import VerifierCircuit.Proof.SizesUBase
import all VerifierCircuit.Proof.FinishWhirUClassesReach

/-! # The entries of a one-hot reach its selection of distinct constants through the gates

`Feeds b v w` states that each cell word of `v` reaches a cell word of `w` through the gates of `b`. A sum feeds its
two operands where their cells differ (`Val.add_feeds`), a product with a value other than the constant zero feeds the
other factor (`Val.mul_feeds`), and the limbs of a value of cells feed on its cells (`Val.limbs_feeds`).
`OneHot.select` of pairwise distinct nonzero constants, such as the level words of the heights of a tree, reads each
entry with cells by a product with its constant, or takes the entry itself at the constant one, and sums the products.
Each product and each partial sum of two or more entries is a new gate output, so no sum cancels, and the selection
feeds on each entry that is allocated before it (`OneHot.select_feeds`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open Pins.Front (addPair addProduct build_bind)
attribute [local instance] growthInvariant

/-- Each cell word of `v` reaches a cell word of `w` through the gates of `b`. -/
def Feeds (b : Builder) (v w : Val) : Prop :=
  ∀ c ∈ v.cells, ∀ i ∈ c.toList, Reaches b (fun j => ∃ d ∈ w.cells, j ∈ d.toList) i

theorem Feeds.refl (b : Builder) (v : Val) : Feeds b v v := fun c hc _ hi => .here ⟨c, hc, hi⟩

theorem Feeds.trans {b : Builder} {u v w : Val} (h : Feeds b u v) (k : Feeds b v w) : Feeds b u w :=
  fun c hc i hi => (h c hc i hi).move (fun _ => id) fun _ ⟨d, hd, m⟩ => k d hd _ m

theorem Feeds.grow {s b : Builder} {v w : Val} (h : Feeds s v w) (gates : ∀ g ∈ s.circuit.gates, g ∈ b.circuit.gates) :
    Feeds b v w :=
  fun c hc i hi => (h c hc i hi).move gates fun _ m => .here m

/-- Each operand word of a gate reaches its output. -/
private theorem gate_reaches {s t : Builder} {x y z d : Ext} (run : (gate x y z).run s = some (d, t)) {i : Word}
    (hi : i ∈ x.toList ∨ i ∈ y.toList ∨ i ∈ z.toList) : Reaches t (· ∈ d.toList) i :=
  .gate (emitted_raw_gate run) (.here (by simp)) (by simp only [gateSlots, List.mem_append]; tauto)

/-- A product of cells `x` with a nonzero constant has cells that each word of `x` reaches. At the constant one they
are `x` and the builder stays, else they are the new output of a gate. -/
theorem Val.scale_feeds {s t : Builder} {x : Ext} {k l : E} {r : Val} (l0 : l ≠ 0)
    (run : (Val.scale x k l).run s = some (r, t)) :
    ∃ d, r.cells = some d ∧ (∀ i ∈ x.toList, Reaches t (· ∈ d.toList) i) ∧
      (l = 1 ∧ d = x ∧ t = s ∨ s.values.size ≤ d[0] ∧ Bounded d t) := by
  by_cases l1 : l = 1
  · simp only [Val.scale, l1, ↓reduceIte] at run
    cases run
    exact ⟨x, rfl, fun i hi => .here hi, .inl ⟨l1, rfl, rfl⟩⟩
  simp only [Val.scale, l0, l1, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨K, s₁⟩, consts, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨d, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨fresh, bound, -⟩ := gate_out g
  exact ⟨d, rfl, fun i hi => gate_reaches g (.inl hi),
    .inr ⟨((limbs_ports _).eq consts).size.trans fresh, bound⟩⟩

/-- The limbs of a value of cells `y` are its cells or the new output of a gate that reads them. -/
theorem Val.limbs_feeds {s t : Builder} {v : Val} {y z : Ext} (hy : v.cells = some y)
    (run : v.limbs.run s = some (z, t)) : ∀ i ∈ y.toList, Reaches t (· ∈ z.toList) i := by
  obtain ⟨cells, k⟩ := v
  cases hy
  by_cases k0 : k = 0
  · simp only [Val.limbs, k0, ↓reduceIte] at run
    cases run
    exact fun i hi => .here hi
  simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨K, s₁⟩, -, g⟩ := Option.bind_eq_some_iff.mp run
  exact fun i hi => gate_reaches g (.inl hi)

/-- A product with a value other than the constant zero feeds on the other factor. -/
theorem Val.mul_feeds {s t : Builder} {a b r : Val} (a0 : a ≠ .constant 0) (run : (a.mul b).run s = some (r, t)) :
    Feeds t b r := by
  obtain ⟨xa, k⟩ := a
  obtain ⟨yb, l⟩ := b
  intro y hy i hi
  cases hy
  cases xa with
  | none =>
    have k0 : k ≠ 0 := fun h => a0 (by rw [h]; rfl)
    simp only [Val.mul] at run
    obtain ⟨d, hd, reach, -⟩ := Val.scale_feeds k0 run
    exact (reach i hi).move (fun _ => id) fun j hj => .here ⟨d, hd, hj⟩
  | some x =>
    have out {d : Ext} {u : Builder} (g : (gate x y x).run s = some (d, u) ∨ (gate x y y).run s = some (d, u))
        (e : (Val.fromLimbs d, u) = (r, t)) : Reaches t (fun j => ∃ c ∈ r.cells, j ∈ c.toList) i := by
      cases e
      rcases g with g | g <;>
        exact (gate_reaches g (.inr (.inl hi))).move (fun _ => id) fun j hj => .here ⟨d, rfl, hj⟩
    by_cases c₁ : (k = 0 && l = 1) = true
    · simp only [Val.mul, c₁, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      exact out (.inl g) (Option.some.inj done)
    by_cases c₂ : (k = 1 && l = 0) = true
    · simp only [Val.mul, c₁, c₂, ↓reduceIte] at run
      obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      exact out (.inr g) (Option.some.inj done)
    simp only [Val.mul, c₁, c₂, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨x', s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    by_cases l1 : l = 1
    · simp only [l1, ↓reduceIte] at run
      obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact (gate_reaches g (.inr (.inl hi))).move (fun _ => id) fun j hj => .here ⟨d, rfl, hj⟩
    simp only [l1, ↓reduceIte] at run
    obtain ⟨⟨y', s₂⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨d, u⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have last := (KeepsPorts.gate _ _ _).eq g
    exact ((Val.limbs_feeds rfl lim i hi).move last.gates fun j hj => gate_reaches g (.inr (.inl hj))).move
      (fun _ => id) fun j hj => .here ⟨d, rfl, hj⟩

/-- A sum of values whose cells differ feeds on both. It is one of them and the builder stays, or its cells are the
new output of a gate. -/
theorem Val.add_feeds {s t : Builder} {a b r : Val} (ne : ∀ x, a.cells = some x → b.cells ≠ some x)
    (run : (a.add b).run s = some (r, t)) :
    Feeds t a r ∧ Feeds t b r ∧
      (t = s ∧ (r.cells = a.cells ∧ b.cells = none ∨ r.cells = b.cells ∧ a.cells = none) ∨
        ∃ d, r.cells = some d ∧ s.values.size ≤ d[0] ∧ Bounded d t) := by
  obtain ⟨xa, k⟩ := a
  obtain ⟨yb, l⟩ := b
  cases xa with
  | none =>
    cases yb with
    | none =>
      simp only [Val.add] at run; cases run
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    | some y =>
      simp only [Val.add] at run; cases run
      exact ⟨fun _ h => (nomatch h), Feeds.refl _ _, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩
  | some x =>
    cases yb with
    | none =>
      simp only [Val.add] at run; cases run
      exact ⟨Feeds.refl _ _, fun _ h => (nomatch h), .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    | some y =>
      have xy : (x == y) = false := by simpa using (ne x rfl).symm
      simp only [Val.add, xy, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_map] at run
      obtain ⟨⟨cells, u⟩, h, done⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨d, u'⟩, g, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      cases done
      obtain ⟨fresh, bound, -⟩ := gate_out g
      refine ⟨?_, ?_, .inr ⟨d, rfl, fresh, bound⟩⟩ <;> rintro c ⟨⟩ i hi <;>
        exact (gate_reaches g (by tauto)).move (fun _ => id) fun j hj => .here ⟨d, rfl, hj⟩

/-- The product of an entry `e`, allocated at `s₀`, with a nonzero constant `l` feeds on `e` and is bounded. Its cells
are the cells of `e` at the constant one, else they are new. -/
private theorem product_factor {s₀ s t : Builder} {e m : Val} {l : E} (l0 : l ≠ 0) (he : ValBound e s₀)
    (size : s₀.values.size ≤ s.values.size) (run : (e.mul (.constant l)).run s = some (m, t)) :
    Feeds t e m ∧ ValBound m t ∧ ∀ a, m.cells = some a → l = 1 ∧ a[0] < s₀.values.size ∨ s.values.size ≤ a[0] := by
  have g := (KeepsPorts.mul _ _).eq run
  obtain ⟨ec, k⟩ := e
  cases ec with
  | none =>
    simp only [Val.mul, Val.constant] at run
    cases run
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | some x =>
    simp only [Val.mul, Val.constant] at run
    obtain ⟨d, hd, reach, shape⟩ := Val.scale_feeds l0 run
    have hx := he x rfl
    refine ⟨fun c hc i hi => ?_, fun c hc => ?_, fun a ha => ?_⟩
    · cases hc
      exact (reach i hi).move (fun _ => id) fun j hj => .here ⟨d, hd, hj⟩
    · rw [hd] at hc
      cases hc
      rcases shape with ⟨-, rfl, -⟩ | ⟨-, bound⟩
      · exact fun w hw => (hx w hw).trans_le (size.trans g.size)
      · exact bound
    · rw [hd] at ha
      cases ha
      rcases shape with ⟨l1, rfl, -⟩ | ⟨fresh, -⟩
      · exact .inl ⟨l1, hx _ (by simp)⟩
      · exact .inr fresh

/-- One product and sum of a selection. The new sum feeds on the sum before it and on the entry, it is bounded, and
its cells are new, or are the cells of the sum before it, or the constant is one. -/
private theorem product_step {s₀ s t : Builder} {acc e r : Val} {l : E}
    (run : (addProduct acc (.constant l, e)).run s = some (r, t)) (l0 : l ≠ 0)
    (size : s₀.values.size ≤ s.values.size) (hacc : ValBound acc s) (he : ValBound e s₀)
    (fresh : ∀ a, acc.cells = some a → s₀.values.size ≤ a[0] ∨ l ≠ 1) :
    Feeds t acc r ∧ Feeds t e r ∧ ValBound r t ∧
      ∀ a, r.cells = some a → s₀.values.size ≤ a[0] ∨ r.cells = acc.cells ∨ l = 1 := by
  unfold addProduct at run
  obtain ⟨m, s₁, mul, add⟩ := build_bind run
  have g₁ := (KeepsPorts.mul _ _).eq mul
  obtain ⟨fe, hm, shape⟩ := product_factor l0 he size mul
  have ne : ∀ a, acc.cells = some a → m.cells ≠ some a := by
    intro a ha hma
    rcases shape a hma with ⟨l1, low⟩ | high
    · rcases fresh a ha with f | f
      · exact absurd f (Nat.not_le.mpr low)
      · exact f l1
    · exact absurd high (Nat.not_le.mpr (hacc a ha _ (by simp)))
  obtain ⟨fa, fm, cells⟩ := Val.add_feeds ne add
  have g₂ := (KeepsPorts.add _ _).eq add
  refine ⟨fa, (fe.grow g₂.gates).trans fm, ?_, ?_⟩
  · rcases cells with ⟨rfl, ⟨e', -⟩ | ⟨e', -⟩⟩ | ⟨d, hd, -, bound⟩ <;> intro x hx
    · exact fun w hw => (hacc x (e' ▸ hx) w hw).trans_le g₁.size
    · exact hm x (e' ▸ hx)
    · rw [hd] at hx; cases hx; exact bound
  · rcases cells with ⟨rfl, ⟨e', -⟩ | ⟨e', -⟩⟩ | ⟨d, hd, fresh', -⟩ <;> intro a ha
    · exact .inr (.inl e')
    · rcases shape a (e' ▸ ha) with ⟨l1, -⟩ | high
      · exact .inr (.inr l1)
      · exact .inl (size.trans high)
    · rw [hd] at ha; cases ha; exact .inl (size.trans (g₁.size.trans fresh'))

private theorem addProduct_ports (acc : Val) (x : Val × Val) : KeepsPorts (addProduct acc x) :=
  KeepsPorts.bind (KeepsPorts.mul _ _) fun _ => KeepsPorts.add _ _

/-- The sums of the products of a selection of nonzero constants, distinct and allocated entries at `s₀`, feed on the
sum they start from and on each entry. -/
private theorem products_feeds {s₀ : Builder} : ∀ (F : List (Val × Val)) {acc r : Val} {s t : Builder},
    (F.foldlM addProduct acc).run s = some (r, t) → s₀.values.size ≤ s.values.size → ValBound acc s →
    (∀ p ∈ F, p.1.cells = none ∧ p.1.offset ≠ 0 ∧ ValBound p.2 s₀) → (F.map Prod.fst).Nodup →
    (∀ a, acc.cells = some a → s₀.values.size ≤ a[0] ∨ ∀ p ∈ F, p.1 ≠ .constant 1) →
    Feeds t acc r ∧ ∀ p ∈ F, Feeds t p.2 r
  | [], acc, r, s, t, run, _, _, _, _, _ => by
    cases run; exact ⟨Feeds.refl _ _, fun _ h => (nomatch h)⟩
  | (⟨vc, l⟩, e) :: F, acc, r, s, t, run, size, hacc, hF, nd, fresh => by
    rw [List.foldlM_cons] at run
    obtain ⟨acc₁, s₁, step, rest⟩ := build_bind run
    obtain ⟨hv, l0, he⟩ := hF _ List.mem_cons_self
    cases (hv : vc = none)
    have g₁ := (addProduct_ports _ _).eq step
    have g₂ := (show KeepsPorts _ from keepPorts_fold (f := addProduct) F acc₁ fun _ _ => addProduct_ports _ _).eq rest
    obtain ⟨notIn, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨fa, fe, bound, fresh₁⟩ := product_step step l0 size hacc he fun a ha =>
      (fresh a ha).imp id fun h one => h _ List.mem_cons_self (by rw [one]; rfl)
    have fresh₂ : ∀ a, acc₁.cells = some a → s₀.values.size ≤ a[0] ∨ ∀ p ∈ F, p.1 ≠ .constant 1 := by
      intro a ha
      rcases fresh₁ a ha with low | same | one
      · exact .inl low
      · exact (fresh a (same ▸ ha)).imp id fun h p hp => h p (.tail _ hp)
      · subst one
        exact .inr fun p hp e' => notIn (List.mem_map.mpr ⟨p, hp, e'⟩)
    obtain ⟨ra, rp⟩ := products_feeds F rest (size.trans g₁.size) bound (fun p hp => hF p (.tail _ hp)) nd' fresh₂
    exact ⟨(fa.grow g₂.gates).trans ra, fun p hp => (List.mem_cons.mp hp).elim
      (fun h => h ▸ (fe.grow g₂.gates).trans ra) (rp p)⟩

/-- The sums of the entries of each value of a selection of distinct values are the entries themselves, with no gate.
-/
private theorem addPairs_fresh : ∀ (pairs d : List (Val × Val)), (d.map Prod.fst ++ pairs.map Prod.snd).Nodup →
    pairs.foldlM addPair d = pure (d ++ pairs.map Prod.swap)
  | [], d, _ => by simp
  | (e, v) :: pairs, d, nd => by
    have fresh : ∀ p ∈ d, p.1 ≠ v := fun p hp =>
      (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self
    rw [List.foldlM_cons, addPair, Pins.Front.OneHot.addTo_fresh fresh, pure_bind,
      addPairs_fresh pairs (d ++ [(v, e)]) (by simpa using nd)]
    simp

/-- A selection of pairwise distinct nonzero constants, two or more, feeds on each entry that is allocated before it.
-/
theorem OneHot.select_feeds {o : OneHot} {values : List Val} {s t : Builder} {r : Val}
    (run : (o.select values).run s = some (r, t)) (ho : OneHotBound o s)
    (constants : ∀ v ∈ values, v.cells = none ∧ v.offset ≠ 0) (nd : values.Nodup) (two : 2 ≤ values.length) :
    ∀ x ∈ o.entries, Feeds t x r := by
  obtain _ | ⟨first, _ | ⟨second, rest⟩⟩ := values
  · simp at two
  · simp at two
  have differ : ((first :: second :: rest).all fun x => decide (x = first)) = false := by
    have : second ≠ first := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
    simp [this]
  rw [Pins.Front.select_form] at run
  simp only [differ, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, s₁, g, body⟩ := build_bind run
  obtain ⟨len, rfl⟩ := Pins.Front.guard_run g
  let pairs := o.entries.zip (first :: second :: rest)
  have fsts : pairs.map Prod.fst = o.entries := List.map_fst_zip (by omega)
  have snds : pairs.map Prod.snd = first :: second :: rest := List.map_snd_zip (by omega)
  have keep : (pairs.map Prod.swap).filter (fun x => decide (x.1 ≠ .constant 0)) = pairs.map Prod.swap :=
    List.filter_eq_self.mpr fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have nz := (constants q.2 (snds ▸ List.mem_map_of_mem hq)).2
      simpa using fun h : q.2 = .constant 0 => nz (by rw [h]; rfl)
  rw [addPairs_fresh pairs [] (by simpa [snds] using nd), pure_bind, List.nil_append, keep] at body
  have hF : ∀ p ∈ pairs.map Prod.swap, p.1.cells = none ∧ p.1.offset ≠ 0 ∧ ValBound p.2 s₁ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(constants q.2 (snds ▸ List.mem_map_of_mem hq)).1, (constants q.2 (snds ▸ List.mem_map_of_mem hq)).2,
      ho q.1 (fsts ▸ List.mem_map_of_mem hq)⟩
  have nd' : ((pairs.map Prod.swap).map Prod.fst).Nodup := by
    rw [List.map_map]; simpa [Function.comp_def, snds] using nd
  obtain ⟨-, each⟩ := products_feeds (s₀ := s₁) _ body le_rfl (fun _ h => (nomatch h)) hF nd'
    fun _ h => (nomatch h)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (fsts ▸ hx)
  exact each q.swap (List.mem_map_of_mem hq)

end VerifierCircuit.Proof
