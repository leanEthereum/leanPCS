module

public import VerifierCircuit.Proof.FinishWhirUUnitsSteps
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # The selection of the lanes reads the selector

`mux sel on off` at a selector that is not a constant records `t = on + off`, `p = sel * t` and `out = p + off`, or
gives `off` where both values have the same cells. So each word of both values reaches the first output limb, and each
cell of the selector is an operand of a gate of the selection whose first output limb reaches it (`mux_reaches`). The
selection of two states of 25 lanes selects groups of three lanes, so lane `n` of the output, for `n` a multiple of 3,
is the old lane where its group is the same on both sides, or a fresh word that the two lanes `n` reach and whose
selection reads the selector (`vector_lane`). The group of lanes 18 to 20 is selected before the group of lanes 21 to
23, so the readers of the selector of the first come first (`vector_lanes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant

/-- Lane `z` of a selection from `s` to `t` of the new lane `x` against the old lane `y`: the old lane where both are
the same, or a fresh word, no cached constant, that `x` and `y` reach, where each cell of the selector is an operand of
a gate whose first output limb is a word of the selection below `z` that reaches `z`. -/
def SelectedLane (sel : Val) (s t : Builder) (x y z : Word) : Prop :=
  x = y ∧ z = y ∨ s.values.size ≤ z ∧ z < t.values.size ∧ Uncached t z ∧
    (∀ i, i = x ∨ i = y → Reaches t (· = z) i) ∧
    ∀ i, SelectorCell sel i → ∃ g ∈ t.circuit.gates, (i ∈ g.a.toList ∨ i ∈ g.b.toList ∨ i ∈ g.c.toList) ∧
      s.values.size ≤ g.d[0] ∧ g.d[0] < z ∧ Reaches t (· = z) g.d[0]

theorem SelectedLane.grow {sel : Val} {r s t u : Builder} {x y z : Word} (h : SelectedLane sel s t x y z)
    (start : r.values.size ≤ s.values.size) (g : UnitsGrowth t u) : SelectedLane sel r u x y z :=
  h.imp id fun ⟨lo, hi, un, reach, cells⟩ => ⟨start.trans lo, hi.trans_le g.1.size, un.grow g hi,
    fun i hi' => (reach i hi').move g.1.gates fun _ e => .here e,
    fun i hi' => let ⟨r, hr, read, low, up, out⟩ := cells i hi'
      ⟨r, g.1.gates _ hr, read, start.trans low, up, out.move g.1.gates fun _ e => .here e⟩⟩

private theorem limbs_cells {s t : Builder} {x X : Ext} {k : E} (run : (Val.limbs ⟨some x, k⟩).run s = some (X, t)) :
    X = x ∨ ∃ K, (⟨x, oneExt, K, X⟩ : Gate) ∈ t.circuit.gates ∧ s.values.size ≤ X[0] ∧ X[0] < t.values.size := by
  by_cases k0 : k = 0
  · subst k0
    simp only [Val.limbs, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    exact .inl run.1.symm
  · simp only [Val.limbs, k0, ↓reduceIte, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, hK, g⟩ := Option.bind_eq_some_iff.mp run
    have grow : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports (.constant k)) hK
    obtain ⟨fresh, bound, emitted⟩ := gate_out g
    exact .inr ⟨K, emitted, grow.1.size.trans fresh, bound _ (by simp)⟩

/-- The product of a selector that is not a constant 0 or 1 with a value of cells has new cells, the output of a gate
that reads the cells, and each cell of the selector is an operand of a gate whose first output limb is a new word at
most the first output limb of the product and reaches it. -/
private theorem mul_reaches {s t : Builder} {sel p : Val} {T : Ext} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (run : (sel.mul (.fromLimbs T)).run s = some (p, t)) :
    ∃ P, p = .fromLimbs P ∧ s.values.size ≤ P[0] ∧ P[0] < t.values.size ∧ ∃ g ∈ t.circuit.gates, g.d = P ∧
      (∀ i ∈ T.toList, i ∈ gateSlots g) ∧ ∀ c ∈ sel.cells, ∀ i ∈ c.toList, ∃ r ∈ t.circuit.gates,
        (i ∈ r.a.toList ∨ i ∈ r.b.toList ∨ i ∈ r.c.toList) ∧ s.values.size ≤ r.d[0] ∧ r.d[0] ≤ P[0] ∧
          Reaches t (· = P[0]) r.d[0] := by
  obtain ⟨cs, k⟩ := sel
  cases cs with
  | none =>
    obtain ⟨P, e, fresh, bound, g, hg, hd, slots⟩ := mul_fresh one zero run
    exact ⟨P, e, fresh, bound _ (by simp), g, hg, hd, slots, fun c hc => by simp at hc⟩
  | some x =>
    by_cases k1 : k = 1
    · subst k1
      simp only [Val.mul, Val.fromLimbs, one_ne_zero, zero_ne_one, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      obtain ⟨fresh, bound, emitted⟩ := gate_out g
      refine ⟨P, rfl, fresh, bound _ (by simp), _, emitted, rfl, fun i m => by simp [gateSlots, m],
        fun c hc i hi => ?_⟩
      cases hc
      exact ⟨_, emitted, .inl hi, fresh, le_rfl, .here rfl⟩
    · simp only [Val.mul, Val.fromLimbs, k1, zero_ne_one, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at run
      obtain ⟨⟨X, s₁⟩, lim, run⟩ := Option.bind_eq_some_iff.mp run
      simp only [Val.limbs, ↓reduceIte] at run
      obtain ⟨⟨P, s₂⟩, g, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨fresh, bound, emitted⟩ := gate_out g
      have z : UnitsGrowth s₁ _ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g
      have l : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports _) lim
      refine ⟨P, rfl, l.1.size.trans fresh, bound _ (by simp), _, emitted,
        rfl, fun i m => by simp [gateSlots, m], fun c hc i hi => ?_⟩
      cases hc
      have top : Reaches _ (· = P[0]) X[0] := .gate emitted (.here rfl) (by simp [gateSlots])
      rcases limbs_cells lim with rfl | ⟨K, hL, low, up⟩
      · exact ⟨_, emitted, .inl hi, l.1.size.trans fresh, le_rfl, .here rfl⟩
      · exact ⟨_, z.1.gates _ hL, .inl hi, low, (up.trans_le fresh).le, top⟩

/-- The selection of a value of cells against a value of cells whose first limb is allocated, at a selector that is not
a constant: the second value where both have the same cells, or a value of new cells that each word of both values
reaches, where each cell of the selector is an operand of a gate whose first output limb is a new word below the first
output limb of the selection and reaches it. -/
theorem mux_reaches {s t : Builder} {sel : Val} {d e : Ext} {v : Val} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (he : e[0] < s.values.size) (forest : AllocationForest s)
    (run : (mux sel (.fromLimbs d) (.fromLimbs e)).run s = some (v, t)) :
    d = e ∧ v = .fromLimbs e ∨ ∃ O, v = .fromLimbs O ∧ s.values.size ≤ O[0] ∧ O[0] < t.values.size ∧
      Uncached t O[0] ∧ (∀ i, i ∈ d.toList ∨ i ∈ e.toList → Reaches t (· = O[0]) i) ∧
      ∀ i, SelectorCell sel i → ∃ r ∈ t.circuit.gates, (i ∈ r.a.toList ∨ i ∈ r.b.toList ∨ i ∈ r.c.toList) ∧
        s.values.size ≤ r.d[0] ∧ r.d[0] < O[0] ∧ Reaches t (· = O[0]) r.d[0] := by
  simp only [mux, one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨sum, s₁⟩, add, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p, s₂⟩, mul, last⟩ := Option.bind_eq_some_iff.mp rest
  by_cases same : d = e
  · subst same
    simp [Val.add, Val.fromLimbs] at add
    obtain ⟨rfl, rfl⟩ := add
    have hp : p = .constant 0 ∧ s₂ = s := by
      obtain ⟨cs, k⟩ := sel
      cases cs <;> simp [Val.mul, Val.scale, Val.constant] at mul <;> exact ⟨mul.1.symm, mul.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hp
    simp [Val.add, Val.fromLimbs] at last
    obtain ⟨rfl, rfl⟩ := last
    exact .inl ⟨rfl, by simp [Val.fromLimbs, Val.constant]⟩
  rw [add_gate same] at add
  change ((gate d oneExt e).run s).bind _ = _ at add
  obtain ⟨⟨T, a⟩, g₁, done⟩ := Option.bind_eq_some_iff.mp add
  cases done
  have z₁ : UnitsGrowth s _ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g₁
  obtain ⟨P, rfl, fresh, below, G, hG, hGd, slots, cells⟩ := mul_reaches one zero mul
  have z₂ : UnitsGrowth _ s₂ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) mul
  have ne : P ≠ e := fun h => by
    have low := he
    rw [← h] at low
    exact absurd (z₁.1.size.trans fresh) (Nat.not_le.mpr low)
  rw [add_gate ne] at last
  change ((gate P oneExt e).run s₂).bind _ = _ at last
  obtain ⟨⟨O, b⟩, g₃, done⟩ := Option.bind_eq_some_iff.mp last
  cases done
  have z₃ : UnitsGrowth s₂ _ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) g₃
  obtain ⟨lo, hi, un⟩ := gate_fresh g₃ ((z₁.trans z₂).1.allocationForest forest)
  have emitted := emitted_raw_gate g₃
  have top : Reaches _ (· = O[0]) P[0] := .gate emitted (.here rfl) (by simp [gateSlots])
  have middle : Reaches _ (· = O[0]) T[0] := .gate (z₃.1.gates _ hG) (by rw [hGd]; exact top) (slots _ (by simp))
  refine .inr ⟨O, rfl, (z₁.trans z₂).1.size.trans lo, hi, un, fun i hi' => ?_, fun i ⟨c, hc, m⟩ => ?_⟩
  · rcases hi' with m | m
    · exact .gate (z₃.1.gates _ (z₂.1.gates _ (emitted_raw_gate g₁))) middle (by simp [gateSlots, m])
    · exact .gate emitted (.here rfl) (by simp [gateSlots, m])
  · obtain ⟨r, hr, read, low, up, out⟩ := cells c hc i m
    exact ⟨r, z₃.1.gates _ hr, read, z₁.1.size.trans low, up.trans_lt (below.trans_le lo),
      out.move z₃.1.gates fun _ e => by subst e; exact top⟩

/-- The selection of one group of lanes: the output has the length of the group, and its first word is a selected
lane of the first words of the groups. -/
def GroupSpec (sel : Val) (f : List Word × List Word → Build (List Word)) : Prop :=
  ∀ {a b : List Word} {s t : Builder} {out : List Word}, a.length ≤ 3 → a.length = b.length → AllocationForest s →
    (f (a, b)).run s = some (out, t) → out.length = a.length ∧ ∀ x y, a.head? = some x → b.head? = some y →
      y < s.values.size → ∃ z, out.head? = some z ∧ SelectedLane sel s t x y z

private theorem groupsOfThree_three {α : Type} (a b c : α) (rest : List α) :
    groupsOfThree (a :: b :: c :: rest) = [a, b, c] :: groupsOfThree rest := rfl

/-- The selection of the groups of three of two lists of equal length: the first word of each group is a selected
lane. -/
private theorem groups_lane {sel : Val} {f : List Word × List Word → Build (List Word)} (spec : GroupSpec sel f)
    (each : ∀ x, @KeepsPorts unitsInvariant _ (f x)) :
    ∀ (xs ys : List Word) {s t : Builder} {gs : List (List Word)}, xs.length = ys.length → AllocationForest s →
      (((groupsOfThree xs).zip (groupsOfThree ys)).mapM f).run s = some (gs, t) →
      ∀ j, j % 3 = 0 → ∀ x y, xs[j]? = some x → ys[j]? = some y → y < s.values.size →
        ∃ z, gs.flatten[j]? = some z ∧ SelectedLane sel s t x y z
  | a₀ :: a₁ :: a₂ :: xr, b₀ :: b₁ :: b₂ :: yr, s, t, gs, len, forest, run => by
    rw [groupsOfThree_three, groupsOfThree_three, List.zip_cons_cons, List.mapM_cons] at run
    simp only [StateT.run_bind] at run
    obtain ⟨⟨g₀, s₁⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨rest, s₂⟩, tail, done⟩ := Option.bind_eq_some_iff.mp run
    simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (each _) first
    have z₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_list (m := Build) _ each) tail
    intro j hj x y hx hy bound
    rcases j with _ | _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨len₀, sel₀⟩ := spec (by simp) (by simp) forest first
      obtain ⟨z, hz, lane⟩ := sel₀ _ _ rfl rfl bound
      refine ⟨z, ?_, lane.grow le_rfl z₂⟩
      obtain ⟨c₀, cs, rfl⟩ : ∃ c₀ cs, g₀ = c₀ :: cs := by
        cases g₀ with
        | nil => simp at len₀
        | cons c₀ cs => exact ⟨c₀, cs, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hz
      simp [hz]
    · omega
    · omega
    · have len₀ := (spec (by simp) (by simp) forest first).1
      have : j % 3 = 0 := by omega
      obtain ⟨z, hz, lane⟩ := groups_lane spec each xr yr (by simpa using len) (z₁.1.allocationForest forest) tail
        j this x y (by simpa using hx) (by simpa using hy) (bound.trans_le z₁.1.size)
      refine ⟨z, ?_, lane.grow z₁.1.size (unitsInvariant.refl _)⟩
      rw [List.flatten_cons, List.getElem?_append_right (by simp [len₀])]
      simpa [len₀] using hz
  | [], _, s, t, gs, _, _, _ => by
    intro j _ x y hx
    simp at hx
  | [a₀], [b₀], s, t, gs, _, forest, run => by
    simp only [groupsOfThree, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
      StateT.run_bind] at run
    obtain ⟨⟨g₀, s₁⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    simp only [StateT.run_pure, Option.pure_def] at run
    cases run
    intro j hj x y hx hy bound
    cases j with
    | succ j => simp at hx
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨len₀, sel₀⟩ := spec (by simp) (by simp) forest first
      obtain ⟨z, hz, lane⟩ := sel₀ _ _ rfl rfl bound
      refine ⟨z, ?_, lane⟩
      cases g₀ with
      | nil => simp at len₀
      | cons c₀ cs => simp_all
  | [a₀, a₁], [b₀, b₁], s, t, gs, _, forest, run => by
    simp only [groupsOfThree, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
      StateT.run_bind] at run
    obtain ⟨⟨g₀, s₁⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    simp only [StateT.run_pure, Option.pure_def] at run
    cases run
    intro j hj x y hx hy bound
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨len₀, sel₀⟩ := spec (by simp) (by simp) forest first
      obtain ⟨z, hz, lane⟩ := sel₀ _ _ rfl rfl bound
      refine ⟨z, ?_, lane⟩
      cases g₀ with
      | nil => simp at len₀
      | cons c₀ cs => simp_all
    · omega
    · simp at hx
  | _ :: _, [], _, _, _, len, _, _ => by simp at len
  | [_], _ :: _ :: _, _, _, _, len, _, _ => by simp at len
  | [_, _], [_], _, _, _, len, _, _ => by simp at len
  | [_, _], _ :: _ :: _ :: _, _, _, _, len, _, _ => by simp at len
  | _ :: _ :: _ :: _, [_], _, _, _, len, _, _ => by simp at len
  | _ :: _ :: _ :: _, [_, _], _, _, _, len, _, _ => by simp at len

/-- The selection of two states of 25 lanes at a selector that is not a constant selects the groups of three lanes by
a group selection after a pad word, and its output is the flattened groups. -/
private theorem vector_groups {sel : Val} {on keep out : Lanes} {s t : Builder} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (run : (Mux.mux on sel keep).run s = some (out, t)) :
    ∃ (f : List Word × List Word → Build (List Word)) (s₁ : Builder) (gs : List (List Word)), GroupSpec sel f ∧
      (∀ x, @KeepsPorts unitsInvariant _ (f x)) ∧ UnitsGrowth s s₁ ∧
      (((groupsOfThree on.toList).zip (groupsOfThree keep.toList)).mapM f).run s₁ = some (gs, t) ∧
      ∀ (n : Fin 25) z, gs.flatten[n.val]? = some z → out[n] = z := by
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨pad, s₁⟩, hpad, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨gs, s₂⟩, hgs, run⟩ := Option.bind_eq_some_iff.mp run
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.constant _) hpad
  split at run
  · cases run
    refine ⟨_, s₁, gs, ?spec,
      fun _ => KeepsPorts.bind (mux_ports _ _ _) fun _ => KeepsPorts.bind (limbs_ports _) fun _ => KeepsPorts.pure _,
      z₁, hgs, fun n z hz => ?_⟩
    case spec =>
      intro a b s t out la lab forest run
      simp only [StateT.run_bind] at run
      obtain ⟨⟨v, c⟩, hm, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨L, d⟩, hl, run⟩ := Option.bind_eq_some_iff.mp run
      simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨by simp [la], fun x y hx hy hy' => ?_⟩
      obtain ⟨a₀, as, rfl⟩ : ∃ a₀ as, a = a₀ :: as := by
        cases a with
        | nil => simp at hx
        | cons a₀ as => exact ⟨a₀, as, rfl⟩
      obtain ⟨b₀, bs, rfl⟩ : ∃ b₀ bs, b = b₀ :: bs := by
        cases b with
        | nil => simp at hy
        | cons b₀ bs => exact ⟨b₀, bs, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hx hy
      subst hx hy
      rcases mux_reaches one zero (by simpa using hy') forest hm with ⟨same, rfl⟩ |
          ⟨O, rfl, lo, hi, un, reach, cells⟩
      · simp only [Val.limbs, Val.fromLimbs, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have head := congrArg (·[0]) same
        simp only [List.getD_cons_zero, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero] at head
        exact ⟨_, by simp, .inl ⟨head, rfl⟩⟩
      · simp only [Val.limbs, Val.fromLimbs, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine ⟨O[0], by
            rw [List.head?_take, List.length_cons, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _)),
              List.head?_eq_getElem?]
            simp,
          .inr ⟨lo, hi, un, fun i hi' => reach i ?_, cells⟩⟩
        rcases hi' with rfl | rfl
        · exact .inl (by simp)
        · exact .inr (by simp)
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hz
    simp [eq]
  · simp at run

/-- The selection of the groups of three of two lists of equal length, at two lanes `j < j'` that are multiples of 3:
the selection of lane `j` ends at a builder `u` where the selection of lane `j'` starts. -/
private theorem groups_pair {sel : Val} {f : List Word × List Word → Build (List Word)} (spec : GroupSpec sel f)
    (each : ∀ x, @KeepsPorts unitsInvariant _ (f x)) :
    ∀ (xs ys : List Word) {s t : Builder} {gs : List (List Word)}, xs.length = ys.length → AllocationForest s →
      (((groupsOfThree xs).zip (groupsOfThree ys)).mapM f).run s = some (gs, t) →
      ∀ j j', j % 3 = 0 → j' % 3 = 0 → j < j' → ∀ x y x' y', xs[j]? = some x → ys[j]? = some y →
        xs[j']? = some x' → ys[j']? = some y' → y < s.values.size → y' < s.values.size →
        ∃ u z z', UnitsGrowth s u ∧ UnitsGrowth u t ∧ gs.flatten[j]? = some z ∧ gs.flatten[j']? = some z' ∧
          SelectedLane sel s u x y z ∧ SelectedLane sel u t x' y' z'
  | a₀ :: a₁ :: a₂ :: xr, b₀ :: b₁ :: b₂ :: yr, s, t, gs, len, forest, run => by
    rw [groupsOfThree_three, groupsOfThree_three, List.zip_cons_cons, List.mapM_cons] at run
    simp only [StateT.run_bind] at run
    obtain ⟨⟨g₀, s₁⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨rest, s₂⟩, tail, done⟩ := Option.bind_eq_some_iff.mp run
    simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (each _) first
    have z₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (keepPorts_list (m := Build) _ each) tail
    have len₀ := (spec (by simp) (by simp) forest first).1
    have offset (i : Nat) : (g₀ :: rest).flatten[i + 3]? = rest.flatten[i]? := by
      rw [List.flatten_cons, List.getElem?_append_right (by simp [len₀])]
      simp [len₀]
    intro j j' hj hj' lt x y x' y' hx hy hx' hy' bound bound'
    obtain ⟨i', rfl⟩ : ∃ i', j' = i' + 3 := ⟨j' - 3, by omega⟩
    rcases j with _ | _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      obtain ⟨z, hz, lane⟩ := (spec (by simp) (by simp) forest first).2 _ _ rfl rfl bound
      obtain ⟨z', hz', lane'⟩ := groups_lane spec each xr yr (by simpa using len) (z₁.1.allocationForest forest) tail
        i' (by omega) x' y' (by simpa using hx') (by simpa using hy') (bound'.trans_le z₁.1.size)
      refine ⟨s₁, z, z', z₁, z₂, ?_, (offset i').trans hz', lane, lane'.grow le_rfl (unitsInvariant.refl _)⟩
      obtain ⟨c₀, cs, rfl⟩ : ∃ c₀ cs, g₀ = c₀ :: cs := by
        cases g₀ with
        | nil => simp at len₀
        | cons c₀ cs => exact ⟨c₀, cs, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hz
      simp [hz]
    · omega
    · omega
    · obtain ⟨u, z, z', g, g', hz, hz', lane, lane'⟩ := groups_pair spec each xr yr (by simpa using len)
        (z₁.1.allocationForest forest) tail i i' (by omega) (by omega) (by omega) x y x' y' (by simpa using hx)
        (by simpa using hy) (by simpa using hx') (by simpa using hy') (bound.trans_le z₁.1.size)
        (bound'.trans_le z₁.1.size)
      exact ⟨u, z, z', z₁.trans g, g', (offset i).trans hz, (offset i').trans hz',
        lane.grow z₁.1.size (unitsInvariant.refl _), lane'⟩
  | [], _, s, t, gs, _, _, _ => by
    intro j j' _ _ _ x y x' y' hx
    simp at hx
  | [_], _, s, t, gs, _, _, _ => by
    intro j j' _ _ lt x y x' y' _ _ hx'
    have := (List.getElem?_eq_some_iff.mp hx').1
    simp at this; omega
  | [_, _], _, s, t, gs, _, _, _ => by
    intro j j' _ hj' lt x y x' y' _ _ hx'
    have := (List.getElem?_eq_some_iff.mp hx').1
    simp at this; omega
  | _ :: _ :: _ :: _, [], _, _, _, len, _, _ => by simp at len
  | _ :: _ :: _ :: _, [_], _, _, _, len, _, _ => by simp at len
  | _ :: _ :: _ :: _, [_, _], _, _, _, len, _, _ => by simp at len

/-- The selections of lanes 18 and 21 of two states from `s` to `t`: the selection of lane 18 ends at a builder `u`
where the selection of lane 21 starts. -/
def SelectedLanes (sel : Val) (s t : Builder) (on keep out : Lanes) : Prop :=
  ∃ u : Builder, s.values.size ≤ u.values.size ∧ UnitsGrowth u t ∧ SelectedLane sel s u on[18] keep[18] out[18] ∧
    SelectedLane sel u t on[21] keep[21] out[21]

/-- Each of lanes 18 and 21 is a selected lane from `s` to `t`. -/
theorem SelectedLanes.lane {sel : Val} {s t : Builder} {on keep out : Lanes} (h : SelectedLanes sel s t on keep out) :
    ∀ n ∈ unitLanes, SelectedLane sel s t on[n] keep[n] out[n] := by
  obtain ⟨u, le, g, lane, lane'⟩ := h
  simp only [unitLanes, List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl)
  · exact lane.grow le_rfl g
  · exact lane'.grow le (unitsInvariant.refl _)

theorem SelectedLanes.grow {sel : Val} {s t u : Builder} {on keep out : Lanes} (h : SelectedLanes sel s t on keep out)
    (g : UnitsGrowth t u) : SelectedLanes sel s u on keep out :=
  let ⟨v, le, gv, lane, lane'⟩ := h
  ⟨v, le, gv.trans g, lane, lane'.grow le_rfl g⟩

/-- The selection of two states of 25 lanes at a selector that is not a constant, from an allocated builder where the
old lanes 18 and 21 are allocated, selects lane 18 before lane 21. -/
theorem vector_lanes {sel : Val} {on keep out : Lanes} {s t : Builder} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (forest : AllocationForest s) (bound : keep[18] < s.values.size)
    (bound' : keep[21] < s.values.size) (run : (Mux.mux on sel keep).run s = some (out, t)) :
    SelectedLanes sel s t on keep out := by
  obtain ⟨f, s₁, gs, spec, each, z₁, hgs, flat⟩ := vector_groups one zero run
  obtain ⟨u, z, z', g, g', hz, hz', lane, lane'⟩ := groups_pair spec each on.toList keep.toList (by simp)
    (z₁.1.allocationForest forest) hgs 18 21 (by decide) (by decide) (by decide) on[18] keep[18] on[21] keep[21]
    (by simp) (by simp) (by simp) (by simp) (bound.trans_le z₁.1.size) (bound'.trans_le z₁.1.size)
  have e : out[18] = z := flat 18 z hz
  have e' : out[21] = z' := flat 21 z' hz'
  refine ⟨u, (z₁.trans g).1.size, g', ?_, ?_⟩
  · rw [e]; exact lane.grow z₁.1.size (unitsInvariant.refl _)
  · rw [e']; exact lane'

end VerifierCircuit.Proof
