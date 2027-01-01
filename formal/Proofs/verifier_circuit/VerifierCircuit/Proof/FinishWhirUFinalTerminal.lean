module

public import VerifierCircuit.Proof.FinishWhirUFinalEval
import VerifierCircuit.Proof.FinishAssert
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # The terminal check keeps the class of the claim

The terminal check `(weight * eval).assertEq claim` joins the limbs of the claim with the limbs of the terminal value,
or with the limbs of the claim plus a constant. Where the terminal value is a constant, the class of the claim holds a
cached constant, a covered word. Where it has the cells of a gate output past the claim, the class holds the first
output limbs of two gates. So the first limb of the claim reaches a kept class (`terminal_kept`). The terminal value
is such a value where the evaluation has new cells (`terminalValue_new`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant

private theorem constant_cached {v : UInt64} {s t : Builder} {i : Word}
    (run : (Word.constant v).run s = some (i, t)) : t.constants[v]? = some i := by
  cases h : s.constants[v]? with
  | some j => simp [Word.constant, h] at run; obtain ⟨rfl, rfl⟩ := run; exact h
  | none =>
    simp [Word.constant, Word.free, h] at run
    obtain ⟨rfl, rfl⟩ := run
    simp

private theorem constants_cached : ∀ (vs : List UInt64) {s t : Builder} {ws : List Word},
    (vs.mapM Word.constant).run s = some (ws, t) → ∀ i ∈ ws, ∃ v : UInt64, t.constants[v]? = some i
  | [], s, t, ws, run, i, hi => by cases run; simp at hi
  | v :: vs, s, t, ws, run, i, hi => by
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨w, s₁⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨ws', s₂⟩, h₂, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    change (vs.mapM Word.constant).run s₁ = _ at h₂
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨v, (KeepsPorts.eq (inv := unitsInvariant) (keepPorts_list (m := Build) vs
        fun x => KeepsPorts.constant x) h₂).1.pin _ _ (constant_cached h₁)⟩
    · exact constants_cached vs h₂ i hi

private theorem vector_cached {n : Nat} {vs : Vector UInt64 n} {ws : Vector Word n} {s t : Builder}
    (run : (vs.mapM Word.constant).run s = some (ws, t)) :
    ∀ i ∈ ws.toList, ∃ v : UInt64, t.constants[v]? = some i := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.constant) = vs.toList.mapM Word.constant := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  apply constants_cached vs.toList (s := s) (t := t) (ws := ws.toList)
  rw [← eq]; simp only [StateT.run_map, run]; rfl

private theorem first_pair (l r : Ext) : (l[0], r[0]) ∈ l.toList.zip r.toList := by
  have three (x : Ext) : x.toList = [x[0], x[1], x[2]] := by
    have hx : x = #v[x[0], x[1], x[2]] := by
      ext i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    exact congrArg Vector.toList hx
  rw [three l, three r]
  simp

/-- The joins of two vectors of allocated words put their first limbs into one copy class. -/
theorem joins_root {l r : Ext} {s b : Builder} (hs : AllocationForest s) (hl : Bounded l s) (hr : Bounded r s)
    (run : (joinAll (l.toList.zip r.toList)).run s = some ((), b)) :
    root b.parent l[0] = root b.parent r[0] ∧ b.circuit = s.circuit ∧ b.constants = s.constants ∧
      b.parent.size = s.parent.size := by
  obtain ⟨t, ht, joined, copies⟩ := run_joins (l.toList.zip r.toList) s fun e hm =>
    ⟨hs.allocated.size ▸ hl _ (List.of_mem_zip hm).1, hs.allocated.size ▸ hr _ (List.of_mem_zip hm).2⟩
  rw [run] at ht
  cases ht
  exact ⟨copies_eq_root _ fun w hw => ((copies w).mp hw).2 _ (first_pair l r), joined.circuit, joined.constants,
    joined.size⟩

/-- The terminal check `w = claim`, where the claim has the bounded cells `O` of a gate of `s` and `w` is a constant or
has the bounded cells of another gate of `s` past `O`: after it the first limb of the claim reaches a kept class. -/
theorem terminal_kept {w claim : Val} {s b : Builder} {O : Ext} (hs : AllocationForest s)
    (hc : claim.cells = some O) (bound : Bounded O s) (defined : ∃ g ∈ s.circuit.gates, g.d = O)
    (hw : w.cells = none ∨ ∃ Y, w.cells = some Y ∧ O[0] < Y[0] ∧ Bounded Y s ∧ ∃ g ∈ s.circuit.gates, g.d = Y)
    (run : (w.assertEq claim).run s = some ((), b)) : Reaches b (KeptClass b) O[0] := by
  have size := hs.allocated.size
  obtain ⟨A, hA, hAd⟩ := defined
  obtain ⟨cw, kw⟩ := w
  obtain ⟨cc, kc⟩ := claim
  cases hc
  cases cw with
  | none =>
    simp only [Val.assertEq, Val.limbs, Val.constant, StateT.run_bind] at run
    obtain ⟨⟨K, s₁⟩, hK, joins⟩ := Option.bind_eq_some_iff.mp run
    have g : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports (.constant (kw + kc))) hK
    have forest := g.1.allocationForest hs
    have cached := vector_cached hK
    have hK' : Bounded K s₁ := fun i hi =>
      let ⟨v, hv⟩ := cached i hi; (forest.allocated.pin v i hv).1
    obtain ⟨eq, -, constants, psize⟩ := joins_root forest (fun i hi => (bound i hi).trans_le g.1.size) hK' joins
    obtain ⟨v, hv⟩ := cached K[0] (by simp)
    have kb : K[0] < b.parent.size := psize ▸ forest.allocated.size ▸ hK' _ (by simp)
    exact .here (.inl ⟨psize ▸ forest.allocated.size ▸ (bound _ (by simp)).trans_le g.1.size, K[0], kb,
      .inr ⟨v, constants ▸ hv⟩, eq.symm⟩)
  | some Y =>
    obtain hw | ⟨Y', hY, lt, hYb, G, hG, hGd⟩ := hw
    · simp at hw
    cases hY
    have ne : A ≠ G := fun e => by
      have := congrArg (fun g : Gate => g.d[0]) e
      simp only [hAd, hGd] at this
      exact absurd this (Nat.ne_of_lt lt)
    by_cases k0 : kw + kc = 0
    · simp only [Val.assertEq, k0, Val.limbs, ↓reduceIte, StateT.run_bind, StateT.run_pure] at run
      obtain ⟨eq, circuit, -, psize⟩ := joins_root hs hYb bound run
      refine .here (.inr ⟨psize ▸ size ▸ bound _ (by simp), A, circuit ▸ hA, G, circuit ▸ hG, ne,
        psize ▸ size ▸ hAd ▸ bound _ (by simp), psize ▸ size ▸ hGd ▸ hYb _ (by simp), by rw [hAd], ?_⟩)
      rw [hGd]; exact eq
    · simp only [Val.assertEq, k0, Val.limbs, ↓reduceIte, StateT.run_bind] at run
      obtain ⟨⟨R, s₂⟩, limbs, joins⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨K, s₁⟩, hK, hR⟩ := Option.bind_eq_some_iff.mp limbs
      have g₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (limbs_ports (.constant (kw + kc))) hK
      have g₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.gate _ _ _) hR
      obtain ⟨fresh, hRb, emitted⟩ := gate_out hR
      have forest := (g₁.trans g₂).1.allocationForest hs
      obtain ⟨eq, circuit, -, psize⟩ := joins_root forest (fun i hi => (hYb i hi).trans_le (g₁.trans g₂).1.size) hRb
        joins
      have sz := forest.allocated.size
      have ne : (⟨O, oneExt, K, R⟩ : Gate) ≠ G := fun e => by
        have := congrArg (fun g : Gate => g.d[0]) e
        simp only [hGd] at this
        exact absurd (this ▸ g₁.1.size.trans fresh) (Nat.not_le.mpr (hYb _ (by simp)))
      have joined : JoinedClass b R[0] := ⟨psize ▸ sz ▸ hRb _ (by simp), _, circuit ▸ emitted, G,
        circuit ▸ g₂.1.gates _ (g₁.1.gates _ hG), ne, psize ▸ sz ▸ hRb _ (by simp),
        psize ▸ sz ▸ hGd ▸ (hYb _ (by simp)).trans_le (g₁.trans g₂).1.size, rfl, by rw [hGd]; exact eq⟩
      exact .gate (circuit ▸ emitted) (.here (.inr joined)) (by simp [gateSlots])

/-- The terminal value `weight * eval`, where `eval` has the bounded cells of a gate output at least `n`, is a constant
or has the bounded cells of a gate output at least `n`. -/
theorem terminalValue_new {weight eval w : Val} {s t : Builder} {n : Nat} {E : Ext}
    (run : (weight.mul eval).run s = some (w, t)) (he : eval.cells = some E) (new : n ≤ E[0]) (bound : Bounded E s)
    (gate : ∃ g ∈ s.circuit.gates, g.d = E) (le : n ≤ s.values.size) :
    w.cells = none ∨ ∃ Y, w.cells = some Y ∧ n ≤ Y[0] ∧ Bounded Y t ∧ ∃ g ∈ t.circuit.gates, g.d = Y := by
  have z : UnitsGrowth s t := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) run
  rcases mul_cases run with ⟨none, -⟩ | ⟨hn, -⟩ | ⟨-, -, e⟩ | ⟨P, e, fresh, hP, rest⟩
  · exact .inl none
  · simp [he] at hn
  · obtain ⟨g, hg, hd⟩ := gate
    exact .inr ⟨E, e.trans he, new, fun i h => (bound i h).trans_le z.1.size, g, z.1.gates _ hg, hd⟩
  · exact .inr ⟨P, e, le.trans fresh, hP, rest⟩

end VerifierCircuit.Proof
