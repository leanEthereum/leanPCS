module

public import VerifierCircuit.Proof.FinishWhirUFinalRound
import VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # The terminal evaluation has new cells

`multilinearEval values point` folds the values in pairs `a + r (a + b)` at each coordinate `r` of the point. Where the
values have cells with pairwise different first limbs (`FirstCells`), a coordinate that is the constant 0 keeps the
first value of each pair, and another coordinate gives new gate outputs. So the fold keeps `FirstCells`, and where the
last coordinate is not the constant 0 its result is a new gate output (`multilinearEval_new`).
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant

/-- Each value has cells whose first limb is below `n`, and the first limbs are pairwise different. -/
def FirstCells (xs : List Val) (n : Nat) : Prop :=
  (∀ x ∈ xs, ∃ X, x.cells = some X ∧ X[0] < n) ∧ (xs.map fun x => x.cells.map (·[0])).Nodup

/-- A product with a value of cells, at a factor that is not the constant 0, has the cells of that value or of a new
gate output. -/
private theorem mul_cells {x y m : Val} {s t : Builder} {Y : Ext} (run : (x.mul y).run s = some (m, t))
    (hy : y.cells = some Y) (zero : x ≠ .constant 0) : ∃ M, m.cells = some M ∧ (M = Y ∨ s.values.size ≤ M[0]) := by
  rcases mul_cases run with ⟨-, ⟨hx, hn | k0⟩ | ⟨hn, -⟩⟩ | ⟨hn, -⟩ | ⟨-, -, e⟩ | ⟨P, e, fresh, -⟩
  · simp [hy] at hn
  · obtain ⟨cx, k⟩ := x
    cases hx
    exact absurd (by simp only at k0; subst k0; rfl) zero
  · simp [hy] at hn
  · simp [hy] at hn
  · exact ⟨Y, e.trans hy, .inl rfl⟩
  · exact ⟨P, e, .inr fresh⟩

/-- A pair step at a coordinate that is not the constant 0, on two values of allocated and different cells, gives a new
gate output. -/
private theorem step_new {r a b v : Val} {s t : Builder} (zero : r ≠ .constant 0)
    (run : (do a.add (← r.mul (← a.add b)) : Build Val).run s = some (v, t))
    {A B : Ext} (ha : a.cells = some A) (hb : b.cells = some B) (hA : A[0] < s.values.size) (ne : A[0] ≠ B[0]) :
    ∃ V, v.cells = some V ∧ s.values.size ≤ V[0] ∧ Bounded V t ∧ ∃ g ∈ t.circuit.gates, g.d = V := by
  obtain ⟨⟨sum, s₁⟩, h₁, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp run
  have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.add _ _) h₁
  have z₂ : UnitsGrowth s₁ s₂ := KeepsPorts.eq (inv := unitsInvariant) (KeepsPorts.mul _ _) h₂
  obtain ⟨T, hT, fresh⟩ : ∃ T, sum.cells = some T ∧ s.values.size ≤ T[0] := by
    rcases add_cases h₁ with ⟨none, -⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨-, -, P, -, -, -, e, -, lo, -⟩
    · simp [hb] at none
    · simp [ha] at none
    · rw [ha, hb] at same; cases same; exact absurd rfl ne
    · exact ⟨P, e, lo⟩
  obtain ⟨M, hM, late⟩ := mul_cells h₂ hT zero
  have high : s.values.size ≤ M[0] := late.elim (fun e => e ▸ fresh) fun h => z₁.1.size.trans h
  rcases add_cases h₃ with ⟨none, -⟩ | ⟨none, -⟩ | ⟨same, -⟩ | ⟨x, y, V, hx, hy, -, e, emitted, lo, hi⟩
  · simp [hM] at none
  · simp [ha] at none
  · rw [ha, hM] at same; cases same; exact absurd high (Nat.not_le.mpr hA)
  · exact ⟨V, e, (z₁.trans z₂).1.size.trans lo, hi, _, emitted, rfl⟩

private theorem step_zero {a b v : Val} {s t : Builder}
    (run : (do a.add (← (Val.constant 0).mul (← a.add b)) : Build Val).run s = some (v, t)) :
    v.cells = a.cells := by
  obtain ⟨⟨sum, s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp run
  have hm : m.cells = none := by
    obtain ⟨cs, l⟩ := sum
    cases cs <;> simp [Val.mul, Val.scale, Val.constant, pure, StateT.pure] at h₂ <;> rw [← h₂.1]
  rcases add_cases h₃ with ⟨-, e⟩ | ⟨ha, e⟩ | ⟨same, e⟩ | ⟨-, y, -, -, hy, -⟩
  · exact e
  · rw [e, hm, ha]
  · rw [e, same, hm]
  · simp [hm] at hy

theorem foldPairs_cells (r : Val) : ∀ (xs : List Val) {s t : Builder} {ys : List Val},
    (foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs).run s = some (ys, t) → FirstCells xs s.values.size →
      FirstCells ys t.values.size ∧ UnitsGrowth s t ∧
        (r = .constant 0 → (ys.map fun x => x.cells.map (·[0])).Sublist (xs.map fun x => x.cells.map (·[0]))) ∧
        (r ≠ .constant 0 → ∀ y ∈ ys, ∃ Y, y.cells = some Y ∧ s.values.size ≤ Y[0] ∧ Bounded Y t ∧
          ∃ g ∈ t.circuit.gates, g.d = Y)
  | [], s, t, ys, run, _ => by
    simp [foldPairs] at run; obtain ⟨rfl, rfl⟩ := run
    exact ⟨⟨by simp, by simp⟩, unitsInvariant.refl _, fun _ => by simp, by simp⟩
  | [_], s, t, ys, run, _ => by simp [foldPairs, Option.failure_eq_none] at run
  | a :: b :: rest, s, t, ys, run, ⟨alloc, nodup⟩ => by
    rw [foldPairs] at run
    obtain ⟨⟨v, s₁⟩, hv, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨vs, s₂⟩, hvs, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have z₁ : UnitsGrowth s s₁ := KeepsPorts.eq (inv := unitsInvariant)
      (KeepsPorts.bind (KeepsPorts.add _ _) fun _ => KeepsPorts.bind (KeepsPorts.mul _ _) fun _ =>
        KeepsPorts.add _ _) hv
    obtain ⟨A, ha, hA⟩ := alloc a (by simp)
    obtain ⟨B, hb, -⟩ := alloc b (by simp)
    have ne : A[0] ≠ B[0] := by
      intro e
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, ha, hb, Option.map_some, e, true_or,
        not_true_eq_false, false_and] at nodup
    have restCells : FirstCells rest s₁.values.size :=
      ⟨fun x hx => let ⟨X, hX, lt⟩ := alloc x (by simp [hx]); ⟨X, hX, lt.trans_le z₁.1.size⟩,
        (List.nodup_cons.mp (List.nodup_cons.mp nodup).2).2⟩
    obtain ⟨⟨yAlloc, yNodup⟩, z₂, ySub, yNew⟩ := foldPairs_cells r rest hvs restCells
    by_cases zero : r = .constant 0
    · subst zero
      have hv' := step_zero hv
      have sub : ((v :: vs).map fun x => x.cells.map (·[0])).Sublist
          ((a :: b :: rest).map fun x => x.cells.map (·[0])) := by
        simp only [List.map_cons, hv']
        exact ((ySub rfl).cons _).cons_cons _
      refine ⟨⟨fun y hy => ?_, sub.nodup nodup⟩, z₁.trans z₂, fun _ => sub, fun h => absurd rfl h⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨A, hv'.trans ha, hA.trans_le (z₁.1.size.trans z₂.1.size)⟩
      · exact yAlloc y hy
    · obtain ⟨V, hV, lo, hi, g, hg, hd⟩ := step_new zero hv ha hb hA ne
      refine ⟨⟨fun y hy => ?_, ?_⟩, z₁.trans z₂, fun h => absurd h zero, fun _ y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨V, hV, (hi _ (by simp)).trans_le z₂.1.size⟩
        · exact yAlloc y hy
      · refine List.nodup_cons.mpr ⟨fun m => ?_, yNodup⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.mp m
        obtain ⟨Y, hY, lo', -⟩ := yNew zero y hy
        simp only [hV, hY, Option.map_some, Option.some.injEq] at e
        exact absurd (e ▸ lo') (Nat.not_le.mpr (hi _ (by simp)))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨V, hV, lo, fun i h => (hi i h).trans_le z₂.1.size, g, z₂.1.gates _ hg, hd⟩
        · obtain ⟨Y, hY, lo', rest⟩ := yNew zero y hy
          exact ⟨Y, hY, z₁.1.size.trans lo', rest⟩

theorem foldPoint_cells : ∀ (pts xs : List Val) {s t : Builder} {ys : List Val},
    (pts.foldlM (fun xs r => foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs) xs).run s = some (ys, t) →
      FirstCells xs s.values.size → FirstCells ys t.values.size ∧ UnitsGrowth s t
  | [], xs, s, t, ys, run, h => by
    simp [List.foldlM] at run; obtain ⟨rfl, rfl⟩ := run; exact ⟨h, unitsInvariant.refl _⟩
  | p :: pts, xs, s, t, ys, run, h => by
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨zs, s₁⟩, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨hz, z₁, -⟩ := foldPairs_cells p xs step h
    obtain ⟨hy, z₂⟩ := foldPoint_cells pts zs rest hz
    exact ⟨hy, z₁.trans z₂⟩

/-- Where the values have `FirstCells` and the last coordinate of the point is not the constant 0, the evaluation has
the cells of a new gate output. -/
theorem multilinearEval_new {values point : List Val} {s t : Builder} {v : Val}
    (run : (multilinearEval values point).run s = some (v, t)) (cells : FirstCells values s.values.size)
    {r : Val} (last : point.getLast? = some r) (zero : r ≠ .constant 0) :
    ∃ E, v.cells = some E ∧ s.values.size ≤ E[0] ∧ Bounded E t ∧ ∃ g ∈ t.circuit.gates, g.d = E := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [multilinearEval, StateT.run_bind] at run
  obtain ⟨⟨⟨⟩, s₁⟩, hg, body⟩ := Option.bind_eq_some_iff.mp run
  clear run
  obtain ⟨-, rfl⟩ := guard_run hg
  rw [StateT.run_bind] at body
  obtain ⟨⟨xs, s₂⟩, fold, run⟩ := Option.bind_eq_some_iff.mp body
  rw [List.foldlM_append, StateT.run_bind] at fold
  obtain ⟨⟨ys, s₃⟩, fold₁, fold₂⟩ := Option.bind_eq_some_iff.mp fold
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at fold₂
  obtain ⟨hy, z₁⟩ := foldPoint_cells init values fold₁ cells
  obtain ⟨⟨alloc, -⟩, -, -, new⟩ := foldPairs_cells r ys fold₂ hy
  cases h : xs.head? with
  | none => simp [h] at run
  | some x =>
    simp [h] at run
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨E, hE, lo, gate⟩ := new zero x (List.mem_of_head? h)
    exact ⟨E, hE, z₁.1.size.trans lo, gate⟩

end VerifierCircuit.Proof
