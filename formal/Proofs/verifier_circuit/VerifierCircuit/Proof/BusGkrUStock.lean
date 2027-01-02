module

public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import VerifierCircuit.Proof.WalkMaskBus

/-! # The stock bus GKR in the cells of the universal circuit

The universal GKR keeps its point at the largest depth of the range, so each circuit state is a stock state with zeros
after its point. `childrenStock`, `rootStock`, `layerStock` and `slotsStock` are the stock programs of the switched
units in that form, and each runs as the stock GKR step with zeros appended (`rootStock_eq`, `layerStock_eq`,
`slotsStock_active`, `slotsStock_inactive`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (GkrState gkrStep gkrLayers sumcheck polyEval prodE multilinearEval)
open LeanVM.Protocol.Compile (VerifierProgram VerifierProgramState)

theorem program_bind_pure {α : Type} (p : VerifierProgram α) : p >>= Pure.pure = p := by
  change p.bind VerifierProgram.ret = p
  induction p <;> simp [VerifierProgram.bind, *]

theorem program_pure_bind {α β : Type} (a : α) (f : α → VerifierProgram β) : (Pure.pure a >>= f) = f a := rfl

/-- Two stock programs that run the same from each state. -/
def StockEq {α : Type} (p q : VerifierProgram α) : Prop := ∀ σ : VerifierProgramState, stockRun p σ = stockRun q σ

theorem StockEq.of_eq {α : Type} {p q : VerifierProgram α} (h : p = q) : StockEq p q := fun _ => by rw [h]

theorem StockEq.trans {α : Type} {p q r : VerifierProgram α} (h : StockEq p q) (k : StockEq q r) : StockEq p r :=
  fun σ => (h σ).trans (k σ)

/-- The continuations need to agree only on the results of the first program. -/
theorem StockEq.bind {α β : Type} {p q : VerifierProgram α} {k l : α → VerifierProgram β} (h : StockEq p q)
    (hk : ∀ σ x σ', stockRun q σ = some (x, σ') → StockEq (k x) (l x)) : StockEq (p >>= k) (q >>= l) := by
  intro σ
  rw [stockRun_bind, stockRun_bind, h]
  cases e : stockRun q σ with
  | none => rfl
  | some r => exact hk σ r.1 r.2 e r.2

theorem stockRun_bind_some {α β : Type} {p : VerifierProgram α} {k : α → VerifierProgram β}
    {σ σ' : VerifierProgramState} {b : β} (run : stockRun (p >>= k) σ = some (b, σ')) :
    ∃ a σ₁, stockRun p σ = some (a, σ₁) ∧ stockRun (k a) σ₁ = some (b, σ') := by
  rw [stockRun_bind] at run
  obtain ⟨⟨a, σ₁⟩, h, k⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a, σ₁, h, k⟩

/-- A stock GKR step of at least one level returns a point with a coordinate. -/
theorem gkrStep_point (n : Nat) {s s' : GkrState} {σ σ' : VerifierProgramState}
    (run : stockRun (gkrStep (n + 1) s) σ = some (s', σ')) : s'.point ≠ [] := by
  unfold gkrStep at run
  obtain ⟨_, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨⟨x, _⟩, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨_, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨_, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨_, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨_, _, -, run⟩ := stockRun_bind_some run
  obtain ⟨y, _, ys, run⟩ := stockRun_bind_some run
  cases run
  rw [VerifierProgram.sampleChallenges] at ys
  obtain ⟨_, _, -, ys⟩ := stockRun_bind_some ys
  obtain ⟨_, _, -, ys⟩ := stockRun_bind_some ys
  cases ys
  simp

/-- The stock sumcheck returns a challenge for each round. -/
theorem stockSumcheck_length (claim : E) (count : Nat) (eqs : List (Option E)) {σ σ' : VerifierProgramState}
    {pt : List E} {y : E} (run : stockRun (sumcheck claim count eqs) σ = some ((pt, y), σ')) :
    pt.length = eqs.length := by
  induction eqs generalizing claim σ pt with
  | nil => cases run; rfl
  | cons eq eqs ih =>
    simp only [sumcheck, stockRun_bind] at run
    obtain ⟨⟨m, σ₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r, σ₂⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨⟨pt', y'⟩, σ₃⟩, rest, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    simp [ih _ rest]

/-- The stock reads of a GKR step after its sumcheck, the challenges padded to two coordinates. -/
def childrenStock (step : Nat) (claim combiner : E) : VerifierProgram (List E × List E) := do
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let child2 ← VerifierProgram.readScalars (2 ^ step)
  let children := [child0, child1, child2]
  VerifierProgram.require (claim = polyEval (children.map prodE) combiner)
  let y ← VerifierProgram.sampleChallenges step
  return (children.map (multilinearEval · y), y ++ List.replicate (2 - step) 0)

/-- A stock state with `n` zeros after its point. -/
def padded (n : Nat) (s : GkrState) : List E × List E := (s.values, s.point ++ List.replicate n 0)

/-- The number of zeros after the point at the parity of the depth. -/
def oddPad (even : Bool) : Nat := if even then 0 else 1

/-- The root layer takes one variable at an odd depth and two at an even depth. -/
def rootStock (even : Bool) (values : List E) : VerifierProgram (List E × List E) := do
  let combiner ← VerifierProgram.sampleChallenge
  childrenStock (if even then 2 else 1) (polyEval values combiner) combiner

/-- The rounds of a layer below the root are each coordinate of the point but the last, then the last where `even`. -/
def layerRounds (even : Bool) (init : List E) (last : E) : List (Bool × Option E) :=
  init.map (fun p => (true, some p)) ++ [(even, some last)]

/-- A layer below the root runs its switched sumcheck, then the children of two levels. -/
def layerStock (even : Bool) (values point : List E) : VerifierProgram (List E × List E) := do
  let combiner ← VerifierProgram.sampleChallenge
  let some last := point.getLast? | VerifierProgram.fail
  let (x, claim) ← switchedStock (polyEval values combiner) 5 (layerRounds even point.dropLast last)
  let (values, y) ← childrenStock 2 claim combiner
  return (values, y ++ x)

/-- After the root, an active slot runs a layer and an inactive slot appends two zeros. -/
def slotsStock (even : Bool) : List Bool → List E × List E → VerifierProgram (List E × List E)
  | [], state => pure state
  | active :: rest, state => do
    let next ← if active then layerStock even state.1 state.2 else pure (state.1, state.2 ++ [0, 0])
    slotsStock even rest next

private theorem stock_map {α β : Type} (p : VerifierProgram α) (f : α → β) : f <$> p = p >>= fun x => pure (f x) :=
  rfl

theorem rootStock_eq (even : Bool) (values : List E) :
    rootStock even values = padded (oddPad even) <$> gkrStep (if even then 2 else 1) ⟨values, []⟩ := by
  cases even <;>
  simp only [rootStock, childrenStock, gkrStep, padded, oddPad, stock_map, program_bind_assoc, Bool.false_eq_true,
    ite_false, ite_true, List.map_nil, sumcheck] <;> rfl

private theorem active_ones (l : List E) :
    ((l.map fun p => (true, some p)).filter (·.1)).map (·.2) = l.map some := by
  induction l <;> simp_all

/-- The rounds of a layer at a point with the zero of an odd depth are the point's coordinates, and they spread the
challenges with that zero appended. -/
private theorem layerRounds_padded (even : Bool) (point : List E) (nonempty : point ≠ [] ∨ even = false) :
    ∃ init last, (point ++ List.replicate (oddPad even) 0).getLast? = some last ∧
      (point ++ List.replicate (oddPad even) 0).dropLast = init ∧
      ((layerRounds even init last).filter (·.1)).map (·.2) = point.map some ∧
      ∀ x : List E, x.length = point.length →
        spread ((layerRounds even init last).map (·.1)) x = x ++ List.replicate (oddPad even) 0 := by
  have window (n : Nat) (x : List E) (len : x.length = n) (b : Nat) :
      spread (List.replicate n true ++ List.replicate b false) x = x ++ List.replicate b 0 := by
    subst len
    simpa using spread_window 0 b x
  cases even with
  | false =>
    refine ⟨point, 0, by simp [oddPad], by simp [oddPad], ?_, fun x len => ?_⟩
    · simp [layerRounds, List.filter_append, active_ones]
    · simpa [layerRounds, oddPad, Function.comp_def] using window point.length x len 1
  | true =>
    have ne : point ≠ [] := nonempty.resolve_right (by decide)
    obtain ⟨init, last, rfl⟩ : ∃ init last, point = init ++ [last] :=
      ⟨point.dropLast, point.getLast ne, (List.dropLast_append_getLast ne).symm⟩
    refine ⟨init, last, by simp [oddPad], by simp [oddPad], ?_, fun x len => ?_⟩
    · simp [layerRounds, List.filter_append, active_ones]
    · have := window (init.length + 1) x (by simpa using len) 0
      simpa [layerRounds, oddPad, Function.comp_def, List.replicate_succ'] using this

/-- A layer at a point with the zero of an odd depth runs as the stock step of two levels with that zero appended. -/
theorem layerStock_eq (even : Bool) (values point : List E) (nonempty : point ≠ [] ∨ even = false) :
    StockEq (layerStock even values (point ++ List.replicate (oddPad even) 0))
      (padded (oddPad even) <$> gkrStep 2 ⟨values, point⟩) := by
  obtain ⟨init, last, hl, hi, eqs, spreads⟩ := layerRounds_padded even point nonempty
  simp only [layerStock, hl, hi, switchedStock_spread, eqs, gkrStep, padded, stock_map, program_bind_assoc]
  refine StockEq.bind (StockEq.of_eq rfl) fun _ combiner _ _ => ?_
  refine StockEq.bind (StockEq.of_eq rfl) fun σ r σ' run => ?_
  obtain ⟨x, claim⟩ := r
  have len := stockSumcheck_length _ _ _ run
  simp only [List.length_map] at len
  dsimp only
  rw [spreads x len]
  simp only [childrenStock, program_bind_assoc]
  apply StockEq.of_eq
  simp only [List.append_nil, List.replicate_zero, Nat.sub_self]
  rfl

/-- The active slots run the stock steps of two levels on the state with its zeros. -/
theorem slotsStock_active (even : Bool) (n : Nat) (rest : List Bool) (s : GkrState)
    (nonempty : s.point ≠ [] ∨ even = false) :
    StockEq (slotsStock even (List.replicate n true ++ rest) (padded (oddPad even) s))
      ((List.replicate n 2).foldlM (fun s step => gkrStep step s) s >>=
        fun s => slotsStock even rest (padded (oddPad even) s)) := by
  induction n generalizing s with
  | zero => exact StockEq.of_eq rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, slotsStock, ite_true, List.foldlM_cons]
    refine (StockEq.bind (layerStock_eq even s.values s.point nonempty) fun σ x σ' _ =>
      StockEq.of_eq rfl).trans ?_
    rw [stock_map, program_bind_assoc, program_bind_assoc]
    exact StockEq.bind (StockEq.of_eq rfl) fun _ s' _ run => ih s' (.inl (gkrStep_point 1 run))

/-- The inactive slots append two zeros each. -/
theorem slotsStock_inactive (even : Bool) (n : Nat) (state : List E × List E) :
    slotsStock even (List.replicate n false) state = pure (state.1, state.2 ++ List.replicate (2 * n) 0) := by
  induction n generalizing state with
  | zero => simp [slotsStock]
  | succ n ih =>
    simp only [List.replicate_succ, slotsStock, Bool.false_eq_true, ite_false]
    change slotsStock even (List.replicate n false) _ = _
    rw [ih]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    congr 3

/-- The universal GKR in stock form reads the roots, runs the root layer and the slots, and cuts the point by `cut`
coordinates. -/
def gkrStockU (even : Bool) (slots : List Bool) (cut : Nat) : VerifierProgram (E × List E × List E) := do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let root ← rootStock even [shared, shared, count]
  let final ← slotsStock even slots root
  pure (count, final.2.take (final.2.length - cut), final.1)

/-- The stock GKR at depth `d` is a step of one level at an odd depth or two at an even depth, then steps of two. -/
theorem gkrLayers_first (d : Nat) (pos : 1 ≤ d) (s : GkrState) :
    gkrLayers d s = gkrStep (if d % 2 = 0 then 2 else 1) s >>=
      fun s => (List.replicate ((d - 1) / 2) 2).foldlM (fun s step => gkrStep step s) s := by
  rw [gkrLayers_schedule, gkrSchedule]
  by_cases even : d % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, d = 2 * n + 2 := ⟨d / 2 - 1, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_left even, List.nil_append, show (2 * n + 2) / 2 = n + 1 by omega,
      show (2 * n + 2 - 1) / 2 = n by omega, List.replicate_succ, List.foldlM_cons]
  · rw [ite_eq_left (by omega), ite_eq_right even, List.singleton_append, List.foldlM_cons,
      show (d - 1) / 2 = d / 2 by omega]

/-- At a bus depth `d` between one and the largest depth `D` of the range, with `L` slots after the root, the universal
GKR runs as the stock GKR at depth `d` with its point continued by zeros to `D` coordinates. -/
theorem gkrStockU_eq (d D L : Nat) (pos : 1 ≤ d) (le : d ≤ D) (fits : D ≤ 2 + 2 * L) :
    StockEq (gkrStockU (decide (d % 2 = 0))
        (List.replicate ((d - 1) / 2) true ++ List.replicate (L - (d - 1) / 2) false) (2 + 2 * L - D))
      ((fun r => (r.1, r.2.1 ++ List.replicate (D - d) 0, r.2.2)) <$> LeanVM.Protocol.Verifier.verifyGkrGrandProducts
                  d) := by
  have cutZeros (P : List E) (z c : Nat) (h : c ≤ z) :
      (P ++ List.replicate z 0).take ((P ++ List.replicate z 0).length - c) = P ++ List.replicate (z - c) 0 := by
    rw [List.length_append, List.length_replicate, show P.length + z - c = P.length + (z - c) by omega,
      List.take_length_add_append, List.take_replicate, Nat.min_eq_left (Nat.sub_le z c)]
  have step : (if d % 2 = 0 then 2 else 1) = if decide (d % 2 = 0) then 2 else 1 := by simp
  unfold gkrStockU LeanVM.Protocol.Verifier.verifyGkrGrandProducts
  simp only [stock_map, program_bind_assoc]
  refine StockEq.bind (StockEq.of_eq rfl) fun _ shared _ _ => StockEq.bind (StockEq.of_eq rfl) fun _ count _ _ => ?_
  rw [rootStock_eq, gkrLayers_first d pos, stock_map, program_bind_assoc, program_bind_assoc, step]
  refine StockEq.bind (StockEq.of_eq rfl) fun _ s _ run => ?_
  have nonempty : s.point ≠ [] ∨ decide (d % 2 = 0) = false := by
    by_cases e : d % 2 = 0
    · simp only [e, decide_true, ite_true] at run
      exact .inl (gkrStep_point 1 run)
    · simp [e]
  refine (StockEq.bind (slotsStock_active _ _ _ s nonempty) fun _ _ _ _ => StockEq.of_eq rfl).trans ?_
  rw [program_bind_assoc]
  refine StockEq.bind (StockEq.of_eq rfl) fun _ final _ _ => ?_
  rw [slotsStock_inactive]
  apply StockEq.of_eq
  simp only [padded, oddPad, program_pure_bind, List.append_assoc, ← List.replicate_add]
  have parity (P : Nat → Prop) (h0 : d % 2 = 0 → P 0) (h1 : d % 2 = 1 → P 1) :
      P (if decide (d % 2 = 0) = true then 0 else 1) := by
    by_cases e : d % 2 = 0
    · simpa [e] using h0 e
    · simpa [e] using h1 (by omega)
  rw [cutZeros _ _ _ (parity (fun o => 2 + 2 * L - D ≤ o + 2 * (L - (d - 1) / 2)) (fun _ => by omega)
    fun _ => by omega)]
  rw [parity (fun o => o + 2 * (L - (d - 1) / 2) - (2 + 2 * L - D) = D - d) (fun _ => by omega) fun _ => by omega]

end VerifierCircuit.Proof
