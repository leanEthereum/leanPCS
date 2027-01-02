module

public import VerifierCircuit.Proof.SizesUStacking
public import VerifierCircuit.Proof.FinishPortActions
import Batteries.Control.Lemmas

/-! # The kappas and the totals of the stacking at the run level

The facts in this module hold for each run from each builder, with no allocation premise. Each kappa of `Order.new`
has the one-hot of its source (`order_new_shape`). `Order.layOut` keeps the kappas of the order (`layOut_kappas`) and
gives the totals of the one-hots of its kappas (`layOut_totals`). The stack one-hot and the depth one-hot of
`Stacking.new` have as largest values the logs of these totals (`stacking_highs`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

open LeanVM.Protocol.Verifier (Layout)

attribute [local instance] lexOrd

/-- A run of `mapM` relates each input to its output when each run of a step does. -/
theorem mapM_run_forall₂ {α β : Type} {f : α → Build β} {P : α → β → Prop}
    (hf : ∀ x {s t y}, (f x).run s = some (y, t) → P x y) :
    ∀ (xs : List α) {s t : Builder} {ys : List β}, (xs.mapM f).run s = some (ys, t) → List.Forall₂ P xs ys
  | [], _, _, _, built => by cases built; exact .nil
  | x :: xs, _, _, _, built => by
    rw [List.mapM_cons] at built
    obtain ⟨y, u, first, run⟩ := run_bind built
    obtain ⟨zs, v, rest, run⟩ := run_bind run
    cases run
    exact .cons (hf x first) (mapM_run_forall₂ hf xs rest)

/-- Each kappa of a run of `Order.new` has the one-hot of its source. -/
theorem order_new_shape {memory : OneHot} {heights : List OneHot} {sources : Std.TreeSet Source}
    {s t : Builder} {order : Order} (run : (Order.new memory heights sources).run s = some (order, t)) :
    ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa →
      KappaShape memory heights source kappa.oneHot := by
  unfold Order.new at run
  obtain ⟨kappas, u, hk, run⟩ := run_bind run
  cases run
  have each := mapM_run_forall₂ (P := fun x y => y.1 = x ∧ KappaShape memory heights x y.2.oneHot)
    (fun x s t y run => by
      obtain ⟨oneHot, u1, first, run⟩ := run_bind run
      obtain ⟨_, _, -, run⟩ := run_bind run
      obtain ⟨_, _, -, run⟩ := run_bind run
      cases run
      refine ⟨rfl, ?_⟩
      obtain ⟨source, offset⟩ := x
      dsimp only at first ⊢
      unfold KappaShape
      by_cases zero : source = 0
      · simp only [zero, ↓reduceIte] at first ⊢
        obtain ⟨-, -, low, -, length⟩ := OneHot.new_bounds first
        exact ⟨low, by omega⟩
      · simp only [zero, ↓reduceIte] at first ⊢
        by_cases one : source = 1
        · simp only [one, ↓reduceIte] at first ⊢
          obtain ⟨size, u2, e, first⟩ := run_bind first
          cases e
          cases first
          exact ⟨_, rfl, rfl⟩
        · simp only [one, ↓reduceIte] at first ⊢
          obtain ⟨size, u2, e, first⟩ := run_bind first
          cases first
          exact ⟨size, liftM_run e, rfl⟩) _ hk
  intro source kappa found
  have keys : kappas.map Prod.fst = sources.toList := by
    rw [map_of_forall₂ (f := id) (each.imp fun {_ _} h => h.1), List.map_id]
  have pairwise : kappas.Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
    have distinct := Std.TreeSet.distinct_toList (t := sources)
    rw [← keys] at distinct
    exact List.pairwise_map.mp distinct
  by_cases mem : source ∈ kappas.map Prod.fst
  · obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.mp mem
    dsimp only at found
    rw [Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise hm] at found
    cases found
    obtain ⟨x, -, e, shape⟩ := forall₂_mem each hm
    dsimp only at e
    exact e ▸ shape
  · dsimp only at found
    rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at found
    cases found

/-- The actions on an order whose run from each order and each builder keeps the kappas of the order. -/
@[instance_reducible] def kappaActions : PortActions (StateT Order Build) where
  keeps f := ∀ (order order' : Order) (s t : Builder) a, ((f.run order).run s = some ((a, order'), t)) →
    order'.kappas = order.kappas
  pure _ _ _ _ _ _ run := by cases run; rfl
  bind first next order order' s t a run := by
    rw [StateT.run_bind] at run
    obtain ⟨⟨x, mid⟩, u, r1, r2⟩ := run_bind run
    exact (next x mid order' u t a r2).trans (first order mid s u x r1)

attribute [local instance] kappaActions

private theorem kappas_get : PortsKept (get : StateT Order Build Order) := by
  intro _ _ _ _ _ run; cases run; rfl

private theorem kappas_option {α : Type} (x : Option α) : PortsKept (liftM x : StateT Order Build α) := by
  intro _ _ _ _ _ run; cases x <;> cases run; rfl

private theorem kappas_lift {α : Type} (f : Build α) : PortsKept (liftM f : StateT Order Build α) := by
  intro order _ _ _ _ run
  rw [show (liftM f : StateT Order Build α).run order = (do let a ← f; pure (a, order)) from rfl] at run
  obtain ⟨_, _, -, run⟩ := run_bind run
  cases run
  rfl

private theorem kappas_modify (f : Order → Order) (hf : ∀ order, (f order).kappas = order.kappas) :
    PortsKept (modify f : StateT Order Build PUnit) := by
  intro _ _ _ _ _ run; cases run; exact hf _

attribute [local irreducible] kappaActions

/-- One step of a proof that an action keeps the kappas of the order. -/
macro "kappas_step" : tactic => `(tactic| first
  | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
  | with_reducible apply kappas_get | with_reducible apply kappas_option | with_reducible apply kappas_lift
  | (with_reducible apply kappas_modify; intro _; rfl)
  | with_reducible apply keepPorts_list | with_reducible apply keepPorts_fold | with_reducible apply keepPorts_for
  | with_reducible apply keepPorts_map | split)

private theorem greater_kappas (a b : Source) : PortsKept (Order.greater a b) := by
  unfold Order.greater
  repeat kappas_step

private theorem layOut_kept (kappas : List Source) : PortsKept (Order.layOut kappas) := by
  simp only [Order.layOut, Std.Legacy.Range.forIn_eq_forIn_range']
  repeat first | kappas_step | with_reducible apply greater_kappas

/-- A run of `Order.layOut` keeps the kappas of the order. -/
theorem layOut_kappas (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) : order'.kappas = order.kappas := by
  have kept := layOut_kept kappas
  with_unfolding_all exact kept order order' s t r run

/-- A run of a bound action on an order is a run of each part. -/
theorem order_run_bind {α β : Type} {f : StateT Order Build α} {g : α → StateT Order Build β} {order order' : Order}
    {s u : Builder} {b : β} (run : (((f >>= g).run order).run s = some ((b, order'), u))) :
    ∃ a mid t, (f.run order).run s = some ((a, mid), t) ∧ ((g a).run mid).run t = some ((b, order'), u) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨a, mid⟩, t, first, rest⟩ := run_bind run
  exact ⟨a, mid, t, first, rest⟩

/-- A run of `Order.layOut` gives the totals of the one-hots of its kappas in the order. -/
theorem layOut_totals (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) :
    ∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
      r.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧ r.2.high = (sizes.map fun o => 2 ^ o.high).sum := by
  unfold Order.layOut at run
  obtain ⟨_, _, _, e, run⟩ := order_run_bind run
  cases e
  obtain ⟨sizes, _, _, e, run⟩ := order_run_bind run
  have found : (kappas.mapM fun kappa => (·.oneHot) <$> order.kappas[kappa]?) = some sizes := by
    revert e
    cases (kappas.mapM fun kappa => (·.oneHot) <$> order.kappas[kappa]?) <;> intro e <;> cases e
    rfl
  generalize LeanVM.Protocol.Verifier.stackOffsets _ = offsets at run
  obtain ⟨indices, _⟩ := offsets
  dsimp only at run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  cases run
  exact ⟨sizes, mapM_forall₂ found, rfl, rfl⟩

/-- The stack one-hot and the depth one-hot of each run of `Stacking.new` have as largest values the logs of the
totals of the least one-hots and of the capped totals of the largest one-hots. `l` has the push blocks of the tables. -/
theorem stacking_highs {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : Layout}
    (push : l.push.length = (LeanVM.Protocol.Verifier.tables.map (·.flushes.push.length)).sum)
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st, t)) :
    ∃ stackHigh pushHigh : Nat,
      st.stack.high = max (max LeanVM.Parameters.Whir.minLogStack
          (log2Ceil (stackTotal l.logBytecode memory.low (heights.map (·.low)))))
        (max LeanVM.Parameters.Whir.minLogStack (log2Ceil (min stackHigh (2 ^ l.stackLog)))) ∧
      st.depth.high = max (max 0 (log2Ceil (pushTotal l.logBytecode memory.low (heights.map (·.low)))))
        (max 0 (log2Ceil (min pushHigh (2 ^ l.stackLog)))) := by
  unfold Stacking.new at run
  dsimp only at run
  simp only [guard] at run
  split at run
  swap
  · simp [StateT.run_failure] at run
  simp only [StateT.run_bind, StateT.run_pure] at run
  obtain ⟨_, e, run⟩ := Option.bind_eq_some_iff.mp run
  cases e
  obtain ⟨⟨order, t1⟩, hOrder, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨⟨stackedBlocks, stackTotal', pushBlocks, busTotal, countBlocks⟩, order'⟩, t2⟩, hLay, run⟩ :=
    Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨r1, o1⟩, u1⟩, h1, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, h2, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lanes, t4⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨depth, depthBits⟩, t5⟩, hDepth, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 h2 hStack hDepth ⊢
  have shape := order_new_shape hOrder
  obtain ⟨sizes1, found1, low1, -⟩ := layOut_totals _ h1
  obtain ⟨sizes2, found2, low2, -⟩ := layOut_totals _ h2
  rw [layOut_kappas _ h1] at found2
  have lowTotal : ∀ (sources : List Source) (sizes : List OneHot),
      List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) sources sizes →
      (sizes.map fun o => 2 ^ o.low).sum =
        (sources.map fun k => 2 ^ kappaValue memory.low (heights.map (·.low)) k).sum := fun sources sizes found =>
    congrArg List.sum (map_of_forall₂ (found.imp fun {k o} h => by
      obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [(kappaShape_bounds (shape k kappa hk)).1]))
  refine ⟨r1.2.high, r2.2.high, ?_, ?_⟩
  · rw [logSize_high hStack]
    dsimp only
    rw [low1, lowTotal _ _ found1, stackTotal]
  · rw [logSize_high hDepth]
    dsimp only
    rw [low2, lowTotal _ _ found2, pushTotal, List.splitAt_eq, push]

end VerifierCircuit.Proof
