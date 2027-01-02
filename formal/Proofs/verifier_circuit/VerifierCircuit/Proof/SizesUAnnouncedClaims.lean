module

public import VerifierCircuit.Proof.SizesUAnnouncedFacts
import Batteries.Control.Lemmas

/-! # The stack log hint of the size gadget

Each kappa of `Order.new` has the one-hot of the memory, of a table height, or a one-hot of one value, shifted by an
offset (`order_new_each`). Where these one-hots have their values at least their least values, so do the kappas, so
the total of the least values of a `layOut` is at most the total of the values (`layOut_lowValue`). `logSize` keeps
this order, so the stack one-hot of each run of the size gadget has its value at least its least value
(`readAnnouncedU_stackHint`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables)

attribute [local instance] lexOrd

/-- Each kappa of a run of `Order.new` has a one-hot of `P` where the memory and the table one-hots have `P`, `P` holds
after a shift of the least value and the value, and each one-hot of one value has `P`. -/
theorem order_new_each (P : OneHot → Prop) {memory : OneHot} {heights : List OneHot} (hm : P memory)
    (hh : ∀ o ∈ heights, P o) (shift : ∀ o d, P o → P { o with low := o.low + d, value := o.value + d })
    (single : ∀ d {s t : Builder} {o : OneHot}, (OneHot.new d d d).run s = some (o, t) → P o)
    {sources : Std.TreeSet Source} {s t : Builder} {order : Order}
    (run : (Order.new memory heights sources).run s = some (order, t)) :
    ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa → P kappa.oneHot := by
  unfold Order.new at run
  obtain ⟨kappas, u, hk, run⟩ := run_bind run
  cases run
  have each := mapM_run_forall₂ (P := fun x y => y.1 = x ∧ P y.2.oneHot)
    (fun x s t y run => by
      obtain ⟨oneHot, u1, first, run⟩ := run_bind run
      obtain ⟨_, _, -, run⟩ := run_bind run
      obtain ⟨_, _, -, run⟩ := run_bind run
      cases run
      refine ⟨rfl, ?_⟩
      obtain ⟨source, offset⟩ := x
      dsimp only at first ⊢
      by_cases zero : source = 0
      · simp only [zero, ↓reduceIte] at first
        exact single _ first
      · simp only [zero, ↓reduceIte] at first
        by_cases one : source = 1
        · simp only [one, ↓reduceIte] at first
          obtain ⟨size, u2, e, first⟩ := run_bind first
          cases e
          cases first
          exact shift _ _ hm
        · simp only [one, ↓reduceIte] at first
          obtain ⟨size, u2, e, first⟩ := run_bind first
          cases first
          exact shift _ _ (hh size (List.mem_of_getElem? (liftM_run e)))) _ hk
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
    obtain ⟨x, -, -, p⟩ := forall₂_mem each hm
    exact p
  · dsimp only at found
    rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at found
    cases found

/-- The total of the least values of a run of `Order.layOut` is at most the total of the values where each kappa of the
order has its value at least its least value. -/
theorem layOut_lowValue (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (each : ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa →
      kappa.oneHot.low ≤ kappa.oneHot.value)
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) : r.2.low ≤ r.2.value := by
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
  refine List.sum_le_sum fun o mem => Nat.pow_le_pow_right (by decide) ?_
  obtain ⟨k, -, h⟩ := forall₂_mem (mapM_forall₂ found) mem
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact each k kappa hk

/-- The stack one-hot of each run of `Stacking.new` has its value at least its least value where the memory and the
table one-hots have. -/
theorem stacking_stackHint {memory : OneHot} {heights : List OneHot} {l : Layout} (hm : memory.low ≤ memory.value)
    (hh : ∀ o ∈ heights, o.low ≤ o.value) :
    BuildReturns (Stacking.new memory heights l) (fun st => st.stack.low ≤ st.stack.value) := by
  constructor
  intro s t st run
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
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at h1 hStack ⊢
  have each := order_new_each (fun o => o.low ≤ o.value) hm hh (fun o d h => by dsimp only; omega)
    (fun d _ _ _ run => let ⟨_, _, low, value, _⟩ := OneHot.new_bounds run; by omega) hOrder
  exact ((logSize_bounds _ _).run hStack).1 (layOut_lowValue _ each h1)

/-- The stack log hint of each run of the size gadget is at least the least value of its one-hot. -/
theorem readAnnouncedU_stackHint (l : Layout) (r : Range) :
    WalkReturns (Universal.readAnnounced l r) (fun x => x.1.stacking.stack.low ≤ x.1.stacking.stack.value) := by
  rw [readAnnouncedU_form]
  refine WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c => BuildReturns.liftWalk ?_
  unfold sizesOf announcedSize
  have new (low high value : Nat) : BuildReturns (OneHot.new low high value) (fun o => o.low ≤ o.value) :=
    ⟨fun run => let ⟨_, _, low, value, _⟩ := OneHot.new_bounds run; by omega⟩
  simp only [bind_assoc, pure_bind, counts_form]
  refine (new _ _ _).bind fun memory hm => ?_
  iterate 5 refine BuildReturns.skip _ fun _ => ?_
  refine (BuildReturns.mapList _ fun _ _ => new _ _ _).bind fun heights hh => BuildReturns.skip _ fun _ => ?_
  exact (stacking_stackHint hm hh).bind fun _ h => BuildReturns.skip _ fun _ => BuildReturns.pure h

end VerifierCircuit.Proof
