module

public import VerifierCircuit.Proof.FinishUReadyLog
public import VerifierCircuit.Proof.SizesUOrderStep
public import VerifierCircuit.Proof.StackUWeightReplay

/-! # Readiness of the order of the kappas

The kappas of the sources, each comparison of two kappas and the blocks that `layOut` lays end to end keep the builder
ready for the finisher and bound the order and the powers, for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Source Kappa Order Block)

attribute [local instance] lexOrd

private theorem KappaBound.grow {kappa : Kappa} {s t : Builder} (h : KappaBound kappa s)
    (z : s.values.size ≤ t.values.size) : KappaBound kappa t :=
  ⟨h.1.grow z, listBound_grow h.2.1 z, valBound_grow h.2.2 z⟩

/-- The order of the kappas of bounded sizes is bounded. -/
theorem Order.new_ready {memory : OneHot} {heights : List OneHot} {s : Builder} (hm : OneHotBound memory s)
    (hh : ∀ o ∈ heights, OneHotBound o s) (sources : Std.TreeSet Source) :
    ReadyStep s (Order.new memory heights sources) OrderBound := by
  unfold Order.new
  apply (StateStep.mapList _ (P := fun (p : Source × Kappa) b => KappaBound p.2 b) (fun h z => h.grow z)
    fun source _ b z => ?_).bind
  · intro kappas _ _ _ hk
    exact .pure ⟨fun _ _ e => ofList_value (P := fun k => KappaBound k _) (ys := kappas) hk e,
      fun _ _ e => by simp at e⟩
  obtain ⟨src, offset⟩ := source
  have kappa : ReadyStep b (do
      if src = 0 then return ← OneHot.new offset offset offset
      let size ← if src = 1 then pure memory else liftM heights[src - 2]?
      return { size with low := size.low + offset, value := size.value + offset }) OneHotBound := by
    split
    · exact OneHot.new_ready _ _ _ _
    · dsimp only
      split
      · exact (StateStep.pure (hm.grow z)).bind fun _ _ _ _ h => .pure h
      · exact (readyOption _ _ fun o e => (hh o (List.mem_of_getElem? e)).grow z).bind fun _ _ _ _ h => .pure h
  apply (kappa).bind; intro o _ _ z₁ ho
  apply (OneHot.mask_ready ho).bind; intro mask _ _ z₂ hmask
  apply (power_ready (ho.grow z₂) 1).bind; intro step _ _ z₃ hstep
  exact .pure ⟨ho.grow (by omega), listBound_grow hmask z₃, hstep⟩

private theorem orderGrow {order : Order} {b c : Builder} (h : OrderBound order b)
    (z : b.values.size ≤ c.values.size) : OrderBound order c := h.grow z

/-- A comparison of two kappas of a bounded order is bounded, and so is the order after it. -/
theorem Order.greater_ready (a b : Source) {s : Builder} {order : Order} (ho : OrderBound order s) :
    StateReady OrderBound s order (Order.greater a b) ValBound := by
  unfold Order.greater
  split
  · exact .pure ho (constant_bound _ _)
  apply StateReady.get
  split
  · rename_i x e
    exact .pure ho (ho.2 _ x e)
  apply StateReady.get
  apply (StateReady.lift orderGrow ho (readyOption (P := fun k _ => order.kappas[a]? = some k) _ _
    fun _ e => e)).bind
  rintro ⟨kappaA, maskA, _⟩ y t z hy hka
  apply StateReady.get
  apply (StateReady.lift orderGrow hy (readyOption (P := fun k _ => y.kappas[b]? = some k) _ _ fun _ e => e)).bind
  intro kb y' t' z' hy' hkb
  have boundA := (ho.1 a _ hka).grow (z.trans z')
  have boundB := (hy.1 b _ hkb).grow z'
  have body (k : Nat) (y'' : Order) (u : Builder) (z'' : t'.values.size ≤ u.values.size) (hy'' : OrderBound y'' u) :
      StateReady OrderBound u y'' (if k < kappaA.high then liftM maskA[k]? else pure (Val.constant 0)) ValBound := by
    split
    · exact StateReady.lift orderGrow hy'' (readyGet (listBound_grow boundA.2.1 z'') k)
    · exact .pure hy'' (constant_bound _ _)
  apply (StateReady.mapList _ hy' (B := ValBound) (fun h z => valBound_grow h z) fun k _ => body k).bind
  intro below y₃ t₃ z₃ hy₃ hbelow
  apply (StateReady.lift orderGrow hy₃ (OneHot.select_ready (boundB.1.grow z₃) hbelow)).bind
  intro g y₄ t₄ z₄ hy₄ hg
  apply (StateReady.modify _ ?_).bind
  · intro _ y₅ t₅ z₅ hy₅ _
    exact .pure hy₅ (valBound_grow hg z₅)
  refine ⟨hy₄.1, fun pair x e => ?_⟩
  rw [Std.TreeMap.getElem?_insert] at e
  split at e
  · cases e; exact hg
  · exact hy₄.2 pair x e

/-- The blocks that `layOut` lays end to end from a bounded order have bounded powers, and so has their total. -/
theorem Order.layOut_ready (kappas : List Source) {s : Builder} {order : Order} (ho : OrderBound order s) :
    StateReady OrderBound s order (Order.layOut kappas)
      (fun r b => (∀ block ∈ r.1, ValBound block.power b) ∧ ValBound r.2.power b) := by
  unfold Order.layOut
  apply StateReady.get
  apply (StateReady.lift orderGrow ho (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro sizes y₁ t₁ z₁ hy₁ _
  apply (StateReady.lift orderGrow hy₁ (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro groups y₂ t₂ z₂ hy₂ _
  have table {kappa : Source} {u : Builder} (z : s.values.size ≤ u.values.size) (y : Order) (hy : OrderBound y u) :
      StateReady OrderBound u y (liftM order.kappas[kappa]?) (fun k b => KappaBound k b) :=
    StateReady.lift orderGrow hy (readyOption _ _ fun k e => (ho.1 kappa k e).grow z)
  have span (p : Source × Nat) (y : Order) (u : Builder) (z : t₂.values.size ≤ u.values.size)
      (hy : OrderBound y u) : StateReady OrderBound u y (do Universal.power (← liftM order.kappas[p.1]?).oneHot p.2)
        ValBound :=
    (table (by omega) y hy).bind fun k y' u' _ hy' hk => StateReady.lift orderGrow hy' (power_ready hk.1 p.2)
  apply (StateReady.mapList _ hy₂ (B := ValBound) (fun h z => valBound_grow h z) fun p _ => span p).bind
  intro spans y₃ t₃ z₃ hy₃ hspans
  dsimp only
  apply (StateReady.forList _ _ (fun (powers : Array Val) b => ListBound powers.toList b) hy₃ (by simp [ListBound])
    ?_).bind
  · intro powers y₄ t₄ z₄ hy₄ hpowers
    apply (StateReady.lift orderGrow hy₄ (product_ready spans (listBound_grow hspans z₄))).bind
    intro p y₅ t₅ z₅ hy₅ hp
    refine .pure hy₅ ⟨fun block m => ?_, hp⟩
    obtain ⟨⟨⟨kappa, power⟩, index⟩, m', rfl⟩ := List.mem_map.mp m
    exact valBound_grow (hpowers power (List.of_mem_zip (List.of_mem_zip m').1).2) z₅
  rintro ⟨⟨kappa, count⟩, g⟩ _ powers y u z hy hpowers
  apply (StateReady.foldList _ _ ValBound hy (constant_bound _ _) ?_).bind
  · intro start y' u' z' hy' hstart
    apply (table (by omega) y' hy').bind; intro k y'' u'' z'' hy'' hk
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    apply (StateReady.forList _ _ (fun (p : Array Val × Val) b => ListBound p.1.toList b ∧ ValBound p.2 b) hy''
      ⟨listBound_grow hpowers (by omega), valBound_grow hstart z''⟩ ?_).bind
    · rintro ⟨ps, _⟩ y₃ u₃ z₃ hy₃ ⟨hps, _⟩
      exact .pure hy₃ hps
    rintro _ _ ⟨ps, power⟩ y₃ u₃ z₃ hy₃ ⟨hps, hpower⟩
    apply (StateReady.lift orderGrow hy₃ (readyMul _ _ hpower (valBound_grow hk.2.2 z₃))).bind
    intro q y₄ u₄ z₄ hy₄ hq
    refine .pure hy₄ ⟨fun v m => ?_, hq⟩
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (fun m => valBound_grow (hps v m) z₄) (fun e => e ▸ valBound_grow hpower z₄)
  rintro ⟨⟨⟨other, _⟩, span⟩, h⟩ m start y' u' z' hy' hstart
  have hspan : ValBound span u' := valBound_grow (hspans span
    (List.of_mem_zip (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp m).1)).2) (by omega)
  have mixed (before : Val) (y₅ : Order) (u₅ : Builder) (z₅ : u'.values.size ≤ u₅.values.size)
      (hy₅ : OrderBound y₅ u₅) (hb : ValBound before u₅) : StateReady OrderBound u₅ y₅
        (do let d ← liftM (mux before span (Val.constant 1)); liftM (start.mul d)) ValBound :=
    (StateReady.lift orderGrow hy₅ (readyMux _ _ _ hb (valBound_grow hspan z₅) (constant_bound _ _))).bind
      fun d y₆ u₆ z₆ hy₆ hd => StateReady.lift orderGrow hy₆ (readyMul _ _ (valBound_grow hstart (by omega)) hd)
  dsimp only
  split
  · apply (Order.greater_ready _ _ hy').bind; intro gr y₅ u₅ z₅ hy₅ hgr
    apply (StateReady.lift orderGrow hy₅ (readyAdd _ _ (constant_bound _ _) hgr)).bind
    intro before y₆ u₆ z₆ hy₆ hb
    exact mixed before y₆ u₆ (by omega) hy₆ hb
  · apply (Order.greater_ready _ _ hy').bind; intro before y₅ u₅ z₅ hy₅ hb
    exact mixed before y₅ u₅ z₅ hy₅ hb

end VerifierCircuit.Proof
