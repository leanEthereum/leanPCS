module

public import VerifierCircuit.Proof.SwitchReady
public import VerifierCircuit.Proof.FinishMultilinearInputs
public import VerifierCircuit.Proof.SizesUBase
public import LeanPCS.Spec.VerifierCircuit.Universal.Shape
import Batteries.Control.Lemmas

/-! # Readiness of the size gadgets of a range

The one-hot of a size, its mask and its selection, the row count at a height that is data, the search of the class and
the rejection keep the builder ready for the finisher and bound their outputs, for any hints.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

/-- A guard keeps the builder. -/
theorem guard_ready (p : Prop) [Decidable p] (s : Builder) : ReadyStep s (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using StateStep.pure (I := FinishReady) (s := s) (x := ()) (P := fun _ _ => True) trivial
  · constructor; intro _ _ _ run; simp [h, Option.failure_eq_none] at run

/-- Reading a value keeps the builder. -/
theorem value_ready (v : Val) (s : Builder) : ReadyStep s v.value (fun _ _ => True) :=
  ⟨fun h r => by cases r; exact ⟨h, le_rfl, trivial⟩⟩

/-- A free value is bounded. -/
theorem valFree_ready (v : E) (s : Builder) : ReadyStep s (Val.free v) ValBound := by
  unfold Val.free; rw [← bind_pure_comp]
  apply (StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h sz => h.trans_le sz)
    (fun x _ t _ => readyFree x t)).bind
  intro d _ _ _ hd; exact .pure (fun _ e => by cases e; exact hd)

/-- The one-hot of a size keeps the builder ready and bounds its entries. -/
theorem OneHot.new_ready (low high value : Nat) (s : Builder) :
    ReadyStep s (OneHot.new low high value) OneHotBound := by
  unfold OneHot.new
  apply (guard_ready _ s).bind; intro _ _ _ _ _
  apply (guard_ready _ _).bind; intro _ _ _ _ _
  apply (readyBooleans _ _).bind; intro bits _ _ _ hb
  apply (eqKernel_ready hb).bind; intro entries _ _ _ he
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial fun x m _ _ z _ =>
    (readyAssertEq _ _ (valBound_grow (he x (List.mem_of_mem_drop m)) z) (constant_bound _ _)).bind
      fun _ _ _ _ _ => .pure trivial).bind
  intro _ _ _ z _
  exact .pure fun x m => valBound_grow (he x (List.mem_of_mem_take m)) z

/-- The mask of a one-hot keeps the builder ready and bounds its entries. -/
theorem OneHot.mask_ready {s : Builder} {o : OneHot} (ho : OneHotBound o s) : ReadyStep s o.mask ListBound := by
  unfold OneHot.mask
  apply (StateStep.foldList _ _ _ (fun (p : List Val × Val) b => ListBound p.1 b ∧ ValBound p.2 b)
    ⟨fun _ h => by simp at h, constant_bound _ _⟩ ?_).bind
  · rintro ⟨above, _⟩ _ _ _ ⟨ha, _⟩
    exact .pure fun v hv => (List.mem_append.mp hv).elim
      (fun m => (List.eq_of_mem_replicate m) ▸ constant_bound _ _) (ha v)
  · rintro entry m ⟨mask, above⟩ _ z ⟨hm, ha⟩
    apply (readyAdd _ _ ha (valBound_grow (ho entry (List.mem_of_mem_drop (List.mem_reverse.mp m))) z)).bind
    intro a _ _ z' h
    exact .pure ⟨fun v hv => (List.mem_cons.mp hv).elim (· ▸ h) (fun m => valBound_grow (hm v m) z'), h⟩

private def PairsBound (ds : List (Val × Val)) (b : Builder) : Prop := ∀ p ∈ ds, ValBound p.1 b ∧ ValBound p.2 b

private theorem PairsBound.grow {ds : List (Val × Val)} {b c : Builder} (h : PairsBound ds b)
    (z : b.values.size ≤ c.values.size) : PairsBound ds c :=
  fun p m => ⟨valBound_grow (h p m).1 z, valBound_grow (h p m).2 z⟩

private theorem addTo_ready {s : Builder} (distinct : List (Val × Val)) {entry value : Val}
    (hd : PairsBound distinct s) (he : ValBound entry s) (hv : ValBound value s) :
    ReadyStep s (OneHot.addTo distinct entry value) PairsBound := by
  induction distinct generalizing s with
  | nil => exact .pure fun p m => by cases List.mem_singleton.mp m; exact ⟨hv, he⟩
  | cons pair rest ih =>
    obtain ⟨v, sum⟩ := pair
    have ⟨hv', hs⟩ := hd (v, sum) (by simp)
    have tail : PairsBound rest s := fun p m => hd p (.tail _ m)
    unfold OneHot.addTo
    split
    · apply (readyAdd _ _ hs he).bind; intro y _ _ z h
      exact .pure fun p m => (List.mem_cons.mp m).elim (fun e => e ▸ ⟨valBound_grow hv' z, h⟩)
        (fun m => (tail.grow z) p m)
    · apply (ih tail he hv).bind; intro ys _ _ z h
      exact .pure fun p m => (List.mem_cons.mp m).elim (fun e => e ▸ ⟨valBound_grow hv' z, valBound_grow hs z⟩)
        (h p)

/-- The selection by a one-hot keeps the builder ready and bounds the selected value. -/
theorem OneHot.select_ready {s : Builder} {o : OneHot} {values : List Val} (ho : OneHotBound o s)
    (hv : ListBound values s) : ReadyStep s (o.select values) ValBound := by
  unfold OneHot.select
  apply (guard_ready _ s).bind; intro _ _ _ z₀ _
  cases values with
  | nil => constructor; intro _ _ _ run; simp [Option.failure_eq_none] at run
  | cons first rest =>
    dsimp only
    split
    · exact .pure (valBound_grow (hv first (by simp)) z₀)
    · apply (StateStep.foldList _ _ _ PairsBound (fun _ h => by simp at h) ?_).bind
      · intro distinct _ _ z₁ hd
        apply StateStep.foldList _ _ _ ValBound (constant_bound _ _)
        rintro ⟨value, sum⟩ m acc _ z₂ hacc
        have ⟨hx, hy⟩ := hd _ (List.mem_filter.mp m).1
        apply (readyMul _ _ (valBound_grow hy z₂) (valBound_grow hx z₂)).bind; intro p _ _ z₃ hp
        exact readyAdd _ _ (valBound_grow hacc z₃) hp
      · rintro ⟨entry, value⟩ m ds _ z hd
        exact addTo_ready ds hd (valBound_grow (ho entry (List.of_mem_zip m).1) (z₀.trans z))
          (valBound_grow (hv value (List.of_mem_zip m).2) (z₀.trans z))

/-- The row count at a height that is data keeps the builder ready and bounds its bits. -/
theorem rowCountU_ready {s : Builder} (count : Val) (height : OneHot) (floor : Nat) (hc : ValBound count s)
    (hh : OneHotBound height s) : ReadyStep s (Universal.rowCount count height floor) ListBound := by
  unfold Universal.rowCount
  have each {b : Builder} (z : s.values.size ≤ b.values.size) (f : Nat → Val) (hf : ∀ h, ValBound (f h) b) :
      ReadyStep b (height.select ((List.range' height.low (height.high + 1 - height.low)).map f)) ValBound :=
    OneHot.select_ready (hh.grow z) fun v hv => by obtain ⟨h, _, rfl⟩ := List.mem_map.mp hv; exact hf h
  have constant (b : Builder) (f : Nat → E) : ∀ h, ValBound (Val.constant (f h)) b := fun _ => constant_bound _ _
  apply (value_ready count s).bind; intro value _ _ z₀ _
  apply (readyBooleans _ _).bind; intro bits _ _ z₁ hb
  apply (OneHot.mask_ready (hh.grow (by omega))).bind; intro below _ _ z₂ hm
  apply (StateStep.forList _ _ _ (fun _ _ => True) trivial ?_).bind
  · intro _ c _ z₃ _
    have hb' : ∀ h, ValBound bits[h]! c := fun h => valBound_grow (hb.get h) (by omega)
    apply (each (by omega) _ hb').bind; intro top _ _ z₄ ht
    apply (readyPack _ _ (fun v m => valBound_grow (hb v (List.mem_of_mem_take m)) (by omega))).bind
    intro packed _ _ z₅ hp
    apply (each (by omega) _ (fun h => by dsimp only; split <;> exact constant_bound _ _)).bind; intro e₁ _ _ z₆ h₁
    apply (readyMul _ _ (valBound_grow ht (by omega)) h₁).bind; intro m₁ _ _ z₇ hm₁
    apply (readyAdd _ _ (valBound_grow hp (by omega)) hm₁).bind; intro low _ _ z₈ hl
    apply (each (by omega) _ (constant _ _)).bind; intro e₂ _ _ z₉ h₂
    apply (readyMul _ _ (valBound_grow ht (by omega)) h₂).bind; intro m₂ _ _ z₁₀ hm₂
    apply (readyAdd _ _ (valBound_grow hl (by omega)) hm₂).bind; intro sum _ _ z₁₁ hs
    apply (readyAssertEq _ _ (valBound_grow hc (by omega)) hs).bind; intro _ _ _ z₁₂ _
    apply (readyMul _ _ (valBound_grow ht (by omega)) (valBound_grow hl (by omega))).bind; intro m₃ _ _ z₁₃ hm₃
    apply (readyAssertEq _ _ hm₃ (constant_bound _ _)).bind; intro _ _ _ z₁₄ _
    apply (each (by omega) _ (constant _ _)).bind; intro above d _ z₁₅ ha
    have last : ReadyStep d (pure bits) ListBound := .pure fun v m => valBound_grow (hb v m) (by omega)
    split
    · apply (each (by omega) _ (fun h => by
        split
        · exact valBound_grow (hb.get _) (by omega)
        · exact constant_bound _ _)).bind
      intro next _ _ z₁₆ hn
      apply (readyPack _ _ (fun v m => valBound_grow (hb v (List.mem_of_mem_take m)) (by omega))).bind
      intro p₂ _ _ z₁₇ hp₂
      apply (each (by omega) _ (fun h => by dsimp only; split <;> exact constant_bound _ _)).bind
      intro e₃ _ _ z₁₈ h₃
      apply (readyMul _ _ (valBound_grow ht (by omega)) h₃).bind; intro m₄ _ _ z₁₉ hm₄
      apply (readyAdd _ _ (valBound_grow hp₂ (by omega)) hm₄).bind; intro below₁ _ _ z₂₀ hb₁
      apply (each (by omega) _ (fun h => by dsimp only; split <;> exact constant_bound _ _)).bind
      intro e₄ _ _ z₂₁ h₄
      apply (readyMul _ _ (valBound_grow hn (by omega)) h₄).bind; intro m₅ _ _ z₂₂ hm₅
      apply (readyAdd _ _ (valBound_grow hb₁ (by omega)) hm₅).bind; intro below₂ _ _ z₂₃ hb₂
      apply (readyAdd _ _ (valBound_grow ht (by omega)) (valBound_grow hn (by omega))).bind
      intro tn _ _ z₂₄ htn
      apply (readyAssertEqIf _ _ _ (valBound_grow ha (by omega)) htn (constant_bound _ _)).bind
      intro _ _ _ z₂₅ _
      apply (value_ready _ _).bind; intro _ _ _ z₂₆ _
      apply (valFree_ready _ _).bind; intro inv _ _ z₂₇ hi
      apply (readyMul _ _ (valBound_grow hb₂ (by omega)) hi).bind; intro m₆ _ _ z₂₈ hm₆
      apply (readyAssertEqIf _ _ _ (valBound_grow ha (by omega)) hm₆ (valBound_grow hn (by omega))).bind
      intro _ _ _ z₂₉ _
      exact .pure fun v m => valBound_grow (hb v m) (by omega)
    · exact last
  · rintro ⟨bit, entry⟩ m _ c z _
    apply (readyAdd _ _ (constant_bound _ _) (valBound_grow (hm entry (List.of_mem_zip m).2) z)).bind
    intro sel _ _ z' hsel
    apply (readyAssertEqIf _ _ _ hsel (valBound_grow (hb bit (List.mem_of_mem_drop (List.of_mem_zip m).1))
      (by omega)) (constant_bound _ _)).bind
    intro _ _ _ _ _; exact .pure trivial

/-- The search of the class of the announced sizes keeps the builder ready. -/
theorem Range.find_ready (r : Universal.Range) (announced : List Val) (bytecode : List K) (s : Builder) :
    ReadyStep s (r.find announced bytecode) (fun _ _ => True) := by
  unfold Universal.Range.find
  apply (StateStep.mapList _ (P := fun _ _ => True) (fun h _ => h) (fun v _ b _ => value_ready v b)).bind
  intro _ _ _ _ _
  split <;> exact .pure trivial

/-- A rejection keeps the builder and the sponge. -/
theorem reject_ready (s t) : ReadyWalk s t Transcript.reject (fun _ _ => True) := by
  constructor; intro _ _ _ hs ht run
  cases run; exact ⟨hs, le_rfl, ht, trivial⟩

end VerifierCircuit.Proof
