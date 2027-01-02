module

public import VerifierCircuit.Proof.FinishRecording

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A successful builder step preserves a state predicate and bounds its returned value. -/
structure StateStep (I : Builder → Prop) {α : Type} (s : Builder) (f : Build α) (post : α → Builder → Prop) : Prop where
  run : ∀ {x t}, I s → f.run s = some (x,t) →
    I t ∧ s.values.size ≤ t.values.size ∧ post x t

theorem StateStep.pure {I : Builder → Prop} {α : Type} {s : Builder} {x : α} {P : α → Builder → Prop} (h : P x s) :
    StateStep I s (pure x) P := ⟨fun hs r => by cases r; exact ⟨hs,le_rfl,h⟩⟩

theorem StateStep.bind {I : Builder → Prop} {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (first : StateStep I s f P)
    (next : ∀ x t, I t → s.values.size ≤ t.values.size → P x t → StateStep I t (g x) Q) :
    StateStep I s (f >>= g) Q := by
  constructor; intro y u hs run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨v,t⟩,ra,rb⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ht,sz,h⟩ := first.run hs ra
  obtain ⟨hu,tu,r⟩ := (next v t ht sz h).run ht rb
  exact ⟨hu,sz.trans tu,r⟩

theorem StateStep.mapList {I : Builder → Prop} {α β : Type} (xs : List α) {s : Builder} {f : α → Build β}
    {P : β → Builder → Prop}
    (grow : ∀ {b c : Builder} {v}, P v b → b.values.size ≤ c.values.size → P v c)
    (each : ∀ a ∈ xs, ∀ t : Builder, s.values.size ≤ t.values.size → StateStep I t (f a) P) :
    StateStep I s (xs.mapM f) (fun vs b => ∀ v ∈ vs, P v b) := by
  induction xs generalizing s with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (each x (by simp) s le_rfl).bind; intro y b _ sb hy
    apply (ih (fun a h c bc => each a (.tail _ h) c (sb.trans bc))).bind; intro ys c _ bc hys
    exact .pure (fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ grow hy bc) (hys v))

theorem StateStep.mapVector {I : Builder → Prop} {α β : Type} {n : Nat} (xs : Vector α n) {s : Builder}
    {f : α → Build β} {P : β → Builder → Prop}
    (grow : ∀ {b c : Builder} {v}, P v b → b.values.size ≤ c.values.size → P v c)
    (each : ∀ a ∈ xs.toList, ∀ t : Builder, s.values.size ≤ t.values.size → StateStep I t (f a) P) :
    StateStep I s (xs.mapM f) (fun vs b => ∀ v ∈ vs.toList, P v b) := by
  constructor; intro ys b hs run
  have map : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  apply (StateStep.mapList xs.toList (P := P) (f := f) grow each).run (x := ys.toList) (t := b) hs
  rw [← map]; simp only [StateT.run_map,run]; rfl

/-- The finisher instance requires every raw slot in the accumulated circuit to be allocated. -/
abbrev ReadyStep {α : Type} (s : Builder) (f : Build α) (post : α → Builder → Prop) :=
  StateStep FinishReady s f post

theorem readyConstant (v : UInt64) (s : Builder) :
    ReadyStep s (Word.constant v) (fun w b => w < b.values.size) :=
  ⟨fun hs r => ⟨(constant_ready hs r).1,(growthInvariant.constant r).size,(constant_ready hs r).2⟩⟩

theorem readyGate {s : Builder} {a b c : Ext} (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) :
    ReadyStep s (gate a b c) Bounded := by
  constructor; intro out t hs run
  obtain ⟨good,range⟩ := gate_ready hs ha hb hc run
  obtain ⟨_,_,r,_,g,_⟩ := gate_replay hs.allocated a b c ha hb hc
  rw [run] at r; cases r
  exact ⟨good,g.size,range⟩

theorem readyKeccak {s : Builder} {input : Lanes} (hi : Bounded input s) : ReadyStep s (keccak_f input) Bounded := by
  constructor; intro out t hs run
  obtain ⟨good,range⟩ := keccak_ready hs hi run
  obtain ⟨_,_,r,_,g,_⟩ := keccak_replay hs.allocated input hi
  rw [run] at r; cases r
  exact ⟨good,g.size,range⟩

theorem StateStep.of_ready {I : Builder → Prop} {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
    (h : I s → StateStep I s f P) : StateStep I s f P := ⟨fun hs r => (h hs).run hs r⟩

/-- Builder preservation rules used by the bounded Merkle absorption loop. -/
class HashInputSteps (I : Builder → Prop) : Prop where
  allocated {s} : I s → Allocated s
  constant (v : UInt64) (s : Builder) : StateStep I s (Word.constant v) (fun w b => w < b.values.size)
  gate {s : Builder} {a b c : Ext} : Bounded a s → Bounded b s → Bounded c s →
    StateStep I s (Spec.VerifierCircuit.gate a b c) Bounded
  permutation {s : Builder} {a : Lanes} : Bounded a s → StateStep I s (keccak_f a) Bounded

instance : HashInputSteps FinishReady where
  allocated := FinishReady.allocated
  constant := readyConstant
  gate := readyGate
  permutation := readyKeccak

/-- Materializing limbs uses only bounded gates and cache allocations. -/
theorem HashInputSteps.limbs {I : Builder → Prop} [HashInputSteps I] {s : Builder} (v : Val) (hv : ValBound v s) :
    StateStep I s v.limbs Bounded := by
  cases v with | mk cells k =>
    cases cells with
    | none =>
      exact StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h z => h.trans_le z)
        (fun a _ t _ => HashInputSteps.constant a t)
    | some x =>
      have hx := hv x rfl
      by_cases zero : k = 0
      · simpa only [Val.limbs,zero,ite_true] using (StateStep.pure hx)
      · simp only [Val.limbs,zero,ite_false]
        apply (StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h z => h.trans_le z)
          (fun a _ t _ => HashInputSteps.constant (I := I) a t)).bind
        intro d t ht sz hd
        exact HashInputSteps.gate (fun i h => (hx i h).trans_le sz) (base_bounds (HashInputSteps.allocated ht)).1 hd

theorem readyLimbs {s : Builder} (v : Val) (hv : ValBound v s) : ReadyStep s v.limbs Bounded :=
  HashInputSteps.limbs v hv

end VerifierCircuit.Proof
