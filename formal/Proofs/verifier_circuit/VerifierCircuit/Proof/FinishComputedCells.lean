module

import VerifierCircuit.Proof.FinishPermutation
import VerifierCircuit.Proof.ComposePinsAssert
public import VerifierCircuit.Proof.FinishDescriptorClasses

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- Arithmetic cells are either among the named inputs, defined by a gate, or in a class with a permanent address. -/
def ComputedWord (P : Word → Prop) (b : Builder) (w : Word) : Prop :=
  P w ∨ (∃ g ∈ b.circuit.gates, w ∈ g.d.toList) ∨ CoveredWord b w ∨ CoveredClass b w

def ComputedVal (P : Word → Prop) (b : Builder) (v : Val) : Prop :=
  ∀ x, v.cells = some x → ∀ w ∈ x.toList, ComputedWord P b w

theorem ComputedWord.grow {P s t w} (a : ComputedWord P s w) (hs : ForestReady s) (g : RecordingGrowth s t) :
    ComputedWord P t w :=
  a.imp_right (fun h => h.elim (fun ⟨k,hk,m⟩ => .inl ⟨k,g.gates k hk,m⟩)
      (fun c => .inr (c.imp g.covered (fun cv => cv.grow hs g))))

theorem ComputedVal.grow {P s t v} (a : ComputedVal P s v) (hs : ForestReady s) (g : RecordingGrowth s t) :
    ComputedVal P t v := fun x hx w hw => (a x hx w hw).grow hs g

theorem ComputedWord.gate {P s t x y z d} (re : (gate x y z).run s = some (d,t)) {w} (m : w ∈ d.toList) :
    ComputedWord P t w := .inr (.inl ⟨_,emitted_raw_gate re,m⟩)

theorem ComputedWord.cached {P : Word → Prop} {s : Builder} {w : Word} {k : UInt64} (_hs : ForestReady s)
    (h : s.constants[k]? = some w) : ComputedWord P s w := by
  exact .inr (.inr (.inl (.inr ⟨k,h⟩)))

theorem ComputedVal.none {P b v} (h : v.cells = none) : ComputedVal P b v := fun _ e => by simp [h] at e

theorem ComputedVal.fromLimbs {P b x} (hx : ∀ w ∈ x.toList, ComputedWord P b w) : ComputedVal P b (.fromLimbs x) :=
  fun y h => by cases h; exact hx

theorem computed_limbs {P s t v x} (hs : ForestReady s) (hv : ComputedVal P s v)
    (re : v.limbs.run s = some (x,t)) : ∀ w ∈ x.toList, ComputedWord P t w := by
  obtain ⟨vc,k⟩ := v
  cases vc with
  | none =>
    have ht := ((show KeepsPorts _ from keepPorts_limbs _).eq re).forest hs
    intro w m
    obtain ⟨n,h⟩ := (cache_vector _ re).2 _ m
    exact ComputedWord.cached ht h
  | some y =>
    by_cases z : k = 0
    · simp [Val.limbs,z] at re; obtain ⟨rfl,rfl⟩ := re; exact hv _ rfl
    · simp only [Val.limbs,z,↓reduceIte] at re
      obtain ⟨⟨c,u⟩,_,hg⟩ := Option.bind_eq_some_iff.mp re
      exact fun _ h => ComputedWord.gate hg h

theorem computed_add_cells {P} {s t : Builder} {a b v : Val} {x y : Ext} (ha : a.cells = some x) (hb : b.cells = some y)
    (re : (a.add b).run s = some (v,t)) : ComputedVal P t v := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b
  cases ha; cases hb
  unfold Val.add at re
  by_cases e : x = y
  · subst e; simp at re; obtain ⟨rfl,rfl⟩ := re; exact ComputedVal.none rfl
  · simp [e] at re
    obtain ⟨d,hd,rfl⟩ := re
    intro z hz; cases hz
    exact fun w m => ComputedWord.gate hd m

theorem computed_add {P s t a b v} (ha : ComputedVal P s a) (hb : ComputedVal P s b)
    (re : (a.add b).run s = some (v,t)) : ComputedVal P t v := by
  cases hx : a.cells with
  | none => obtain ⟨rfl,rfl⟩ := Pins.add_none_left re hx; exact hb
  | some x =>
    cases hy : b.cells with
    | none => obtain ⟨rfl,rfl⟩ := Pins.add_none_right re hy; exact ha
    | some y => exact computed_add_cells hx hy re

private theorem gateVal {P s t x y z v} (re : (Val.fromLimbs <$> gate x y z).run s = some (v,t)) :
    ComputedVal P t v := by
  cases h : (gate x y z).run s with
  | none => simp [h] at re
  | some pair =>
    obtain ⟨d,b⟩ := pair
    simp [h] at re; obtain ⟨rfl,rfl⟩ := re
    exact .fromLimbs (fun _ m => ComputedWord.gate h m)

theorem computed_mul_cells {P} {s t : Builder} {a b v : Val} {x y : Ext} (ha : a.cells = some x) (hb : b.cells = some y)
    (re : (a.mul b).run s = some (v,t)) : ComputedVal P t v := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b; cases ha; cases hb
  simp only [Val.mul] at re
  split at re
  · exact gateVal re
  split at re
  · exact gateVal re
  obtain ⟨⟨xd,u⟩,_,rest⟩ := Option.bind_eq_some_iff.mp re
  by_cases h3 : l = 1
  · simp only [h3,↓reduceIte] at rest; exact gateVal rest
  · simp only [h3,↓reduceIte] at rest
    obtain ⟨⟨yd,e⟩,_,hg⟩ := Option.bind_eq_some_iff.mp rest
    exact gateVal hg

private theorem scaleVal {P s t x k l v} (h : l = 1 → ∀ w ∈ x.toList, ComputedWord P s w)
    (re : (Val.scale x k l).run s = some (v,t)) : ComputedVal P t v := by
  unfold Val.scale at re
  split at re
  · cases re; exact ComputedVal.none rfl
  split at re
  next e => cases re; intro y hy; cases hy; exact h e
  obtain ⟨⟨c,u⟩,_,rest⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨d,b⟩,hg,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  intro y hy; cases hy
  exact fun _ m => ComputedWord.gate hg m

theorem computed_mul {P s t a b v} (ha : ComputedVal P s a) (hb : ComputedVal P s b)
    (re : (a.mul b).run s = some (v,t)) : ComputedVal P t v := by
  cases hx : a.cells with
  | none =>
    rcases Pins.mul_none_left re hx with ⟨_,rfl,rfl⟩ | ⟨y,hy,r⟩
    · exact .none rfl
    · exact scaleVal (fun _ => hb _ hy) r
  | some x =>
    cases hy : b.cells with
    | none =>
      rcases Pins.mul_none_right re hy with ⟨_,rfl,rfl⟩ | ⟨z,hz,r⟩
      · exact .none rfl
      · exact scaleVal (fun _ => ha _ hz) r
    | some y => exact computed_mul_cells hx hy re

/-- An unshifted right factor prevents a product from inheriting cells from the left factor alone. -/
theorem computed_mul_right {P} {s t : Builder} {a b v : Val} (zero : b.offset = 0) (hb : ComputedVal P s b)
    (re : (a.mul b).run s = some (v,t)) : ComputedVal P t v := by
  cases hx : a.cells with
  | none =>
    rcases Pins.mul_none_left re hx with ⟨_,rfl,rfl⟩ | ⟨y,hy,r⟩
    · exact .none rfl
    · exact scaleVal (fun _ => hb _ hy) r
  | some x =>
    cases hy : b.cells with
    | none =>
      rcases Pins.mul_none_right re hy with ⟨_,rfl,rfl⟩ | ⟨z,hz,r⟩
      · exact .none rfl
      · exact scaleVal (fun h => False.elim (zero_ne_one (zero.symm.trans h))) r
    | some y => exact computed_mul_cells hx hy re

end VerifierCircuit.Proof
