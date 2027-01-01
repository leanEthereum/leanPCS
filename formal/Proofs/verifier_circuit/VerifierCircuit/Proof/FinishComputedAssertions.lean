module

public import VerifierCircuit.Proof.FinishComputedCells
import VerifierCircuit.Proof.ComposePinsAssert
import VerifierCircuit.Proof.FinishBooleanClasses

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- Preservation restricted to raw input words, which cannot be destinations of arithmetic gates. -/
def InputClassesKept (s t : Builder) : Prop :=
  ∀ j, SourceWord s j → DescriptorClass s j → DescriptorClass t j

theorem InputClassesKept.trans {s b t} (a : InputClassesKept s b) (g : RecordingGrowth s b)
    (b' : InputClassesKept b t) :
    InputClassesKept s t := fun j src h => b' j (g.sourceWord src) (a j src h)

private theorem computedSource {b j} (src : SourceWord b j) (bound : j < b.parent.size)
    (h : ComputedWord (fun _ => False) b j) : CoveredClass b j := by
  rcases h with h | ⟨g,hg,m⟩ | cv | cv
  · exact h.elim
  · exact (src.source g hg m).elim
  · exact ⟨bound,j,bound,cv,rfl⟩
  · exact cv

private theorem computedJoins (xs : List (Word × Word)) {s t} (hs : ForestReady s)
    (sides : ∀ p ∈ xs, ComputedWord (fun _ => False) s p.1 ∧ ComputedWord (fun _ => False) s p.2)
    (re : (joins xs).run s = some ((),t)) : InputClassesKept s t := by
  have grow : RecordingGrowth s t := (show KeepsPorts (joins xs) from by
    unfold joins; change PortsKept (m := Build) _
    apply PortActions.bind (keepPorts_for xs () ?_) (fun _ => PortActions.pure _)
    rintro ⟨x,y⟩ _; exact PortActions.bind (show KeepsPorts _ from KeepsPorts.join x y)
      (fun _ => PortActions.pure _)).eq re
  intro j src desc
  by_cases covered : CoveredClass s j
  · exact .inr (covered.grow hs grow)
  obtain al := desc.resolve_right covered
  left
  apply avoidJoins xs al _ re
  intro p m
  have exclude (w : Word) (cw : ComputedWord (fun _ => False) s w) : w ≠ j :=
    fun e => covered (computedSource src al.bound (e ▸ cw))
  exact ⟨exclude _ (sides p m).1,exclude _ (sides p m).2⟩

/-- Comparing two computed values can touch a raw input class only if it already has a permanent address. -/
theorem computed_assertion {s t a b} (hs : ForestReady s)
    (ha : ComputedVal (fun _ => False) s a) (hb : ComputedVal (fun _ => False) s b)
    (re : (a.assertEq b).run s = some ((),t)) : InputClassesKept s t := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b
  cases bc with
  | none => exact fun j _ h => assertConstant_descriptor h hs _ l re
  | some y =>
    cases ac with
    | none =>
      have swap : (Val.constant k).assertEq ⟨some y,l⟩ = (Val.mk (some y) l).assertEq (.constant k) := by
        simp [Val.assertEq,Val.constant,add_comm]
      exact fun j _ h => assertConstant_descriptor h hs _ k (swap ▸ re)
    | some x =>
      change ((Val.mk (some y) (k+l)).limbs.run s).bind _ = _ at re
      obtain ⟨⟨rhs,u⟩,hl,tail⟩ := Option.bind_eq_some_iff.mp re
      have g := (show KeepsPorts _ from keepPorts_limbs _).eq hl
      have q := Pins.Val.limbs_quiet _ hl hs.allocated.size
      have right := computed_limbs (v := ⟨some y,k+l⟩) hs (fun _ h => hb _ h) hl
      have endStep := computedJoins (x.toList.zip rhs.toList) (g.forest hs)
        (fun p m => ⟨(ha x rfl p.1 (List.of_mem_zip m).1).grow hs g,right p.2 (List.of_mem_zip m).2⟩) tail
      exact fun j src h => endStep j (g.sourceWord src) (h.quiet hs g q)

/-- The final base-field reconstruction of a packed word uses either no cells or the output of a gate. -/
theorem computed_pack {P : Word → Prop} {s t bits start v} (re : (pack bits start).run s = some (v,t)) :
    ComputedVal P t v := by
  unfold pack at re
  obtain ⟨⟨_,_⟩,_,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨_,_⟩,_,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨ws,_⟩,_,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨_,_⟩,_,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨lo,_⟩,_,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨m,b⟩,scale,done⟩ := Option.bind_eq_some_iff.mp re
  rcases Pins.mul_none_right scale rfl with ⟨absurd,_⟩ | ⟨x,_,scale⟩
  · cases absurd
  have h0 : ofK (K.ofBits (2 ^ 2)) ≠ 0 := by decide
  have h1 : ofK (K.ofBits (2 ^ 2)) ≠ 1 := by decide
  change (Val.scale x 0 (ofK (K.ofBits (2 ^ 2)))).run _ = some (m,b) at scale
  simp only [Val.scale,h0,h1,↓reduceIte] at scale
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp scale
  obtain ⟨⟨d,c⟩,gate,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  change (lo.add ⟨some d,_⟩).run _ = some (v,t) at done
  cases hl : lo.cells with
  | some x => exact computed_add_cells hl rfl done
  | none =>
    obtain ⟨rfl,rfl⟩ := Pins.add_none_left done hl
    intro y hy; cases hy; exact fun _ m => ComputedWord.gate gate m

/-- Decomposing a computed word into bits leaves all stored input classes usable. -/
theorem computed_bits {s t w start bs} (hs : ForestReady s) (hw : ComputedWord (fun _ => False) s w)
    (re : (bits w start).run s = some (bs,t)) : InputClassesKept s t := by
  unfold bits at re
  obtain ⟨⟨z,u⟩,read,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨vs,b⟩,boolean,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨v,c⟩,packRun,re⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨⟨_,e⟩,check,last⟩ := Option.bind_eq_some_iff.mp re
  cases last
  change (Word.value w).run s = some (z,u) at read
  have g₁ : RecordingGrowth s u := by
    cases h : s.values[w]? <;> simp [Word.value,h] at read
    obtain ⟨_,rfl⟩ := read; exact growthInvariant.refl _
  have hu := g₁.forest hs
  have g₂ := (booleans_ports _).eq boolean
  have hb := g₂.forest hu
  have g₃ := (show KeepsPorts _ from pack_ports _ _).eq packRun
  have g := growthInvariant.trans g₁ (growthInvariant.trans g₂ g₃)
  have hc := g₃.forest hb
  have safe : ComputedVal (fun _ => False) c (Val.ofWord w) := by
    apply ComputedVal.fromLimbs
    intro j m
    change j ∈ [w,0,0] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
    exact m.elim (fun eq => eq ▸ hw.grow hs g) (fun eq => eq ▸ ComputedWord.cached hc hc.zero)
  have endStep := computed_assertion hc (computed_pack packRun) safe check
  intro j src desc
  have d₁ := desc.quiet hs g₁ (Pins.Word.value_quiet _ read hs.allocated.size)
  have d₂ := boolean_classes _ hu boolean j d₁
  exact endStep j (g.sourceWord src) (d₂.quiet hb g₃ (Pins.pack_quiet _ _ packRun hb.allocated.size))

end VerifierCircuit.Proof
