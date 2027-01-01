module

public import VerifierCircuit.Proof.FinishCopiedBounds

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- On a recorded allocation, erased pin consistency is exactly injectivity of the copy
    representatives restricted to cached words in erased classes. -/
theorem erasedPins_iff_separate_cached_words {b : Builder} (forest : ForestReady b) :
    ErasedPinsConsistent b ↔ ∀ (k v : UInt64) (i j : Word),
      b.constants[k]? = some i → b.constants[v]? = some j → root b.parent i = root b.parent j →
      (uses (prepare b).body b.values.size)[root b.parent i]! = 0 → i = j := by
  have bound := fun k i h => forest.allocated.size ▸ (forest.allocated.pin k i h).1
  constructor
  · rintro ⟨w,coherent⟩ k v i j pi pj same dead
    have left := (class_pin_iff b forest.downward bound _ k).mpr ⟨i,pi,rfl⟩
    have right := (class_pin_iff b forest.downward bound _ v).mpr ⟨j,pj,same.symm⟩
    have eq : k = v := (coherent (root b.parent i,k) left dead).symm.trans (coherent (root b.parent i,v) right dead)
    exact Option.some.inj (pi.symm.trans (eq.symm ▸ pj))
  · intro separate
    let ps := (prepare b).pins
    refine ⟨fun r => ((pinTable ps)[r]?).getD 0,?_⟩
    rintro ⟨r,k⟩ hit dead
    obtain ⟨i,pi,hri⟩ := (class_pin_iff b forest.downward bound r k).mp hit
    have agree : ∀ kv ∈ ps, kv.1 = r → kv.2 = k := by
      rintro ⟨r',v⟩ mem rfl
      obtain ⟨j,pj,hrj⟩ := (class_pin_iff b forest.downward bound _ v).mp mem
      have eq := separate k v i j pi pj (hri.trans hrj.symm) (hri.symm ▸ dead)
      subst j
      exact (forest.allocated.pin v i pj).2.symm.trans (forest.allocated.pin k i pi).2
    have present : ps.any (fun kv => kv.1 == r) := List.any_eq_true.mpr ⟨(r,k),hit,by simp⟩
    change ((pinTable ps)[r]?).getD 0 = k
    simp only [pinTable,fold_pins ps _ r k agree,ite_eq_left present,Option.getD_some]

end VerifierCircuit.Proof
