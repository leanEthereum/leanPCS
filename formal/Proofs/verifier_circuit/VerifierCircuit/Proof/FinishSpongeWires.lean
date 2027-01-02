module

public import VerifierCircuit.Proof.FinishPermutation
public import Spec.VerifierCircuit.Transcript
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def absorbGroup (p : Val × UInt64) : Build (List Word) := do
  let limbs ← p.1.limbs
  let tag ← Word.constant p.2
  return limbs.toList ++ [tag]

private theorem group_inputs {v : Val} {tag : UInt64} {s t : Builder} {g : List Word}
    (done : (absorbGroup (v,tag)).run s = some (g,t)) :
    g.length = 4 ∧ ∀ d, v = Val.fromLimbs d → ∀ i ∈ d.toList, i ∈ g := by
  simp only [absorbGroup,StateT.run_bind] at done
  obtain ⟨⟨ds,b⟩,limbs,next⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨k,u⟩,_,last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  refine ⟨by simp,?_⟩
  intro d eq
  subst v
  have h : d = ds ∧ s = b := by simpa [Val.limbs,Val.fromLimbs] using limbs
  obtain ⟨rfl,_⟩ := h
  exact fun _ hi => List.mem_append_left _ hi

private theorem pending_groups (xs : List (Val × UInt64)) {s t : Builder} {gs : List (List Word)}
    (done : (xs.mapM absorbGroup).run s = some (gs,t)) :
    gs.flatten.length = 4 * xs.length ∧
      ∀ d tag, (Val.fromLimbs d,tag) ∈ xs → ∀ i ∈ d.toList, i ∈ gs.flatten := by
  induction xs generalizing s gs with
  | nil => cases done; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    change (((absorbGroup x).run s).bind _) = _ at done
    obtain ⟨⟨g,b⟩,step,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨tail,u⟩,rest,last⟩ := Option.bind_eq_some_iff.mp next
    cases last
    obtain ⟨v,k⟩ := x
    obtain ⟨len,group⟩ := group_inputs step
    obtain ⟨size,inside⟩ := ih rest
    refine ⟨by simp [len,size]; omega,?_⟩
    intro d k' entry i hi
    rcases List.mem_cons.mp entry with eq | later
    · cases eq; exact List.mem_append_left _ (group d rfl i hi)
    · exact List.mem_append_right _ (inside d k' later i hi)

/-- Duplexing gives every recorded limb of a pending scalar or digest a surviving wire. -/
theorem duplex_pending_covered {s t : Builder} {sp out : Sponge} (rate : sp.pending.length ≤ 4)
    (run : sp.duplex.run s = some (out,t)) :
    (∀ d tag, (Val.fromLimbs d,tag) ∈ sp.pending → ∀ i ∈ d.toList, CoveredWord t i) ∧
      ∀ i ∈ out.state.toList, CoveredWord t i := by
  change ((do let gs ← sp.pending.mapM absorbGroup
              let state ← keccak_f (Sponge.duplexLanes 0 sp.state gs.flatten)
              pure {sp with state, pending := []} : Build Sponge).run s) = _ at run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨gs,b⟩,groups,next⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨state,u⟩,perm,last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  have all := keccak_covered perm
  obtain ⟨len,inside⟩ := pending_groups sp.pending groups
  refine ⟨?_,fun i hi => all i (List.mem_append_right _ hi)⟩
  intro d tag slot i hi
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (inside d tag slot i hi)
  have bound := (List.getElem?_eq_some_iff.mp hk).1
  have small : k < 16 := by omega
  let j : Fin 25 := ⟨k,by omega⟩
  let lanes := Sponge.duplexLanes 0 sp.state gs.flatten
  have eq : lanes[j] = i := by simp [lanes,Sponge.duplexLanes,j,small,List.getD_eq_getElem?_getD,hk]
  exact all i (List.mem_append_left _ (eq ▸ (show lanes[j] ∈ lanes.toList by simp)))

end VerifierCircuit.Proof
