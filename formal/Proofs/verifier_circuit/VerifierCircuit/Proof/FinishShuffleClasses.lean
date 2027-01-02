module

public import VerifierCircuit.Proof.FinishClassActions
import VerifierCircuit.Proof.FinishDescriptorClasses
import VerifierCircuit.Proof.FinishShuffleDestinations

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

private theorem leftJoins (ps : List (Word × Word)) {s t : Builder} (hs : ForestReady s)
    (hits : ∀ p ∈ ps, CoveredClass s p.1) (run : (joins ps).run s = some ((),t)) : ClassesKept s t := by
  induction ps generalizing s with
  | nil => cases run; exact fun _ => id
  | cons p ps ih =>
    have form : joins (p::ps) = (join p.1 p.2 >>= fun _ => joins ps) := by cases p; simp [joins]
    rw [form,StateT.run_bind] at run
    obtain ⟨⟨⟨⟩,b⟩,one,tail⟩ := Option.bind_eq_some_iff.mp run
    have g : RecordingGrowth s b := growthInvariant.join one
    have keep := ih (g.forest hs) (fun x h => (hits x (.tail _ h)).grow hs g) tail
    have swap : join p.2 p.1 = join p.1 p.2 := by simp [join,Nat.max_comm,Nat.min_comm]
    exact fun j h => keep j (h.joinCovered hs (hits p (by simp)) (swap ▸ one))

/-- An assertion on a covered left-hand word vector preserves data classes for every right-hand expression. -/
theorem covered_assertion_classes {s t : Builder} (hs : ForestReady s) (x : Ext) (v : Val)
    (hx : ∀ j ∈ x.toList, CoveredClass s j)
    (run : ((Val.fromLimbs x).assertEq v).run s = some ((),t)) : ClassesKept s t := by
  rcases v with ⟨cells,k⟩
  cases cells with
  | none => exact fun _ a => assertConstant_descriptor a hs _ k run
  | some y =>
    change ((Val.mk (some y) (0+k)).limbs.run s).bind _ = _ at run
    obtain ⟨⟨rhs,b⟩,limbs,last⟩ := Option.bind_eq_some_iff.mp run
    have g : RecordingGrowth s b := (show KeepsPorts _ from keepPorts_limbs _).eq limbs
    have kept := leftJoins (x.toList.zip rhs.toList) (g.forest hs)
      (fun p mem => (hx _ (List.of_mem_zip mem).1).grow hs g) last
    exact fun j a => kept j (a.quiet hs g (Pins.Val.limbs_quiet _ limbs hs.allocated.size))

/-- Every output value of a shuffle is an unshifted vector whose words have permanent addresses. -/
theorem shuffled_values_covered {s t : Builder} {src : List (Val × Val)} {dest : List Nat} {out}
    (hs : ForestReady s) (run : (shuffle src dest).run s = some (out,t)) :
    ∀ z ∈ out, ∃ a b : Ext, z = (Val.fromLimbs a,Val.fromLimbs b) ∧
      ∀ j ∈ a.toList ++ b.toList, CoveredClass t j := by
  have ht := ((show KeepsPorts _ from shuffle_ports src dest).eq run).forest hs
  let values := shuffleHints src dest (s.values[·]!)
  change ((values.mapM freeRecord).run s).bind _ = _ at run
  obtain ⟨⟨dst,u⟩,fresh,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨rs,rfl,range⟩ := fresh_records values fresh
  simp only [recordShuffle,bind_assoc] at tail
  change ((src.mapM materialize).run u).bind _ = _ at tail
  obtain ⟨⟨input,v⟩,inputs,last⟩ := Option.bind_eq_some_iff.mp tail
  change (((rs.map recordValues).mapM materialize).run v).bind _ = _ at last
  rw [materialize_fresh] at last
  cases last
  have sz := materialize_size inputs
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  refine ⟨r.1,r.2,rfl,?_⟩
  intro j slot
  have bound : j < v.values.size := (List.mem_append.mp slot).elim
    (fun h => ((range r hr).1 j h).trans_le sz) (fun h => ((range r hr).2 j h).trans_le sz)
  have parent : j < v.parent.size := ht.allocated.size ▸ bound
  refine ⟨parent,j,parent,.inl ?_,rfl⟩
  simp only [externalSlots,Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_singleton,
    List.mem_append]
  exact .inl (.inr (.inr (.inr (List.mem_flatMap.mpr ⟨r,hr,slot⟩))))

end VerifierCircuit.Proof
