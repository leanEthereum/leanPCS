module

public import VerifierCircuit.Proof.Builder
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem vectorFirst (out : E) {s b : Builder} {d : Ext} (raw : ((words out).mapM Word.free).run s=some (d,b)) :
    d[0]=s.values.size := by
  have eq : Array.toList <$> (Vector.toArray <$> (words out).mapM Word.free)=(words out).toList.mapM Word.free := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have list : ((words out).toList.mapM Word.free).run s=some (d.toList,b) := by
    rw [← eq]; simp only [StateT.run_map,raw]; rfl
  change (([out.c0.lane,out.c1.lane,out.c2.lane].mapM Word.free).run s)=_ at list
  simp only [List.mapM_cons,List.mapM_nil,pure_bind,bind_assoc] at list
  change some (s.values.size :: _, _) = some (d.toList,b) at list
  have head := congrArg (fun p : List Word × Builder => p.1[0]!) (Option.some.inj list)
  have valid : 0<d.toList.length := by simp
  simpa only [getElem!_pos d.toList 0 valid,List.getElem!_cons_zero,Vector.getElem_toList] using head.symm

/-- The first limb of a gate is the next free word on both allocation paths. -/
theorem gate_first {s b : Builder} {x y z d : Ext} (raw : (gate x y z).run s=some (d,b)) :
    d[0]=s.values.size := by
  simp only [gate,StateT.run_bind,StateT.run_get,pure_bind] at raw
  split at raw
  · cases raw; rfl
  · obtain ⟨⟨out,c⟩,read,rest⟩ := Option.bind_eq_some_iff.mp raw
    cases rest
    exact vectorFirst _ read

end VerifierCircuit.Proof
