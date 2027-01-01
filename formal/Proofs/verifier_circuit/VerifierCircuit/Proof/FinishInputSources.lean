module

public import VerifierCircuit.Proof.FinishRecorderResult
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Recorder
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] growthInvariant

/-- A nonzero raw input cell that no gate defines. -/
structure SourceWord (b : Builder) (j : Word) : Prop where
  bound : j < b.values.size
  nonzero : j ≠ 0
  source : ∀ g ∈ b.circuit.gates, j ∉ g.d.toList

theorem RecordingGrowth.sourceWord {s t : Builder} (grow : RecordingGrowth s t) {j : Word}
    (src : SourceWord s j) : SourceWord t j :=
  ⟨src.bound.trans_le grow.size,src.nonzero,fun g hg hj =>
    src.source g (grow.olderGate g hg j hj src.bound src.nonzero) hj⟩

theorem free_source_word {s t : Builder} (forest : ForestReady s) {v j}
    (run : (Word.free v).run s = some (j,t)) : SourceWord t j := by
  cases run
  refine ⟨by simp,Nat.ne_of_gt (Nat.zero_lt_of_lt forest.allocated.base),?_⟩
  intro g hg hj
  have hit : s.values.size ∈ rawOutputs s.circuit := by
    simp only [rawOutputs,List.mem_append]
    exact .inl (.inl (List.mem_flatMap.mpr ⟨g,Array.mem_toList_iff.mpr hg,hj⟩))
  exact (Nat.lt_irrefl _) (forest.outputBound _ hit)

private theorem list_sources (vs : List UInt64) {s t : Builder} {ws : List Word} (forest : ForestReady s)
    (run : (vs.mapM Word.free).run s = some (ws,t)) : ∀ j ∈ ws, SourceWord t j := by
  induction vs generalizing s ws with
  | nil => cases run; simp
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    let b := {s with values := s.values.push v, parent := s.parent.push s.values.size}
    have raw : (Word.free v).run s = some (s.values.size,b) := rfl
    change ((vs.mapM Word.free).run b).bind _ = _ at run
    obtain ⟨⟨xs,u⟩,more,last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    have g := (show KeepsPorts (vs.mapM Word.free) from keepPorts_list (m := Build) vs
        (fun j => keepPorts_free j)).eq more
    have tail := ih ((growthInvariant.free raw).forest forest) more
    exact fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ g.sourceWord (free_source_word forest raw)) (tail j)

theorem free_vector_sources {n : Nat} {vs : Vector UInt64 n} {ws : Vector Word n} {s t : Builder}
    (forest : ForestReady s) (run : (vs.mapM Word.free).run s = some (ws,t)) :
    ∀ j ∈ ws.toList, SourceWord t j := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.free) = vs.toList.mapM Word.free := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  apply list_sources vs.toList forest
  rw [← eq]; simp only [StateT.run_map,run]; rfl

end VerifierCircuit.Proof
