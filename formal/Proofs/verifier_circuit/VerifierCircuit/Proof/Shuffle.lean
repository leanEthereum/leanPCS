module

public import VerifierCircuit.Proof.Values

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

abbrev valPair (w : Word → UInt64) := Prod.map (eval w) (eval w)
abbrev readPair (w : Word → UInt64) := Prod.map (readExt w) (readExt w)

theorem emit_shuffle (w : Word → UInt64) (a b : List Record) :
    Emits w (modify fun (s : Builder) => {s with circuit.shuffles := s.circuit.shuffles.push ⟨a,b⟩})
      (fun _ => (a.map (readPair w)).Perm (b.map (readPair w))) := by
  intro s x t h
  change some _ = some _ at h
  cases h
  constructor
  · rintro ⟨⟨gs,ps,ss⟩,hp⟩
    exact ⟨⟨⟨gs,ps,fun i h => ss i (Array.mem_push.mpr (.inl h))⟩,hp⟩,ss _ (Array.mem_push.mpr (.inr rfl))⟩
  · rintro ⟨⟨⟨gs,ps,ss⟩,hp⟩,hg⟩
    refine ⟨⟨gs,ps,fun i h => ?_⟩,hp⟩
    rcases Array.mem_push.mp h with h | rfl
    · exact ss i h
    · exact hg

end VerifierCircuit.Proof
