module

public import VerifierCircuit.Proof.KeccakForwardPhase

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables)

theorem publicColumns_forward {s : Builder} (t : Transcript) (l : Layout) (input : Digest) (before : List ColumnClaim)
    (d : Digest256) (prefix' : List Spec.Verifier.ColumnClaim) (hi : Bounded input s) (hc : ColumnsBound before s)
    (named : ∀ w, Agrees w s → input.map w=d)
    (columns : NamedValue s (fun w => List.map (columnValue w)) before prefix') :
    Forward s t (publicColumns l input before) (do let xs ← Spec.Verifier.publicInputPhase l d; pure (prefix'++xs))
      ColumnsBound (fun w cs xs => cs.map (columnValue w)=xs) := by
  apply Forward.ofCursor _ (fun sync _ => publicColumns_stage sync.allocated sync.ready l input before hi hc)
  · intro w base hw tr
    have law := publicColumns_stock w base l input before tr
    simp only [named w hw,columns w hw] at law
    exact law.imp fun (cs,_) h => ⟨cs.map (columnValue w),h,rfl⟩
  · unfold publicColumns
    apply KeepsCursor.bind sample_keepsCursor
    intro r
    simp only [List.zipIdx_cons,List.zipIdx_nil,List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind]
    apply KeepsCursor.bind (KeepsCursor.lift _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    exact fun _ => KeepsCursor.pure _

end VerifierCircuit.Proof
