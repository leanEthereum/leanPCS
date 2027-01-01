module

public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.StackUReads

/-! # The column claims of the table sumcheck

The column claims of the rows of the table sumcheck read as the stock column claims of the rows cut at the heights of
the class (`tableClaims_reads`). Each point reads as the cut point followed by zeros (`PaddedRows`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem row_reads (w : Word → UInt64) (o : OneHot) (h base : Nat) (pt vs : List Val)
    (padded : pt.length = o.high ∧ (pt.drop h).map (eval w) = List.replicate (o.high - h) 0) :
    List.Forall₂ (ClaimReads w) (vs.zipIdx.map fun (v, k) => (⟨base + k, pt, v⟩ : ColumnClaim))
      ((vs.map (eval w)).zipIdx.map fun (value, column) =>
        (⟨base + column, (pt.map (eval w)).take h, value⟩ : LeanVM.Protocol.Verifier.ColumnClaim)) := by
  have point : PointReads w pt ((pt.map (eval w)).take h) := by
    refine ⟨by simp, ?_⟩
    conv_lhs => rw [← List.take_append_drop h (pt.map (eval w))]
    rw [← List.map_drop, padded.2, List.length_take, List.length_map, padded.1]
    congr 2
    omega
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i _ _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx]
  exact ⟨rfl, point, rfl⟩

private theorem claims_reads {w : Word → UInt64} {os : List OneHot} {hs : List Nat} {rs : List TableEvaluations}
    (padded : PaddedRows w os hs rs) (bases : List Nat) :
    List.Forall₂ (ClaimReads w) ((bases.zip rs).flatMap fun (base, pt, vs) =>
      vs.zipIdx.map fun (v, k) => ⟨base + k, pt, v⟩)
      ((bases.zip (rowsAt w hs rs)).flatMap fun (base, point, values) =>
        values.zipIdx.map fun (value, column) => ⟨base + column, point, value⟩) := by
  induction rs generalizing os hs bases with
  | nil => simp [rowsAt]
  | cons r rs ih =>
    rcases os with _ | ⟨o, os⟩ <;> rcases hs with _ | ⟨h, hs⟩
    all_goals try (simp [PaddedRows] at padded; done)
    rcases bases with _ | ⟨base, bases⟩
    · simp
    obtain ⟨head, tail⟩ := List.forall₂_cons.mp padded
    simp only [rowsAt, List.zipWith_cons_cons, List.zip_cons_cons, List.flatMap_cons] at ih ⊢
    exact List.rel_append (row_reads w o h base r.1 r.2 head) (ih tail bases)

theorem tableClaims_reads {w : Word → UInt64} {os : List OneHot} {hs : List Nat} {rs : List TableEvaluations}
    (padded : PaddedRows w os hs rs) :
    List.Forall₂ (ClaimReads w)
      ((LeanVM.Protocol.Verifier.globalColumnBases.zip rs).flatMap fun (base, pt, vs) =>
        vs.zipIdx.map fun (v, k) => ⟨base + k, pt, v⟩)
      (LeanVM.Protocol.Verifier.tableColumnClaims (rowsAt w hs rs)) :=
  claims_reads padded _

end VerifierCircuit.Proof
