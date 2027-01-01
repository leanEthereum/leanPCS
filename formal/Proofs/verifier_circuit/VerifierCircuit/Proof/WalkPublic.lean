module

public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.BusTableWalk
public import VerifierCircuit.Proof.WalkClaims

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)

def ColumnsBound (claims : List ColumnClaim) (s : Builder) :=
  ∀ c ∈ claims, ListBound c.point s ∧ ValBound c.value s

theorem ColumnsBound.grow {cs : List ColumnClaim} {s b : Builder} (h : ColumnsBound cs s)
    (sb : s.values.size≤b.values.size) :
    ColumnsBound cs b := fun x hx => ⟨listBound_grow (h x hx).1 sb,valBound_grow (h x hx).2 sb⟩

def tableColumns (rs : List TableEvaluations) : List ColumnClaim :=
  (LeanVM.Protocol.Verifier.globalColumnBases.zip rs).flatMap fun (base,pt,vs) => vs.zipIdx.map fun (v,k) =>
                                                                                                     ⟨base+k,pt,v⟩

theorem tableColumns_bound {s : Builder} (rs : List TableEvaluations) (h : RowsBound rs s) : ColumnsBound
    (tableColumns rs) s := by
  intro c hc
  obtain ⟨⟨base,pt,vs⟩,hit,inner⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨v,k⟩,hv,rfl⟩ := List.mem_map.mp inner
  have row := h (pt,vs) (List.of_mem_zip hit).2
  exact ⟨row.1,row.2 v (List.fst_mem_of_mem_zipIdx hv)⟩

end VerifierCircuit.Proof
