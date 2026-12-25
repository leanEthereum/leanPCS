module

public import LeanPcs.Zk.Stop.IdealEvent
public import LeanPcs.Zk.Step.M1Defs

/-!
# The histories whose openings leave a leaf hidden

What the openings that leave a leaf not hidden (`everBad_leafBad`, `LeanPcs.Zk.Masked.Step.LeafOpen`) read of
a history.

* `mem_of_mem_iopPart`: a move of the script's part of a history is in the history.
* `RowsBelow`: the history opens the matrix `0` at leaves of the tree of level `0` only.
* `Announced`: each `announce` of the history is answered by a point.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The histories -/

/-- A move of the script in the script's moves of a history is a move of the history. -/
theorem mem_of_mem_iopPart {n : Nat} {τ : GHistory n} {x : (q : Move Word) × q.Answer}
    (h : x ∈ iopPart τ) : (⟨.iop x.1, x.2⟩ : (q : GMove n) × q.Answer) ∈ τ := by
  rw [iopPart, List.mem_filterMap] at h
  obtain ⟨⟨q, a⟩, hmem, hx⟩ := h
  cases q with
  | plant => exact nomatch hx
  | announce o => exact nomatch hx
  | iop mv =>
    obtain rfl := Option.some.inj hx
    exact hmem

/-- **A history opens the matrix `0` at leaves only**, of a tree of a height. -/
def RowsBelow {n : Nat} (height : Nat) (τ : GHistory n) : Prop :=
  ∀ ps : List Nat, (⟨.iop .query, (0, ps)⟩ : (q : GMove n) × q.Answer) ∈ τ →
    ∀ x ∈ ps, x < 2 ^ height

/-- **Each `announce` of a history is answered by a point.** -/
def Announced {n : Nat} (τ : GHistory n) : Prop :=
  ∀ (o : E) (r : Option (Vector E n × E × List E)),
    (⟨.announce o, r⟩ : (q : GMove n) × q.Answer) ∈ τ → r ≠ none

end LeanPcs.Zk

end
