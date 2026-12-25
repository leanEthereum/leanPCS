module

public import LeanPcs.Zk.Stop.IdealEvent
public import LeanPcs.Zk.Step.M1Defs

/-!
# The openings that leave a leaf not hidden

`LeafOpen` (`Stop/IdealEvent.lean`): the challenges of an opening that no good challenges
complete, or for which some leaf of the tree of level `0`, added to the opened positions or
opened alone, makes the challenges `Bad`.

* `everBad_leafBad`: a history that turns bad (`LeafBad`) has a mismatch or an opening whose
  challenges are in `LeafOpen`, if the strategy follows it, each `announce` in it is answered by
  a point, and it opens the matrix `0` at leaves only.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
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
