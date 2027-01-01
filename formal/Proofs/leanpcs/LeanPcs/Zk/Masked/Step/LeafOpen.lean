module

public import LeanPcs.Zk.Masked.Stop.IdealEvent
public import LeanPcs.Zk.Masked.Step.M1Defs
public import LeanPcs.Zk.Step.LeafOpen

/-!
# The openings that leave a leaf not hidden

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.LeafOpen`'s, which this module imports.

`LeafOpen` (`Stop/IdealEvent.lean`): the challenges of an opening that no good challenges
complete, or good challenges that some leaf of the tree of level `0`, added to the opened
positions, makes not good.

* `everBad_leafBad`: a history that turns bad (`LeafBad`) has a mismatch or an opening whose
  challenges are in `LeafOpen`, if it opens the matrix `0` at leaves only.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The histories -/

/-- **An opening with no good challenges for some leaf that a prefix of the history does not
open** has its challenges in `LeafOpen`, in a history that opens the matrix `0` at leaves
only. -/
theorem opened_of_leafClause {n logInvRate : Nat} {τ' τ : GHistory n} (hp : τ' <+: τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ) {p : Vector E n} {v : E}
    (hmem : (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ τ') {leaf : Nat}
    (hleaf : leaf < 2 ^ (n - 4 + logInvRate)) (hop : ¬OpenedAt (iopPart τ') leaf)
    (hno : ¬∃ coins : Level0Coins,
      L.good n logInvRate p { coins with queries := leaf :: coins.queries } ∧
        Within coins (iopPart τ') ∧
          ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) :
    OpenedIn (LeafOpen L n logInvRate) τ := by
  refine ⟨p, v, hp.subset hmem, ?_⟩
  by_contra hB
  rw [LeafOpen, not_or, not_not] at hB
  obtain ⟨⟨coins, hcomp, hgood⟩, hall⟩ := hB
  have hw' := (within_of_completes hcomp).of_prefix (iopPart_prefix hp)
  refine hno ⟨{ coins with queries := otherRows (n - 4 + logInvRate) leaf coins.queries }, ?_,
    ⟨hw'.1, fun ps hps x hx ↦ ?_⟩, fun q hq ↦ ?_⟩
  · by_contra hng
    exact hall ⟨coins, hcomp, hgood, leaf, hleaf, hng⟩
  · rw [otherRows, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw'.2 ps hps x hx, hrows ps (hp.subset (mem_of_mem_iopPart hps)) x hx,
      fun h ↦ hop ⟨ps, hps, h ▸ hx⟩⟩
  · have h := (List.mem_filter.mp hq).2
    rwa [decide_eq_true_eq] at h

/-- **A history of the game that turns bad for a leaf** (`LeafBad`) has a mismatch
or an opening whose challenges are in `LeafOpen`, if it opens the matrix `0` at leaves only. -/
theorem everBad_leafBad {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {τ : GHistory n}
    (hrows : RowsBelow (n - 4 + logInvRate) τ)
    (h : Rpm.Free.EverBad (LeafBad L logInvRate data) τ) :
    Mismatch L data τ ∨ OpenedIn (LeafOpen L n logInvRate) τ := by
  obtain ⟨τ', hp, hbad | ⟨p, v, hmem, leaf, hleaf, hop, hno⟩⟩ := h
  · rcases everBad_gBad ⟨τ', hp, hbad⟩ with h | ⟨p, v, hmem, h⟩
    · exact .inl h
    · exact .inr ⟨p, v, hmem, .inl h⟩
  · exact .inr (opened_of_leafClause hp hrows hmem hleaf hop hno)

end LeanPcs.Zk.Masked

end
