module

public import LeanPcs.Zk.Masked.Step.FixedAnswer
public import LeanPcs.Zk.Step.BadSplit
public import LeanPcs.Zk.Step.RunIdealOpeningCoins

/-!
# The bad histories, in two parts

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.BadSplit`'s, which this module imports.

A bad history of the game (`GBad`) is one with a mismatch (`Mismatch`: an answer to `announce`
that claims a value the environment does not give), or one whose opening no good challenges
complete.

* `coinsOf`: the challenges of level `0` of a history, and `Completes`: challenges that complete
  them after the first fold challenge in `K`. `goodStop`: some good challenges complete them.
* `OpenedIn`: the challenges of the opening of a history are in a set.
* `everBad_gBad`: a history that turns bad has a mismatch or an opening whose challenges no good
  challenges complete. Both are read on the whole history: a mismatch stays, and challenges that
  complete a history complete its prefixes (`Within.of_prefix`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## The two parts -/

variable (L) in
/-- **A mismatch in a history of the game** on `data`: an answer to `announce` claims a value that
is not the data's at the point. -/
def Mismatch {n : Nat} (data : Vector K (L.dataLen n)) (history : GHistory n) : Prop :=
  ∃ (p : Vector E n) (v : E),
    (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ history ∧ v ≠ L.value data p

/-! ## Prefixes -/

/-- A mismatch of a prefix of a history is one of the history. -/
theorem Mismatch.of_prefix {n : Nat} {data : Vector K (L.dataLen n)} {τ' τ : GHistory n}
    (hp : τ' <+: τ) (h : Mismatch L data τ') : Mismatch L data τ := by
  obtain ⟨p, v, hmem, h⟩ := h
  exact ⟨p, v, hp.subset hmem, h⟩

variable (L) in
/-- **Some good challenges complete the challenges `c` of a history.** -/
def goodStop (n logInvRate : Nat) (p : Vector E n) (c : Level0Coins) : Prop :=
  ∃ coins, Completes c coins ∧ L.good n logInvRate p coins

/-- **A history of the game that turns bad** has a mismatch, or an opening whose
challenges no good ones complete. -/
theorem everBad_gBad {n logInvRate : Nat} {data : Vector K (L.dataLen n)} {τ : GHistory n}
    (h : Rpm.Free.EverBad (GBad L logInvRate data) τ) :
    Mismatch L data τ ∨ OpenedIn (fun p c ↦ ¬goodStop L n logInvRate p c) τ := by
  obtain ⟨τ', hp, p, v, hmem, h | h⟩ := h
  · exact .inl (Mismatch.of_prefix hp ⟨p, v, hmem, h⟩)
  · refine .inr ⟨p, v, hp.subset hmem, fun ⟨coins, hc, hg⟩ ↦ h ⟨coins, hg, ?_⟩⟩
    exact (within_of_completes hc).of_prefix (iopPart_prefix hp)

end LeanPcs.Zk.Masked

end
