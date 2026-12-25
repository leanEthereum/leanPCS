module

public import PcsUse.Zk.Step.FixedAnswer
public import LeanVM.Pcs.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.Step.RunIdealOpeningCoins

/-!
# The bad histories, in two parts

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/BadSplit.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

A bad history of the game (`GBad`) is one with a mismatch (`Mismatch`: an answer to `plant` or to
`announce` that the environment does not give, but for a coincidence of the simulated
permutation), or one whose opening no good challenges complete.

* `coinsOf`: the challenges of level `0` of a history, and `Completes`: challenges that complete
  them after the first fold challenge in `K`. `goodStop`: some good challenges complete them.
* `OpenedIn`: the challenges of the opening of a history are in a set.
* `everBad_gBad`: a history that turns bad has a mismatch or an opening whose challenges no good
  challenges complete. Both are read on the whole history: a mismatch stays, and challenges that
  complete a history complete its prefixes (`Within.of_prefix`).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## The two parts -/

/-- **A mismatch in a history of the game** on `data`. An answer to `plant` gives two different
out-of-domain points, or a point that has not `n + 2` coordinates. Or an answer to `announce`
claims a value that is not the data's at the point, or gives an out-of-domain point that is not
the first of an accepted answer to `plant`. -/
def Mismatch {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (history : GHistory n) : Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ ZkLayout.value data p ∨
        ∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z')

/-! ## Prefixes -/

/-- A mismatch of a prefix of a history is one of the history. -/
theorem Mismatch.of_prefix {n : Nat} {data : Vector K (ZkLayout.dataLen n)} {τ' τ : GHistory n}
    (hp : τ' <+: τ) (h : Mismatch data τ') : Mismatch data τ := by
  rcases h with ⟨z, hz, h⟩ | ⟨o, p, v, z', hmem, h | ⟨z, hz, h⟩⟩
  · exact .inl ⟨z, hp.subset hz, h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', hp.subset hmem, .inr ⟨z, hp.subset hz, h⟩⟩

/-- **Some good challenges complete the challenges `c` of a history.** -/
def goodStop (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ∃ coins, Completes c coins ∧ ZkLayout.good n logInvRate p z coins

/-- **A history of the game that turns bad** has a mismatch, or an opening whose
challenges no good ones complete. -/
theorem everBad_gBad {n logInvRate : Nat} {data : Vector K (ZkLayout.dataLen n)} {τ : GHistory n}
    (h : Rpm.Free.EverBad (GBad logInvRate data) τ) :
    Mismatch data τ ∨ OpenedIn (fun p z' c ↦ ¬goodStop n logInvRate p z' c) τ := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases hbad with h | ⟨o, p, v, z', hmem, h | h | h⟩
  · exact .inl (Mismatch.of_prefix hp (.inl h))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inl h⟩))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inr h⟩))
  · refine .inr ⟨o, p, v, z', hp.subset hmem, fun ⟨coins, hc, hg⟩ ↦ h ⟨coins, hg, ?_⟩⟩
    exact (within_of_completes hc).of_prefix (iopPart_prefix hp)

/-! ## The histories of the strategy -/

end LeanPcs.Zk.Masked

end
