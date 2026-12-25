module

public import LeanPcs.Zk.Main
public import LeanPcs.Zk.Calls
public import LeanPcs.Zk.Step.RomCloseLazy
public import LeanPcs.Zk.Step.EverBad
public import LeanPcs.Zk.Step.RefuseClose
public import LeanPcs.Complete.ZkRefusalLazy

/-!
# What the zero-knowledge proof gives the refusals' bound of completeness

The completeness of the zero-knowledge layout bounds the honest prover's refusals from two facts
on the Merkle-lazy world on the honest table (`LeanPcs.Complete.zkRefusal_le_of_zk`).

* `lazyLeReal`: the Merkle-lazy world says `true` at most `leaveError Q` more often than the real
  world, from the transfer and the Merkle-lazy step.
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-- The probability that the Merkle-lazy world on the honest table says `true`. -/
noncomputable def lazyTrue (distinguisher : ZeroKnowledgeDistinguisher) : ℝ≥0∞ :=
  Pr{let b ← lazyWorld false realPick distinguisher}[b = true]

end LeanPcs.Zk

end
