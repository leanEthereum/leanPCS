module

public import PcsUse.Zk.Step.M1World
public import PcsUse.Zk.Step.FixedAnswer
public import LeanVM.Pcs.Zk.Step.M1Defs

/-!
# The bad event `M1`: its guesses, its bad histories and its error terms

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M1Defs.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

In the run of the game's strategy over `quietBase` the masks are a secret, and a query of `H` is
a guess of the bytes of a leaf. This module states what the bound on `M1` is made of.

* `SentRow`: the bytes of a row that a history sends for the tree of level `0`. Such a leaf is
  opened: `H` is programmed there, and a later query at its bytes is not `M1`.
* `LeafBad`: the histories along which some leaf that is not opened is not hidden: those of
  `GBad`, an accepted out-of-domain point with no good challenges for some leaf, and an answer to
  `announce` with no good challenges completing the history for some leaf that is not opened.
  `LeafBadLe`: the history of the run turns bad with at most a given probability.
* `HashedLe`: the logged world makes at most a given number of queries of `H`.
* `leafProb` and `m1Bound`: the terms of the bound.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The rows a history sends -/

/-! ## The bad histories -/

/-- **A history of the game along which some leaf that is not opened is not hidden**: a bad
history (`GBad`), an accepted out-of-domain point with no good challenges for some leaf, or an
`announce` with no good challenges completing the history for some leaf that is not opened. -/
def LeafBad {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) (τ : GHistory n) : Prop :=
  GBad logInvRate data τ ∨
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
    (z.2.all fun x ↦ !inK x) = true ∧ ∃ leaf < 2 ^ (n - 4 + logInvRate),
      ¬∃ (p : Vector E n) (coins : Level0Coins),
        ZkLayout.good n logInvRate p z.1 coins ∧ coins.queries = [leaf]) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
      ∃ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf ∧
        ¬∃ coins : Level0Coins,
          ZkLayout.good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
            Within coins (iopPart τ) ∧
              ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf

/-- **Whether the history of the strategy's run over `quietBase` turns bad** (`LeafBad`), after
the environment's choice and the state it leaves: on an admitted layout the masks are drawn and
the honest table's strategy runs in the environment, with its trace; never on another layout. -/
noncomputable def turnsLeafBad (c : EnvChoice × (RomSim × QState)) : ProbComp Prop :=
  if ZkLayout.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ Rpm.Free.EverBad (LeafBad c.1.logInvRate c.1.data) y.1.transcript) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv quietBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-- **The history turns bad with probability at most `ε Q`**: for an environment of at most `Q`
calls, in the run of the honest table's strategy in the environment over
`quietBase` after the environment's choice, the history turns bad (`LeafBad`) with probability
at most `ε Q`. -/
def LeafBadLe (ε : Nat → ℝ≥0∞) : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    Pr{let b ← choiceRun quietBase env quietStart >>= turnsLeafBad}[b] ≤ ε Q

/-- **The logged world makes at most `N Q` queries of `H`**, for an environment of at most `Q`
calls. -/
def HashedLe (N : Nat → Nat) : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    ∀ z ∈ support (lazyWorldLogged env), (hashedOf z.2).length ≤ N Q

/-! ## The terms of the bound -/

end LeanPcs.Zk.Masked

end
