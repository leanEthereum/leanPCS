-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the claim chosen after the commitment). The
-- opening is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0), as in `CoinsDefs.lean`'s `coinPrefix`.
import PlainZkTable.CoinsAltLazyStmt

/-!
# The opening's coins with the claim chosen after the commitment: the statement (proof pending)

`coinsAdaptM L nq mid t` is `Coins.coinsM` with the claim chosen after the commitment. It computes the leaf digests,
level 0's tree and the out-of-domain point, then lets `mid` choose an opening commitment and claim from the
commitment. `mid` is a random-permutation program run on the same lazily sampled permutation (`edgeOracle`, both
directions). The rest of the opening follows (`coinPrefix` from the claim's sponge on).

**`CoinsAdaptE₀Statement L nq`**: from a start state `E₀` of at most `Qpre` edges, for every `mid` of at most `Q₁`
calls (claim points of at most `n` coordinates), the coins are in `B` with at most `(Q₁ + 1)` times `B`'s share plus
`εLazy (Qpre + Q₁)`. The factor `Q₁ + 1` is Fiat–Shamir grinding: `mid` may compute the claim's sponge and `λ` for
several claims before it picks one.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover WhirView
open OracleComp OracleSpec Common
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The opening up to its query positions, the claim chosen after the commitment** (`Coins.coinPrefix` with
`(com', claim) ← mid com` in place of the fixed claim). -/
def coinPrefixAdapt (n : ℕ) (t : Array K)
    (mid : Commitment → StateT (Edges × Unit) ProbComp (Commitment × Claim)) (dg : Array Digest) :
    StateT (Edges × Unit) ProbComp (List E × Coins.CoinTail) := do
  let levels ← levelsM edgePerm (n - 6 + 1) dg
  let tree : Tree := ⟨n - 6 + 1, stackWordFast n 1 t, levels.toArray⟩
  let zo ← oodPointWith edgePerm n tree.root
  let com : Commitment := ⟨tree.root, tableEval t zo⟩
  let (com', claim) ← mid com
  let sp ← pcsSpongeWith edgePerm com' claim
  let sp ← absorb edgePerm sp (digestScalars tree.root).1 dsObserve
  let sp ← absorb edgePerm sp (digestScalars tree.root).2 dsObserve
  let S : Option (Script Unit) := some (pcsOpeningScript n t zo com' claim)
  let (lam, sp, S) ← Coins.sampleM edgePerm sp S
  let (sp, S) ← Coins.readsM edgePerm 2 sp S
  let (α, sp, S) ← Coins.laneRoundsM edgePerm 6 sp S
  let tree₁ ← buildTreeM edgePerm (n - 6) (Script.wordOf S)
  let sp ← absorb edgePerm sp (digestScalars tree₁.root).1 dsObserve
  let sp ← absorb edgePerm sp (digestScalars tree₁.root).2 dsObserve
  let S := Script.afterCommit S
  let (sp, S) ← Coins.samplesM edgePerm (n - 6) sp S
  let (sp, _) ← Coins.readsM edgePerm 3 sp S
  match ← findNonceM edgePerm Whir.queryGrindingBits sp nonceFuel with
  | none => return (zo, ⟨lam, α, none⟩)
  | some nonce => do
    let r ← powStepM edgePerm sp nonce
    let qs ← Coins.queriesM edgePerm (n - 5) (q0 n) (q0 n) r.2
    return (zo, ⟨lam, α, some qs⟩)

/-- **The coins' computation, the claim chosen after the commitment** by `mid`, a random-permutation program on
the same lazily sampled permutation. -/
def coinsAdaptM (L : Layout) (nq : ℕ) (mid : Commitment → OracleComp RandomPermutationOracles (Commitment × Claim))
    (t : Table L.n) : StateT (Edges × Unit) ProbComp (OpenCoins L.n 1 nq) := do
  let dg ← Coins.leafDigs edgePerm L.n t
  let r ← coinPrefixAdapt L.n t.toArray (fun com ↦ simulateQ edgeOracle (mid com)) dg
  return Coins.mkCoins L.n nq r.1 r.2

open Classical in
/-- **The opening's coins with the claim chosen after the commitment, from a start state** (statement; proof
pending): within `(Q₁ + 1)` times the share plus `εLazy (Qpre + Q₁)`. -/
def CoinsAdaptE₀Statement (L : Layout) (nq : ℕ) : Prop :=
  ∀ [SampleableType (Fin L.maskDim → K)] (Qpre Q₁ : ℕ) (E₀ : Edges), E₀.length ≤ Qpre →
    ∀ (D : Fin L.dataDim → K) (mid : Commitment → OracleComp RandomPermutationOracles (Commitment × Claim)),
      (∀ com, QueryCostAtMost (mid com) permutationCallCost Q₁) →
      (∀ com, ∀ c ∈ support (mid com), c.2.point.length ≤ L.n) →
      ∀ B : OpenCoins L.n 1 nq → Prop,
        Pr{let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
           let r ← (coinsAdaptM L nq mid (L.table D ω)).run (E₀, ())}[B r.1] ≤
          (Q₁ + 1) * (((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq)) +
            εLazy (Qpre + Q₁)

/-- **`W`'s two-stage statement.** -/
def coinsLazyE₀Adapt_W_Statement : Prop := CoinsAdaptE₀Statement wLayout (WhirView.q0 26)

/-- **`T`'s two-stage statement.** -/
def coinsLazyE₀Adapt_T_Statement : Prop := CoinsAdaptE₀Statement tLayout (WhirView.q0 28)

end

end V5zCore.PlainZkTable.CoinsAlt
