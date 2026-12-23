-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsPure`). `permImpl` is
-- `formal/EndToEnd/ZK/ProverBridgeEager.lean`'s; the change of monad is `CoinsAltBridge.lean`'s (`IsHom`).
import PlainZkTable.CoinsCompose
import PlainZkTable.CoinsAltBridge

/-!
# The coins' computation answered by a permutation is pure (`CoinsPure`)

`coinsM` is written in any monad over a permutation call. Simulating the model's `π` by a permutation `π` drawn first
(`permImpl π`, a monad morphism `simulateQ`) gives `coinsM` over `x ↦ pure (π x)` in `ProbComp`; `pure` from `Id` is a
monad morphism too (`isHom_pureId`), so that is `pure` of `coinsM` over `π` in `Id`. **`coinsPure`**: `CoinsPure L nq`
for every layout.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open OracleComp OracleSpec Common PcsQuotient.EndToEnd.Eager

set_option autoImplicit false

/-- **`pure` from `Id` is a monad morphism.** -/
theorem isHom_pureId : IsHom (m := Id) (n := ProbComp) fun {α} (x : Id α) ↦ (pure x.run : ProbComp α) :=
  ⟨fun _ ↦ rfl, fun x f ↦ by simp only [pure_bind]; rfl⟩

theorem permImpl_query (π : Equiv.Perm KeccakState) (x : KeccakState) :
    simulateQ (permImpl π) (queryPermutation x) = (pure (π x) : ProbComp KeccakState) := by
  simp only [queryPermutation, simulateQ_spec_query]
  rfl

/-- **`CoinsPure`**: `coinsM` over the model's `π`, answered by a permutation drawn first, is `coinsM` over it in
`Id`. -/
theorem coinsPure (L : Layout) (nq : ℕ) : CoinsPure L nq := by
  intro p t π
  rw [(isHom_simulateQ (permImpl π)).coins]
  have h := isHom_pureId.coins (F := fun x ↦ (π x : Id KeccakState)) L nq p t
  simp only [permImpl_query]
  exact h.symm

/-- info: 'V5zCore.PlainZkTable.Coins.coinsPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coinsPure

end V5zCore.PlainZkTable.Coins
