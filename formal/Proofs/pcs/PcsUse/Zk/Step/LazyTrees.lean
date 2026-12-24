module

public import PcsUse.Zk.Step.LazyOracle
public import LeanVM.Pcs.OpenPruned
import LeanVM.ToMathlib.List

/-!
# The trees of the Merkle-lazy run, in the cache of `H`

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/LazyTrees.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

What the cache of `H` holds of the trees of an opening.

* `NodesIn`: the cache holds the digest of every node of a tree above its leaves.
* `CFrame`: programming `H` at leaves of the planted tree keeps every answer at bytes of another
  length, and the digests of the leaves already programmed (`CFrame.trans`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (sibling)
open LeanPcs.Prover
open OracleComp OracleSpec

variable {α β : Type}

/-! ## Hashing a tree -/

/-- **The cache of `H` holds the nodes of a tree**: at the input of the hash for the bytes of
each two nodes side by side of a level, the node above them. -/
def NodesIn (c : RomCache) (height : ℕ) (levels : Array (Array Digest320)) : Prop :=
  ∀ l < height, ∀ j < 2 ^ (height - l - 1),
    c (.inl (hKey (digestBytes ((levels.getD l #[]).getD (2 * j) default) ++
      digestBytes ((levels.getD l #[]).getD (2 * j + 1) default)))) =
        some (digest320Equiv ((levels.getD (l + 1) #[]).getD j default))

/-! ## Programming `H` at opened leaves -/

/-- **What the opening keeps of the cache of `H`**, the planted tree's leaves of `len` bytes,
`lb x` the bytes of leaf `x` and `ld x` its digest, for `x < n`: every answer at the input of the
hash for bytes of another length, and the digest of each leaf the cache holds. -/
structure CFrame (len : ℕ) (lb : ℕ → Bytes) (ld : ℕ → Digest320) (n : ℕ) (c c' : RomCache) :
    Prop where
  off : ∀ (data : Bytes) (u : Common.DigestBytes320), data.length ≠ len →
    c (.inl (hKey data)) = some u → c' (.inl (hKey data)) = some u
  leaf : ∀ x < n, c (.inl (hKey (lb x))) = some (digest320Equiv (ld x)) →
    c' (.inl (hKey (lb x))) = some (digest320Equiv (ld x))

theorem CFrame.trans {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ}
    {c₁ c₂ c₃ : RomCache} (h₁ : CFrame len lb ld n c₁ c₂) (h₂ : CFrame len lb ld n c₂ c₃) :
    CFrame len lb ld n c₁ c₃ :=
  ⟨fun data u hd hu ↦ h₂.off data u hd (h₁.off data u hd hu),
    fun x hx hu ↦ h₂.leaf x hx (h₁.leaf x hx hu)⟩

end LeanPcs.Zk.Masked

end
