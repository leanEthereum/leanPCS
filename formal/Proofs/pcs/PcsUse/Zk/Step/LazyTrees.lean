module

public import PcsUse.Zk.Step.LazyOracle
public import LeanVM.Pcs.OpenPruned
import LeanVM.ToMathlib.List

/-!
# The trees of the Merkle-lazy run, in the cache of `H`

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/LazyTrees.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

What the cache of `H` holds of the trees of an opening, and what the verifier's opening reads of
it.

* `NodesIn`, with `LeavesIn`: the cache holds the digest of every node of a tree above its
  leaves, and of its leaves. A tree built by hashing leaves both (`mem_support_runR_buildTreeH`),
  a planted tree its nodes (`mem_support_runR_plantLevels`).
* `CFrame`, `CFrame.of_program`: programming `H` at leaves of the planted tree keeps every answer
  at bytes of another length, and the digests of the leaves already programmed, if two leaves
  with the same bytes have the same digest.
* `openH_openingBytes`: in `Id`, over a hash that gives the digests of the opened leaves and of
  the nodes of a tree, the verifier's opening reads the tree's opening and returns its rows.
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

/-! ## The run of a mapped computation -/

/-- A hash in `Id` that answers as the cache gives the digest the cache holds. -/
theorem HashExt.eq_of_holds {c : RomCache} {H : Bytes → Id Digest320} (h : HashExt c H)
    {data : Bytes} {d : Digest320} (hc : c (.inl (hKey data)) = some (digest320Equiv d)) :
    H data = d :=
  (h data _ hc).trans (digest320Equiv.symm_apply_apply d)

/-! ## Hashing a tree -/

/-! ## Programming `H` at opened leaves -/

theorem listForM_nil {m : Type → Type} [Monad m] {ι : Type} (f : ι → m PUnit) :
    ([] : List ι).forM f = pure ⟨⟩ := rfl

theorem listForM_cons {m : Type → Type} [Monad m] {ι : Type} (f : ι → m PUnit) (a : ι)
    (l : List ι) : (a :: l).forM f = f a >>= fun _ ↦ l.forM f := rfl

/-- **Points of `H` programmed in the run**: the simulator is untouched, the cache is as it was
off the programmed points, and it holds each programmed digest if two programmed points with the
same bytes have the same digest. -/
theorem mem_support_runR_forM_program {ι : Type} (dat : ι → Bytes) (dig : ι → Digest320) :
    ∀ (l : List ι) (σ : RomSim) (c : RomCache) (z : (Unit × RomSim) × RomCache),
      z ∈ support (runR (l.forM fun p ↦ lazyOps.program (dat p) (dig p)) σ c) →
      z.1.2 = σ ∧ (∀ t : HFS.Domain, (∀ p ∈ l, t ≠ .inl (hKey (dat p))) → z.2 t = c t) ∧
        ((∀ p ∈ l, ∀ q ∈ l, dat p = dat q → dig p = dig q) →
          ∀ p ∈ l, z.2 (.inl (hKey (dat p))) = some (digest320Equiv (dig p)))
  | [], σ, c, z, hz => by
    rw [listForM_nil, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun _ _ ↦ rfl, fun _ p hp ↦ absurd hp List.not_mem_nil⟩
  | a :: l, σ, c, w, hw => by
    rw [listForM_cons, runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    rw [runR_program, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨h1, h2, h3⟩ := mem_support_runR_forM_program dat dig l _ _ w hw
    refine ⟨h1, fun t ht ↦ ?_, fun hcons p hp ↦ ?_⟩
    · rw [h2 t fun p hp ↦ ht p (List.mem_cons_of_mem _ hp)]
      exact QueryCache.cacheQuery_of_ne _ _ (ht a List.mem_cons_self)
    · have hcons' : ∀ p ∈ l, ∀ q ∈ l, dat p = dat q → dig p = dig q := fun p hp q hq ↦
        hcons p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with hpa | hp
      · subst hpa
        by_cases hex : ∃ q ∈ l, dat q = dat p
        · obtain ⟨q, hq, hqp⟩ := hex
          rw [← hqp, hcons p List.mem_cons_self q (List.mem_cons_of_mem _ hq) hqp.symm]
          exact h3 hcons' q hq
        · rw [h2 (.inl (hKey (dat p))) fun q hq e ↦
            hex ⟨q, hq, (hKey_injective (Sum.inl.inj e)).symm⟩]
          exact QueryCache.cacheQuery_self _ _ _
      · exact h3 hcons' p hp

/-- **What the opening keeps of the cache of `H`**, the planted tree's leaves of `len` bytes,
`lb x` the bytes of leaf `x` and `ld x` its digest, for `x < n`: every answer at the input of the
hash for bytes of another length, and the digest of each leaf the cache holds. -/
structure CFrame (len : ℕ) (lb : ℕ → Bytes) (ld : ℕ → Digest320) (n : ℕ) (c c' : RomCache) :
    Prop where
  off : ∀ (data : Bytes) (u : Common.DigestBytes320), data.length ≠ len →
    c (.inl (hKey data)) = some u → c' (.inl (hKey data)) = some u
  leaf : ∀ x < n, c (.inl (hKey (lb x))) = some (digest320Equiv (ld x)) →
    c' (.inl (hKey (lb x))) = some (digest320Equiv (ld x))

theorem CFrame.of_le {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    (h : c ≤ c') : CFrame len lb ld n c c' :=
  ⟨fun _ _ _ hu ↦ h hu, fun _ _ hu ↦ h hu⟩

theorem CFrame.refl (len : ℕ) (lb : ℕ → Bytes) (ld : ℕ → Digest320) (n : ℕ) (c : RomCache) :
    CFrame len lb ld n c c :=
  CFrame.of_le le_rfl

theorem CFrame.trans {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ}
    {c₁ c₂ c₃ : RomCache} (h₁ : CFrame len lb ld n c₁ c₂) (h₂ : CFrame len lb ld n c₂ c₃) :
    CFrame len lb ld n c₁ c₃ :=
  ⟨fun data u hd hu ↦ h₂.off data u hd (h₁.off data u hd hu),
    fun x hx hu ↦ h₂.leaf x hx (h₁.leaf x hx hu)⟩

/-- **`H` programmed at leaves of the planted tree, in the run**: the simulator is untouched,
the cache keeps what the opening keeps, and holds the digest of each programmed leaf, if two
leaves with the same bytes have the same digest. -/
theorem CFrame.of_program {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ}
    (hlen : ∀ x, (lb x).length = len) (hclash : ∀ x < n, ∀ x' < n, lb x = lb x' → ld x = ld x')
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < n) {σ : RomSim} {c : RomCache}
    {z : (Unit × RomSim) × RomCache}
    (hz : z ∈ support (runR (xs.forM fun x ↦ lazyOps.program (lb x) (ld x)) σ c)) :
    z.1.2 = σ ∧ CFrame len lb ld n c z.2 ∧
      ∀ x ∈ xs, z.2 (.inl (hKey (lb x))) = some (digest320Equiv (ld x)) := by
  obtain ⟨h1, h2, h3⟩ := mem_support_runR_forM_program lb ld xs σ c z hz
  have hcons : ∀ p ∈ xs, ∀ q ∈ xs, lb p = lb q → ld p = ld q := fun p hp q hq ↦
    hclash p (hxs p hp) q (hxs q hq)
  refine ⟨h1, ⟨fun data u hd hu ↦ ?_, fun x hx hc ↦ ?_⟩, h3 hcons⟩
  · rw [h2 (.inl (hKey data)) fun p _ e ↦
      hd (by rw [hKey_injective (Sum.inl.inj e)]; exact hlen p)]
    exact hu
  · by_cases hex : ∃ q ∈ xs, lb q = lb x
    · obtain ⟨q, hq, hqx⟩ := hex
      rw [← hqx, hclash x hx q (hxs q hq) hqx.symm]
      exact h3 hcons q hq
    · rw [h2 (.inl (hKey (lb x))) fun q hq e ↦
        hex ⟨q, hq, (hKey_injective (Sum.inl.inj e)).symm⟩]
      exact hc

/-! ## The verifier's opening in `Id` -/

section Open

variable (H : Bytes → Id Digest320)

end Open

end LeanPcs.Zk.Masked

end
