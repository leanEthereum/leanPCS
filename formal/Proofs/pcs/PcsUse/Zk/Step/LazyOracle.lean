module

public import PcsUse.Zk.Step.MerkleUntilBad
public import LeanVM.Pcs.Zk.Step.LazyOracle

/-!
# The oracles of the Merkle-lazy run answer a repeated call alike

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/LazyOracle.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

In the run of the Merkle-lazy game over the two random oracles lazily sampled (`runS`), the tree
hash `H` is answered from a cache and the permutation by the indifferentiability simulator, which
keeps the edges it answered. A call made twice is answered alike, as long as no point of `H` is
programmed over another digest and no inverse call draws a state the simulator already answered
a forward call at.

* `EdgesLe`, `PermExt`, `HashExt`: the forward calls the simulator holds stay, and a permutation
  and a hash in `Id` answer as the simulator's edges and as the cache of `H`.
* `mem_support_runS_hash`, `mem_support_runS_perm`: a call is held after it is made, and what
  was held before stays.
* `frozen`: a computation of calls of `H` and of forward calls of the permutation (`HPSpec`)
  returns what it returns in `Id` over any hash and permutation that answer as the oracles do at
  its end.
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
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α β : Type}

/-! ## What the oracles hold -/

/-! ## The edges -/

/-! ## A call of `H` and a forward call of the permutation -/

/-- **A call of `H` in the run**: the simulator is untouched, the cache keeps what it held, and
holds the answer. -/
theorem mem_support_runS_hash {data : Bytes} {σ : RomSim} {c : RomCache}
    {z : (Digest320 × RomSim) × RomCache} (hz : z ∈ support (runS (lazyOps.hash data) σ c)) :
    z.1.2 = σ ∧ c ≤ z.2 ∧ z.2 (.inl (hKey data)) = some (digest320Equiv z.1.1) := by
  rw [runS_hash, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨hle, hat, -⟩ := Common.roStep_support (hs := HFS) (.inl (hKey data)) c hr
  refine ⟨rfl, hle, ?_⟩
  rw [hat, digest320Equiv.apply_symm_apply]

omit [ZkLayoutFacts] in
/-- **A forward call of the permutation in the run**: the simulator keeps every forward call it
answered and holds the answer, and the cache keeps what it held. -/
theorem mem_support_runS_perm {x : KeccakState} {σ : RomSim} {c : RomCache}
    {z : (KeccakState × RomSim) × RomCache} (hz : z ∈ support (runS (lazyOps.perm x) σ c)) :
    EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∃ y, Common.forwardLookup z.1.2.edges (state320Equiv x) = some y ∧
        z.1.1 = state320Equiv.symm y := by
  have hz' : z ∈ support (runS (liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))) σ c) := hz
  rw [runS_query_inl] at hz'
  have hc := Common.le_of_mem_support_run _ c hz'
  have h1 := Common.fst_mem_support_of_mem_support_rom hz'
  simp only [toRSpec, RpmVcv.mapQ, simulateQ_map, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map, support_map,
    Set.mem_image] at h1
  obtain ⟨p, hp, hpz⟩ := h1
  obtain ⟨h2, h3⟩ := simulator2_forward_support _ σ hp
  rw [← hpz]
  exact ⟨h3, hc, p.1, h2, rfl⟩

/-! ## Computations of calls of `H` and of forward calls of the permutation -/

/-- The two calls in the game. -/
def hpImplL : QueryImpl HPSpec (OracleComp LSpec)
  | .inl data => lazyOps.hash data
  | .inr x => lazyOps.perm x

/-- The two calls in `Id`, a hash and a permutation given. -/
def hpImplId (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) : QueryImpl HPSpec Id
  | .inl data => H data
  | .inr x => π x

/-- A computation of the two calls, in the game. -/
def hpGame (X : OracleComp HPSpec α) : OracleComp LSpec α := simulateQ hpImplL X

/-- A computation of the two calls, in `Id`. -/
def hpId (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (X : OracleComp HPSpec α) :
    Id α :=
  simulateQ (hpImplId H π) X

/-- `hpGame` of `pure` is `pure`. -/
theorem hpGame_pure (a : α) : hpGame (pure a : OracleComp HPSpec α) = pure a := by
  simp [hpGame]

/-- `hpGame` commutes with `bind`. -/
theorem hpGame_bind (X : OracleComp HPSpec α) (f : α → OracleComp HPSpec β) :
    hpGame (X >>= f) = hpGame X >>= fun a ↦ hpGame (f a) := by
  simp [hpGame]

/-- In the game, `hpPerm x` is the game's `π` call. -/
theorem hpGame_perm (x : KeccakState) : hpGame (hpPerm x) = lazyOps.perm x := by
  simp [hpGame, hpPerm, hpImplL]

/-- `hpId` of `pure` is `pure`. -/
theorem hpId_pure (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (a : α) :
    hpId H π (pure a : OracleComp HPSpec α) = pure a := by
  simp [hpId]

/-- `hpId` commutes with `bind`. -/
theorem hpId_bind (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)
    (X : OracleComp HPSpec α) (f : α → OracleComp HPSpec β) :
    hpId H π (X >>= f) = hpId H π X >>= fun a ↦ hpId H π (f a) := by
  simp [hpId]

/-- A call in the run: the oracles keep what they held, and every hash and permutation in `Id`
that answer as they do then give the call's answer. -/
theorem mem_support_runS_hpImplL (t : HPSpec.Domain) {σ : RomSim} {c : RomCache}
    {z : (HPSpec.Range t × RomSim) × RomCache} (hz : z ∈ support (runS (hpImplL t) σ c)) :
    EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧ ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
      HashExt z.2 H → PermExt z.1.2 π → hpImplId H π t = z.1.1 := by
  rcases t with data | x
  · obtain ⟨h1, h2, h3⟩ := mem_support_runS_hash (data := data) hz
    refine ⟨by rw [h1]; exact EdgesLe.refl _, h2, fun H π hH _ ↦ ?_⟩
    exact (hH data _ h3).trans (digest320Equiv.symm_apply_apply _)
  · obtain ⟨h1, h2, y, h3, h4⟩ := mem_support_runS_perm (x := x) hz
    exact ⟨h1, h2, fun H π _ hπ ↦ (hπ x y h3).trans h4.symm⟩

/-- **A computation of calls of `H` and of forward calls of the permutation, in the run**: the
oracles keep what they held, and the computation returns what it returns in `Id` over every hash
and permutation that answer as the oracles do at its end. -/
theorem frozen (X : OracleComp HPSpec α) : ∀ (σ : RomSim) (c : RomCache),
    ∀ z ∈ support (runS (hpGame X) σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
        HashExt z.2 H → PermExt z.1.2 π → hpId H π X = z.1.1 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro σ c z hz
    simp only [hpGame_pure, runS_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨EdgesLe.refl _, le_rfl, fun H π _ _ ↦ hpId_pure H π a⟩
  | query_bind t k ih =>
    intro σ c w hw
    simp only [hpGame, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at hw
    rw [runS_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    obtain ⟨he, hc, hfr⟩ := ih z.1.1 z.1.2 z.2 w hw
    obtain ⟨he', hc', hstep⟩ := mem_support_runS_hpImplL t hz
    refine ⟨he'.trans he, hc'.trans hc, fun H π hH hπ ↦ ?_⟩
    have h1 := hstep H π (hH.mono hc) (hπ.mono he)
    have h2 := hfr H π hH hπ
    simp only [hpId, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at h2 ⊢
    rw [← h2, ← h1]
    rfl

end LeanPcs.Zk.Masked

end
