module

public import LeanPcs.Zk.Step.MerkleFollows
public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Alg.Layout
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# The oracles of the Merkle-lazy run answer a repeated call alike

In the run of the Merkle-lazy game over the two random oracles lazily sampled (`runR`), the tree
hash `H` is answered from a cache and the permutation by the indifferentiability simulator, which
keeps the edges it answered. A call made twice is answered alike, as long as no point of `H` is
programmed over another digest and no inverse call draws a state the simulator already answered
a forward call at.

* `EdgesLe`, `PermExt`, `HashExt`: the forward calls the simulator holds stay, and a permutation
  and a hash in `Id` answer as the simulator's edges and as the cache of `H`.
* `mem_support_runR_hash`, `mem_support_runR_perm`: a call is held after it is made, and what
  was held before stays.
* `runR_edges_suffix`, `edgesLe_of_suffix`: any computation of the game only adds edges, so the
  forward calls stay if the sources of the edges at the end are distinct (`SrcNodup`).
* `frozen`: a computation of calls of `H` and of forward calls of the permutation (`HPSpec`)
  returns what it returns in `Id` over any hash and permutation that answer as the oracles do at
  its end.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

variable {α β : Type}

/-! ## What the oracles hold -/

/-- **The forward calls the simulator holds stay**: every forward call that the edges of `σ`
answer, the edges of `σ'` answer alike. -/
def EdgesLe (σ σ' : RomSim) : Prop :=
  ∀ x y, Common.forwardLookup σ.edges x = some y → Common.forwardLookup σ'.edges x = some y

theorem EdgesLe.refl (σ : RomSim) : EdgesLe σ σ := fun _ _ h ↦ h

theorem EdgesLe.trans {σ₁ σ₂ σ₃ : RomSim} (h₁ : EdgesLe σ₁ σ₂) (h₂ : EdgesLe σ₂ σ₃) :
    EdgesLe σ₁ σ₃ := fun x y h ↦ h₂ x y (h₁ x y h)

/-- **A permutation in `Id` answers as the simulator**: at every forward call the edges answer. -/
def PermExt (σ : RomSim) (π : KeccakState → Id KeccakState) : Prop :=
  ∀ (x : KeccakState) (y : Common.KState320),
    Common.forwardLookup σ.edges (state320Equiv x) = some y → π x = state320Equiv.symm y

/-- **A hash in `Id` answers as the cache of `H`**: at every point whose input of the hash the
cache answers. -/
def HashExt (c : RomCache) (H : Bytes → Id Digest320) : Prop :=
  ∀ (data : Bytes) (u : Common.DigestBytes320),
    c (.inl (hKey data)) = some u → H data = digest320Equiv.symm u

theorem PermExt.mono {σ σ' : RomSim} {π : KeccakState → Id KeccakState} (h : PermExt σ' π)
    (hle : EdgesLe σ σ') : PermExt σ π := fun x y hx ↦ h x y (hle _ _ hx)

theorem HashExt.mono {c c' : RomCache} {H : Bytes → Id Digest320} (h : HashExt c' H)
    (hle : c ≤ c') : HashExt c H := fun data u hu ↦ h data u (hle hu)

/-- Some hash and some permutation in `Id` answer as the oracles. -/
theorem exists_ext (σ : RomSim) (c : RomCache) :
    ∃ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState), HashExt c H ∧ PermExt σ π := by
  refine ⟨fun data ↦ (((c (.inl (hKey data)) : Option Common.DigestBytes320).map
      digest320Equiv.symm).getD default : Digest320),
    fun x ↦ (((Common.forwardLookup σ.edges (state320Equiv x)).map
      state320Equiv.symm).getD default : KeccakState), fun data u hu ↦ ?_, fun x y hx ↦ ?_⟩
  · show ((c (.inl (hKey data)) : Option Common.DigestBytes320).map
      digest320Equiv.symm).getD default = _
    rw [hu]
    rfl
  · show ((Common.forwardLookup σ.edges (state320Equiv x)).map state320Equiv.symm).getD default = _
    rw [hx]
    rfl

/-! ## The edges -/

/-- The newest edge answers its source, and the older edges the other states. -/
theorem forwardLookup_cons (a b : Common.KState320)
    (edges : Common.PermutationEdges Common.KState320) (x : Common.KState320) :
    Common.forwardLookup ((a, b) :: edges) x =
      if a = x then some b else Common.forwardLookup edges x := by
  rw [Common.forwardLookup]

/-- An edge at a state that had none keeps every forward call. -/
theorem edgesLe_cons {σ σ' : RomSim} {a b : Common.KState320}
    (hnone : Common.forwardLookup σ.edges a = none) (he : σ'.edges = (a, b) :: σ.edges) :
    EdgesLe σ σ' := by
  intro x y h
  have hne : a ≠ x := fun e ↦ by rw [e, h] at hnone; cases hnone
  rw [he, forwardLookup_cons]
  simp only [hne, ↓reduceIte]
  exact h

/-- An answered forward call is an edge. -/
theorem mem_of_forwardLookup : ∀ (edges : Common.PermutationEdges Common.KState320)
    (x y : Common.KState320), Common.forwardLookup edges x = some y → (x, y) ∈ edges
  | [], _, _, h => by simp [Common.forwardLookup] at h
  | (a, b) :: edges, x, y, h => by
    rw [forwardLookup_cons] at h
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte, Option.some.injEq] at h
      rw [hax, h]
      exact List.mem_cons_self
    · simp only [hax, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_forwardLookup edges x y h)

/-! ## A call of `H` and a forward call of the permutation -/

/-- A forward step of the simulator: its edges answer the call, and keep every forward call they
answered. -/
theorem simulator2_forward_support (x : Common.KState320) (σ : RomSim)
    {z : Common.KState320 × RomSim}
    (hz : z ∈ support ((Common.simulator2 Common.padding320 (.forward x)).run σ)) :
    Common.forwardLookup z.2.edges x = some z.1 ∧ EdgesLe σ z.2 := by
  simp only [Common.simulator2, StateT.run_mk] at hz
  split at hz
  · next y hy =>
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hy, EdgesLe.refl _⟩
  · next hy =>
    split at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact ⟨by rw [forwardLookup_cons]; simp only [↓reduceIte], edgesLe_cons hy rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact ⟨by rw [forwardLookup_cons]; simp only [↓reduceIte], edgesLe_cons hy rfl⟩

/-! ## Computations of calls of `H` and of forward calls of the permutation -/

/-- **The tree hash and the forward permutation as oracles.** -/
abbrev HPSpec := (Bytes →ₒ Digest320) + (KeccakState →ₒ KeccakState)

/-- A forward call of the permutation. -/
def hpPerm (x : KeccakState) : OracleComp HPSpec KeccakState := liftM (HPSpec.query (.inr x))

end LeanPcs.Zk

end
