-- New here: the deployed prover reporting its degenerate runs makes the deployed prover's proof.
module

public import Membership.Zk.Compose.Real.Pieces

/-!
# The reporting prover's proof

With the tree hash and the permutation functions (the oracles `pure`), the reports of `proveCellsHF` are values
(`oodBad_pure`, `openBad_pure`), and its proof is `proveCellsH`'s (**`fst_proveCellsHF_pure`**), in any monad: the
reports change no draw. So at a permutation fixed from the start (`atPerm`; the provers there, `atPerm_deployedF`,
`atPerm_maskedRpm`), the deployed game is the reporting one's
first output (`fst_atPerm_deployedGameF`), the first half of `DeployedCoupled`; what is left of it is the coupling
(`DeployedCoupling`), which follows from the provers' (`ProverCoupling`, `deployedCoupling_of`):
**`realClosePre_of_provers`**: `RealClosePre` from `ProverCoupling` and `DeployedBad`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanVM.Prover (grindTries)

variable {m : Type → Type} [Monad m] [LawfulMonad m] (h : List UInt8 → Digest320) (p : KeccakState → KeccakState)

/-- `pure` from `Id` as a monad morphism. -/
theorem idPure_bind {α β : Type} (x : Id α) (f : α → Id β) :
    (pure (x >>= f).run : m β) = (pure x.run : m α) >>= fun a ↦ pure (f a).run := by
  rw [pure_bind]
  rfl

/-- With a pure permutation, `oodBad` is the value of its run in `Id`. -/
theorem oodBad_pure {shape : LeanPcs.Shape} (c : Committed shape) :
    oodBad (m := m) (fun x ↦ pure (p x)) c = pure (oodBad (m := Id) p c).run := by
  have e := LeanPcs.Natural.oodPointWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p shape c.commitment.root
  unfold oodBad
  rw [show (fun x ↦ (pure (p x) : m KeccakState)) = fun x ↦ pure (Id.run (p x)) from rfl, ← e, pure_bind]
  rfl

/-- With pure oracles, `openBad` is the value of its run in `Id`. -/
theorem openBad_pure {shape : LeanPcs.Shape} {k : Nat} (c : Committed shape) (point : Vector E shape.n)
    (dataPoint : Vector E k) (proof : Spec.Bytes) :
    openBad (m := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) c point dataPoint proof =
      pure (openBad (m := Id) h p c point dataPoint proof).run := by
  have e := LeanPcs.verifyFoldsH_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p shape c.commitment (c.claimAt point) proof
  unfold openBad
  rw [show (fun x ↦ (pure (p x) : m KeccakState)) = fun x ↦ pure (Id.run (p x)) from rfl,
    show (fun x ↦ (pure (h x) : m Digest320)) = fun x ↦ pure (Id.run (h x)) from rfl, ← e, pure_bind]
  rfl

/-- **The reporting prover's proof is the deployed prover's**, at functions for the oracles. -/
theorem fst_proveCellsHF_pure (draw : UInt64 → Nat → m (List K)) (index : Index) (statement : Statement)
    (cells : Array K) :
    Prod.fst <$> proveCellsHF (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) draw index statement cells =
      proveCellsH (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) draw index statement cells := by
  unfold proveCellsHF proveCellsHFAt proveCellsHFG deployedWTbl deployedTTbl proveCellsH wMasksWith tMasksWith
  simp only [oodBad_pure, openBad_pure, map_bind, pure_bind, bind_assoc, bind_map_left]
  repeat' (first
    | (refine bind_congr fun _ ↦ ?_)
    | (split <;> simp_all only [map_bind, map_pure]))

section Natural

variable {m' n' : Type → Type} [Monad m'] [Monad n'] [LawfulMonad m'] [LawfulMonad n']
  (φ : ∀ {α : Type}, m' α → n' α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m' α) (f : α → m' β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m' Digest320) (π : KeccakState → m' KeccakState)

include hpure hbind

theorem oodBad_natural {shape : LeanPcs.Shape} (c : Committed shape) :
    φ (oodBad π c) = oodBad (fun x ↦ φ (π x)) c := by
  simp only [oodBad, hbind, hpure, LeanPcs.Natural.oodPointWith_natural φ hpure hbind]

theorem openBad_natural {shape : LeanPcs.Shape} {k : Nat} (c : Committed shape) (point : Vector E shape.n)
    (dataPoint : Vector E k) (proof : Spec.Bytes) :
    φ (openBad H π c point dataPoint proof) = openBad (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) c point dataPoint proof := by
  simp only [openBad, hbind, hpure, LeanPcs.verifyFoldsH_natural φ hpure hbind]

/-- **A monad morphism commutes with the reporting prover.** -/
theorem proveCellsHF_natural (draw : UInt64 → Nat → m' (List K)) (index : Index) (statement : Statement)
    (cells : Array K) :
    φ (proveCellsHF H π draw index statement cells) =
      proveCellsHF (fun x ↦ φ (H x)) (fun y ↦ φ (π y)) (fun s c ↦ φ (draw s c)) index statement cells := by
  unfold proveCellsHF proveCellsHFAt proveCellsHFG deployedWTbl deployedTTbl wMasksWith tMasksWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | (refine congrArg (Functor.map _) ?_)
    | split
    | (simp only [hbind, hpure, PcsUse.Honest.forIn_natural φ hpure hbind,
        LeanPcs.Prover.commitH_natural φ hpure hbind, Membership.Completeness.initWith_natural φ hpure hbind,
        Membership.Completeness.sampleWith_natural φ hpure hbind,
        Membership.Completeness.verifyWith_natural φ hpure hbind,
        LeanPcs.Prover.proveH_natural φ hpure hbind, oodBad_natural φ hpure hbind,
        openBad_natural φ hpure hbind, Membership.Completeness.map_natural' φ hpure hbind]))

end Natural

/-! ## At a fixed permutation -/

/-- A game of the model at a fixed permutation, as a monad morphism. -/
theorem atPerm_bind (σ : Equiv.Perm KeccakState) {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) :
    atPerm σ (x >>= f) = atPerm σ x >>= fun a ↦ atPerm σ (f a) := by
  unfold atPerm
  rw [Rpm.toOracleComp_bind, simulateQ_bind]

/-- At a fixed permutation, `pure` stays `pure`. -/
theorem atPerm_pure (σ : Equiv.Perm KeccakState) {α : Type} (a : α) : atPerm σ (pure a : Rpm.Comp α) = pure a := by
  unfold atPerm
  rw [Rpm.toOracleComp_pure, simulateQ_pure]

/-- Running at a fixed permutation commutes with `map`. -/
theorem atPerm_map (σ : Equiv.Perm KeccakState) {α β : Type} (f : α → β) (x : Rpm.Comp α) :
    atPerm σ (f <$> x) = f <$> atPerm σ x := by
  unfold atPerm
  rw [Rpm.toOracleComp_map, simulateQ_map]

theorem atPerm_queryPermutation (σ : Equiv.Perm KeccakState) (x : KeccakState) :
    atPerm σ (Rpm.queryPermutation x) = pure (σ x) := by
  simp [atPerm, Common.queryPermutation, Common.fixedPermutationOracles]

theorem atPerm_shake (σ : Equiv.Perm KeccakState) (data : List UInt8) :
    atPerm σ (LeanPcs.shake256_320With Rpm.queryPermutation data) =
      pure (LeanPcs.shake256_320With (M := Id) (fun x ↦ σ x) data).run := by
  rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a)
    (fun x f ↦ atPerm_bind σ x f)]
  have e := LeanPcs.Natural.shake256_320With_natural (m := Id) (n := ProbComp) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) (fun x ↦ σ x) data
  rw [show (fun x ↦ atPerm σ (Rpm.queryPermutation x)) = fun x ↦ (pure (Id.run (σ x)) : ProbComp KeccakState)
    from funext (atPerm_queryPermutation σ), ← e]

/-- **At a fixed permutation, the reporting prover's proof is the deployed prover's.** -/
theorem fst_atPerm_deployedF (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    Prod.fst <$> atPerm σ (deployedF st w) = atPerm σ (Security.Membership.honestProof st w) := by
  have hS : (fun x ↦ atPerm σ (LeanPcs.shake256_320With Rpm.queryPermutation x)) =
      fun x ↦ pure (LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run := funext (atPerm_shake σ)
  have hP : (fun x ↦ atPerm σ (Rpm.queryPermutation x)) = fun x ↦ pure (σ x) := funext (atPerm_queryPermutation σ)
  rw [deployedF, proveCellsHF_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a) (fun x f ↦ atPerm_bind σ x f),
    Security.Membership.honestProof, proveWith, proveIndexWith, proveCellsWith_eq_proveCellsH,
    proveCellsH_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a) (fun x f ↦ atPerm_bind σ x f), hS, hP]
  exact fst_proveCellsHF_pure _ _ _ _ _ _

/-- **At a fixed permutation, the deployed game is the reporting one's first output.** -/
theorem fst_atPerm_deployedGameF (σ : Equiv.Perm KeccakState) {γ : Type} (pre : Rpm.Comp γ)
    (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool) :
    Prod.fst <$> atPerm σ (deployedGameF pre sel dec) = atPerm σ (deployedGame pre sel dec) := by
  simp only [deployedGameF, deployedGame, atPerm_bind, map_bind]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · dsimp only
    rw [atPerm_pure, atPerm_pure, map_pure]
  · dsimp only
    rw [atPerm_bind, atPerm_bind, ← fst_atPerm_deployedF σ st w, map_bind, bind_map_left]
    refine bind_congr fun pb ↦ ?_
    rw [atPerm_map, Functor.map_map]
    exact id_map _

/-- The first conjunct of `DeployedCoupled`. -/
theorem prEvent_atPerm_deployedGameF (σ : Equiv.Perm KeccakState) {γ : Type} (pre : Rpm.Comp γ)
    (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool) :
    Pr{let z ← atPerm σ (deployedGameF pre sel dec)}[z.1 = true] =
      Pr{let b ← atPerm σ (deployedGame pre sel dec)}[b = true] := by
  rw [← fst_atPerm_deployedGameF σ pre sel dec, prEvent_map]

/-- **The deployed prover's coupling, what is left of `DeployedCoupled`**: at every permutation fixed from the start,
the reporting deployed game and the masked game are coupled with the same bit off the reported runs. -/
def DeployedCoupling : Prop :=
  ∀ {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool)
    (σ : Equiv.Perm KeccakState),
    OracleComp.ProgramLogic.Relational.RelTriple (atPerm σ (deployedGameF pre sel dec))
      (atPerm σ (maskedGame pre sel dec)) fun z b ↦ z.2 = true ∨ z.1 = b

/-- `DeployedCoupling` implies `DeployedCoupled`. -/
theorem deployedCoupled_of (h : DeployedCoupling) : DeployedCoupled := fun pre sel dec σ ↦
  ⟨prEvent_atPerm_deployedGameF σ pre sel dec, h pre sel dec σ⟩

/-- **The first step, from the deployed prover's coupling at every fixed permutation and its bad runs.** -/
theorem realClosePre_of_coupling (hc : DeployedCoupling) (hb : DeployedBad) : RealClosePre :=
  realClosePre_of_parts (deployedCoupled_of hc) hb

/-- info: 'Membership.Zk.Compose.realClosePre_of_coupling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realClosePre_of_coupling

/-- **At a fixed permutation, the reporting deployed prover** is `proveCellsHF` with its oracles functions (`pure`)
and its draws the model's coins. -/
theorem atPerm_deployedF (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    atPerm σ (deployedF st w) =
      proveCellsHF (fun x ↦ pure (LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run) (fun x ↦ pure (σ x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) deployedIndex st
        (cells deployedIndex.circuit w) := by
  rw [deployedF, proveCellsHF_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a) (fun x f ↦ atPerm_bind σ x f),
    funext (atPerm_shake σ), funext (atPerm_queryPermutation σ)]

/-- **At a fixed permutation, `hybW1`'s masked prover** is `maskedProverWith` with its oracles functions (`pure`). -/
theorem atPerm_maskedRpm (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    atPerm σ (maskedRpm st w) =
      maskedProverWith (fun x ↦ pure (LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run) (fun x ↦ pure (σ x))
        (fun c ↦ atPerm σ c) st w := by
  rw [maskedRpm, maskedProverWith_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a)
    (fun x f ↦ atPerm_bind σ x f), funext (atPerm_shake σ), funext (atPerm_queryPermutation σ)]

/-- **The provers' coupling, what is left of `DeployedCoupling`**: at every permutation fixed from the start, the
reporting deployed prover and `hybW1`'s masked prover are coupled so that the masked one makes the deployed one's proof
(not refused) off the reported runs. -/
def ProverCoupling : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness),
    OracleComp.ProgramLogic.Relational.RelTriple (atPerm σ (deployedF st w)) (atPerm σ (maskedRpm st w))
      fun pb r ↦ pb.2 = true ∨ r = some pb.1

open OracleComp.ProgramLogic.Relational in
/-- **The games' coupling from the provers'**: the first phase and the decision run alike. -/
theorem deployedCoupling_of (h : ProverCoupling) : DeployedCoupling := by
  intro γ pre sel dec σ
  simp only [deployedGameF, maskedGame, atPerm_bind]
  refine relTriple_bind (relTriple_refl _) fun c c' hcc ↦ ?_
  cases hcc
  rcases sel c with _ | ⟨st, w⟩
  · dsimp only
    rw [atPerm_pure, atPerm_pure]
    exact relTriple_pure_pure (Or.inr rfl)
  · dsimp only
    rw [atPerm_bind, atPerm_bind]
    refine relTriple_bind (h σ st w) fun pb r hpr ↦ ?_
    rw [atPerm_map, ← id_map (atPerm σ (orFalse (dec c) r))]
    refine relTriple_map ?_
    rcases hpr with hb | hr
    · exact relTriple_post_const fun _ _ ↦ Or.inl hb
    · subst hr
      exact relTriple_post_mono (relTriple_refl _) fun x y hxy ↦ Or.inr hxy

/-- **The first step, from the provers' coupling at every fixed permutation and the deployed prover's bad runs.** -/
theorem realClosePre_of_provers (hc : ProverCoupling) (hb : DeployedBad) : RealClosePre :=
  realClosePre_of_coupling (deployedCoupling_of hc) hb

/-- info: 'Membership.Zk.Compose.realClosePre_of_provers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realClosePre_of_provers

/-- info: 'Membership.Zk.Compose.prEvent_atPerm_deployedGameF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prEvent_atPerm_deployedGameF

/-- info: 'Membership.Zk.Compose.fst_proveCellsHF_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fst_proveCellsHF_pure

end Membership.Zk.Compose

end
