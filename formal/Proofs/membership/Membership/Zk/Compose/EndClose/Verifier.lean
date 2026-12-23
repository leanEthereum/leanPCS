-- New here: on the honest run of `hybT2`, the verifier recomputes the prover's challenges.
module

public import Membership.Zk.Compose.EndClose.Run

/-!
# The verifier recomputes the prover's challenges

In the two-oracle random-oracle model the indifferentiability simulator answers a forward call it answered before as
before, and a run of forward calls, calls of `H`, coins, programming and records of leaves keeps every forward call it
held (`fwd_edgesLe`). After the first phase, the honest run of `hybT2` up to the verifier's claims makes only such
calls (`T`'s Merkle-lazy commitment among them, `lazyCommit_fwd`), so the verifier's chain, which calls `π` at the
prover's inputs, finds the prover's `α` and `s` (`LazyOracle.frozen`, `Completeness.verifyWith_spec`):

* **`verifier_agrees`**: where the verifier returns claims, they are `claimsAt` at the prover's `α`, `s` and the
  revealed values (some `t`, `r`);
* **`honestChallenges_of`**: `HonestChallenges` from `HonestAccepts`, the statement that the verifier accepts the
  honest stream, `α ∉ alphaBad` and `s ∉ K`, but rarely.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## Runs of forward calls -/

/-- **The calls of a run with no inverse call**: coins, `H`, forward calls of `π`, programming, records of leaves. -/
abbrev FSpec := unifSpec + ((Spec.Bytes →ₒ Digest320) + ((KeccakState →ₒ KeccakState) +
  (((Spec.Bytes × Digest320) →ₒ Unit) + (List Spec.Bytes →ₒ Unit))))

/-- The calls of `FSpec` in the game. -/
def fImpl : QueryImpl FSpec (OracleComp LSpec)
  | .inl n => liftM (LSpec.query (.inl (.inl n)))
  | .inr (.inl data) => lazyOps.hash data
  | .inr (.inr (.inl x)) => lazyOps.perm x
  | .inr (.inr (.inr (.inl (data, digest)))) => lazyOps.program data digest
  | .inr (.inr (.inr (.inr leaves))) => lazyOps.note leaves

/-- A query of the model as one of `FSpec`: an inverse call stands for a forward one (no run here makes one). -/
def askF : (q : Rpm.Query) → OracleComp FSpec q.Answer
  | .coin n => liftM (FSpec.query (.inl n))
  | .permutation (.forward x) => liftM (FSpec.query (.inr (.inr (.inl x))))
  | .permutation (.inverse y) => liftM (FSpec.query (.inr (.inr (.inl y))))

/-- An environment's query as one of `FSpec`, an inverse call standing for a forward one. -/
def askEF : (t : ESpec.Domain) → OracleComp FSpec (ESpec.Range t)
  | .inl (.inl n) => liftM (FSpec.query (.inl n))
  | .inl (.inr (.inl data)) => liftM (FSpec.query (.inr (.inl data)))
  | .inl (.inr (.inr (.forward x))) => liftM (FSpec.query (.inr (.inr (.inl x))))
  | .inl (.inr (.inr (.inverse y))) => liftM (FSpec.query (.inr (.inr (.inl y))))
  | .inr (data, digest) => liftM (FSpec.query (.inr (.inr (.inr (.inl (data, digest))))))

/-- **The Merkle-lazy calls with no inverse call.** -/
def fOps : LazyOps (OracleComp FSpec) where
  hash data := liftM (FSpec.query (.inr (.inl data)))
  perm x := liftM (FSpec.query (.inr (.inr (.inl x))))
  lift c := c.interp askF
  env x := simulateQ askEF x
  program data digest := liftM (FSpec.query (.inr (.inr (.inr (.inl (data, digest))))))
  note leaves := liftM (FSpec.query (.inr (.inr (.inr (.inr leaves)))))

theorem fImpl_pure {α : Type} (a : α) : simulateQ fImpl (pure a : OracleComp FSpec α) = pure a := by
  simp

theorem fImpl_bind {α β : Type} (x : OracleComp FSpec α) (f : α → OracleComp FSpec β) :
    simulateQ fImpl (x >>= f) = simulateQ fImpl x >>= fun a ↦ simulateQ fImpl (f a) := by
  simp

theorem fImpl_liftCoins {α : Type} (c : Rpm.Coins α) :
    simulateQ fImpl (fOps.lift (Rpm.liftCoins c)) = lazyOps.lift (Rpm.liftCoins c) := by
  induction c with
  | pure a => simp [fOps, lazyOps, Rpm.liftCoins]
  | query n k ih =>
    have e1 : fOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (FSpec.query (.inl n)) >>= fun i ↦ fOps.lift (Rpm.liftCoins (k i)) := by
      simp only [fOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def, Rpm.Free.interp_bind,
        Rpm.Free.interp_ask, askF]
      rfl
    have e2 : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def, Rpm.Free.interp_bind,
        Rpm.Free.interp_ask, askL]
      rfl
    have hq : simulateQ fImpl (liftM (FSpec.query (.inl n)) : OracleComp FSpec (Fin (n + 1))) =
        liftM (LSpec.query (.inl (.inl n))) := by
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rfl
    rw [e1, e2, fImpl_bind, hq]
    exact bind_congr fun i ↦ ih i

section W

attribute [local instance] wZkLayout Membership.Zk.W.w_facts

theorem fImpl_hash (data : Spec.Bytes) : simulateQ fImpl (fOps.hash data) = lazyOps.hash data := by
  simp only [fOps, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

theorem fImpl_perm (x : KeccakState) : simulateQ fImpl (fOps.perm x) = lazyOps.perm x := by
  simp only [fOps, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

theorem fImpl_note (leaves : List Spec.Bytes) : simulateQ fImpl (fOps.note leaves) = lazyOps.note leaves := by
  simp only [fOps, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

/-- A planted tree's levels, with no inverse call. -/
theorem plantLevels_fwd (height : Nat) :
    simulateQ fImpl (plantLevels fOps height) = plantLevels lazyOps height := by
  simp only [plantLevels, fImpl_bind, fImpl_pure,
    LeanPcs.Natural.arrayMapM_natural (fun {β} (x : OracleComp FSpec β) ↦ simulateQ fImpl x) fImpl_pure fImpl_bind,
    LeanPcs.Prover.levelsH_natural (fun {β} (x : OracleComp FSpec β) ↦ simulateQ fImpl x) fImpl_pure fImpl_bind,
    fImpl_liftCoins, fImpl_hash]

/-- **The Merkle-lazy commitment makes no inverse call.** -/
theorem lazyCommit_fwd {k : Nat} (pick : Pick k) (logInvRate : Nat) :
    ∀ masks : List (Vector K (2 ^ (k + 2))),
      simulateQ fImpl (lazyCommit fOps pick logInvRate masks) = lazyCommit lazyOps pick logInvRate masks
  | [] => fImpl_pure _
  | masks :: rest => by
    simp only [lazyCommit]
    split
    · exact fImpl_pure _
    · split
      · simp only [fImpl_bind, plantLevels_fwd, fImpl_note, fImpl_perm,
          LeanPcs.Natural.oodPointWith_natural (fun {β} (x : OracleComp FSpec β) ↦ simulateQ fImpl x) fImpl_pure
            fImpl_bind]
        refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
        split
        · exact fImpl_pure _
        · exact lazyCommit_fwd pick logInvRate rest
      · exact fImpl_pure _

/-- One call of `FSpec` keeps every forward call the simulator holds. -/
theorem fImpl_step_edgesLe (t : FSpec.Domain) (σ : RomSim) (c : RomCache) :
    ∀ w ∈ support (runR (fImpl t) σ c), EdgesLe σ w.1.2 := by
  intro w hw
  rcases t with n | data | x | ⟨data, digest⟩ | leaves
  · have h : runR (fImpl (.inl n)) σ c = (fun i ↦ ((i, σ), c)) <$> $[0..n] := runS_coin n σ c
    rw [h, support_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact EdgesLe.refl _
  · rw [(mem_support_runR_hash (data := data) hw).1]
    exact EdgesLe.refl _
  · exact (mem_support_runR_perm (x := x) hw).1
  · have h : runR (fImpl (.inr (.inr (.inr (.inl (data, digest)))))) σ c =
        pure (((), σ), c.cacheQuery (.inl (hKey data)) (digest320Equiv digest)) := runS_program data digest σ c
    rw [h, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact EdgesLe.refl _
  · have h : runR (fImpl (.inr (.inr (.inr (.inr leaves))))) σ c = pure (((), σ), c) := runS_note leaves σ c
    rw [h, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact EdgesLe.refl _

/-- **A run with no inverse call keeps every forward call the simulator holds.** -/
theorem fwd_edgesLe {α : Type} (X : OracleComp FSpec α) :
    ∀ (σ : RomSim) (c : RomCache), ∀ z ∈ support (runR (simulateQ fImpl X) σ c), EdgesLe σ z.1.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro σ c z hz
    simp only [simulateQ_pure, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact EdgesLe.refl _
  | query_bind t k ih =>
    intro σ c z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact (fImpl_step_edgesLe t σ c w hw).trans (ih w.1.1 w.1.2 w.2 z hz)

/-- Coins keep the oracles' state. -/
theorem mem_support_runR_liftCoins {α : Type} {coins : Rpm.Coins α} {σ : RomSim} {c : RomCache}
    {w : (α × RomSim) × RomCache} (hw : w ∈ support (runR (lazyOps.lift (Rpm.liftCoins coins)) σ c)) :
    w.1.2 = σ ∧ w.2 = c := by
  have h : runR (lazyOps.lift (Rpm.liftCoins coins)) σ c = (fun a ↦ ((a, σ), c)) <$> coins.toProbComp :=
    runS_liftCoins coins σ c
  rw [h, support_map] at hw
  obtain ⟨a, -, rfl⟩ := hw
  exact ⟨rfl, rfl⟩

/-! ## The chain's calls as calls of `π` -/

/-- The chain's calls in an environment, in the game, are forward calls of `π`. -/
theorem embedE_sampleWith (ch : Chain) :
    embedE (ch.sampleWith envOps.perm) = hpGame (ch.sampleWith hpPerm) := by
  rw [Membership.Completeness.sampleWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind',
    Membership.Completeness.sampleWith_natural (fun {_} x ↦ hpGame x) hpGame_pure hpGame_bind]
  congr 1

theorem embedE_alphaE (statement : Statement) (indexCom wCom : Commitment) :
    embedE (alphaE statement indexCom wCom) = hpGame (do
      let chain ← Chain.initWith hpPerm (label indexCom statement)
      (chain.absorbAll [(rootHalves (digestBytes wCom.root)).1, (rootHalves (digestBytes wCom.root)).2,
        wCom.oodValue]).sampleWith hpPerm) := by
  rw [alphaE, embedE_bind', hpGame_bind,
    Membership.Completeness.initWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind',
    Membership.Completeness.initWith_natural (fun {_} x ↦ hpGame x) hpGame_pure hpGame_bind]
  have hp : (fun x ↦ embedE (envOps.perm x)) = fun x ↦ hpGame (hpPerm x) := by
    funext x
    rw [hpGame_perm]
    exact congrFun embedE_envOps_perm x
  rw [hp]
  exact bind_congr fun ch ↦ embedE_sampleWith _

theorem verifyL_hp (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (m : Mid)
    (revealed : List E) :
    verifyL statement index m revealed = hpGame (verifyWith hpPerm (indexComOf index) statement
      (streamOf m.wC.commitment m.tC.commitment revealed) deployedIndex.circuit.logRows) := by
  rw [verifyL, Membership.Completeness.verifyWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind',
    Membership.Completeness.verifyWith_natural (fun {_} x ↦ hpGame x) hpGame_pure hpGame_bind]
  congr 1

/-- A computation of forward calls in `Id`, the hash given, is the same over any hash. -/
theorem hpId_sampleWith (H : Spec.Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (ch : Chain) :
    hpId H π (ch.sampleWith hpPerm) = ch.sampleWith π := by
  rw [Membership.Completeness.sampleWith_natural (fun {_} x ↦ hpId H π x) (hpId_pure H π) (hpId_bind H π)]
  congr 1

theorem hpId_initWith (H : Spec.Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (label : Spec.Bytes) :
    hpId H π (Chain.initWith hpPerm label) = Chain.initWith π label := by
  rw [Membership.Completeness.initWith_natural (fun {_} x ↦ hpId H π x) (hpId_pure H π) (hpId_bind H π)]
  congr 1

theorem hpId_verifyWith (H : Spec.Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (index : Commitment)
    (statement : Statement) (stream : List E) (logRows : Nat) :
    hpId H π (verifyWith hpPerm index statement stream logRows) = verifyWith π index statement stream logRows := by
  rw [Membership.Completeness.verifyWith_natural (fun {_} x ↦ hpId H π x) (hpId_pure H π) (hpId_bind H π)]
  congr 1

end W

end Membership.Zk.Compose

end
