module

public import EipFormal
import Chain.Sound.Checks

/-!
# The end theorems for every guest

`genericClosed` uses the verifier circuit at any admitted capacity. The setup exists by its counts, and π2's
layout facts follow from the witness check. Only the specialization uses the list of deployments.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

open Spec Security Security.Middle

/-- `Setup.new` reads the root only for the layout's `fixed` and the IV. -/
theorem setup_new_root {c : Spec.VerifierCircuit.Circuit} {b : List UInt64} {sh y : Bytes} {st : Spec.Middle.Setup}
    (h : Spec.Middle.Setup.new c b sh y = some st) (x : Bytes) :
    Spec.Middle.Setup.new c b sh x = some (Middle.Proof.setupOf c b sh x) ∧ st = Middle.Proof.setupOf c b sh y := by
  obtain ⟨h1, h2, h3, rfl⟩ := Middle.Proof.setup_new c b h
  refine ⟨?_, rfl⟩
  rw [Middle.Proof.setup_new_eq]
  simp only [guard, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
  rfl

variable {k : Parameters} {p : LeanIsa.LeanIsaProgram} {c : Spec.VerifierCircuit.Circuit}
  {e : Spec.VerifierCircuit.Universal.PoolEncoding} {rate : Nat} {address : Vector UInt8 20}
  {nonzero : address.toList.any (· != 0) = true}

private theorem circuitIs_of {cap : Capacity} (ha : VerifierCircuit.Statement.Admitted p cap)
    (hc : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) cap = some (c, e)) (shape : Bytes) :
    CircuitIs (Middle.Statement.protocolOf p cap c e.serialize (bytecodeOf p) shape
      (Middle.Statement.honestProve p cap c (bytecodeOf p) shape)) cap :=
  ⟨ha, rfl, c, e, hc, rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

-- The copy blocks are identical at both roots.
attribute [local irreducible] Middle.Statement.copyLists in
/-- The layout check at the released root gives M's layout at every root. -/
theorem middleIs_of (size : p.logSize ≤ 27) (ha : VerifierCircuit.Statement.Admitted p k.capacity)
    (hc : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) k.capacity = some (c, e))
    (length : k.data.shape.length ≤ 2 ^ 16) (facts : ReleaseFacts k p c) :
    MiddleIs (deploymentOf k p c e.serialize rate address nonzero).toProtocol k c e.serialize where
  verifier := rfl
  size := size
  length := length
  setup root := by
    have setup := (Middle.Proof.counts_universal ha size hc).setup_new (bytecodeOf_length p) k.data.shape
    refine ⟨_, setup _, ?_⟩
    unfold layoutAt
    rw [← facts.setup _ (setup _)]
    rfl
  digest := facts.digest

/-- The builder's circuit and M's release checks give the deployed protocol and prover. -/
theorem deployed_of (size : p.logSize ≤ 27) (ha : VerifierCircuit.Statement.Admitted p k.capacity)
    (hc : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) k.capacity = some (c, e))
    (length : k.data.shape.length ≤ 2 ^ 16) (facts : ReleaseFacts k p c) :
    Deployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) k where
  circuit := circuitIs_of ha hc _
  middle c' e' h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hc))
    exact middleIs_of size ha hc length facts
  honest c' e' h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hc))
    rfl
  compiled _ _ := rfl
  fixedRoot := rfl
  release := ⟨rfl, rfl⟩

/-- The released commitments and the checked layouts identify the constants of the games. -/
theorem model_of (hc : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) k.capacity = some (c, e))
    (facts : ReleaseFacts k p c) (witness : ∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true)
    (hd : Deployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) k) :
    ModelIsDeployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) := by
  refine ⟨facts.programIv, ?_, fun fold ↦ ?_⟩
  · obtain ⟨st, href, -⟩ := (hd.middle c e hc).setup Middle.Statement.refRoot
    obtain ⟨hnew, rfl⟩ := setup_new_root href k.data.layout.fixed
    have root := facts.fixedRoot _ hnew
    dsimp only [deploymentOf, Middle.Statement.protocolOf] at href ⊢
    rw [href]
    exact root
  · dsimp only
    rw [instanceAt_eq hd]
    have check := ((Bool.and_eq_true _ _).mp (witness fold)).1
    have layout := Pi2.Sound.layoutCheck_spec (Chain.Target.setupCheck_spec
      (T := target k fold) (st := ⟨k.data.fixedRoot, k.release.sigma fold, []⟩) check).2.1
    exact ⟨facts.sigma fold, layout.fold, layout.calls, layout.reads⟩

/-- **The end theorems for every bounded guest** and each release satisfying its checks. -/
theorem genericClosed : GenericClosed where
  leanPcs := leanPcs_holds
  membership := membership_holds
  stock := stock_holds
  admitted := admittedMax
  fitsMax := fitsMax
  middle p cap size ha := by
    obtain ⟨c, e, hc, -⟩ := VerifierCircuit.Proof.circuitCorrectU p cap ha
    refine ⟨c, e, hc, fun shape length ↦ ?_⟩
    exact middleTheorems (circuitIs_of ha hc shape) hc
      ⟨rfl, size, Middle.Proof.counts_universal ha size hc, length⟩ rfl
  chain _ _ _ _ _ _ _ size ha hc length facts contracts views witness witnessUniform :=
    have hd := deployed_of size ha hc length facts
    chain_holds
      { model := model_of hc facts witness hd
        contracts := contracts
        views := views
        deployed := hd
        witness := witness
        witnessUniform := witnessUniform }

/-- Published deployments supply the size bounds from their layouts and the contract proof from `Class`. -/
theorem GenericClosed.specialize (g : GenericClosed) (k : Class) : Closed k where
  leanPcs := g.leanPcs
  membership := g.membership
  stock _ _ _ _ _ _ := g.stock _
  middle p c e rate address nonzero facts := by
    rw [middleExtractor_eq (d := deploymentOf k p c e.serialize rate address nonzero) facts.circuit]
    obtain ⟨c', e', hc, middle⟩ := g.middle p k.capacity facts.size facts.admitted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans facts.circuit))
    exact middle k.data.shape facts.shape
  chain p c e rate address nonzero facts views witness witnessUniform := by
    obtain ⟨st, hnew, hlay⟩ := facts.setup
    have sizes := middleCounts_of facts.toMiddleFacts
    refine g.chain k p c e rate address nonzero sizes.size facts.admitted facts.circuit
      sizes.shape ?_ k.contracts views witness witnessUniform
    exact ⟨facts.digest, fun _ h ↦ (Option.some.inj (h.symm.trans hnew)) ▸ hlay, facts.fixedRoot,
      facts.programIv, fun fold ↦ (facts.release fold).1⟩

/-- **The end theorems at each deployment**, each part from its own hypotheses. -/
theorem closed (k : Class) : Closed k := genericClosed.specialize k

end EipFormal

end
