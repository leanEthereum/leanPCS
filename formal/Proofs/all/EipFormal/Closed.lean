module

public import EipFormal

/-!
# The end theorems at a deployment

The proof of `Closed` (`EipFormal/Statement.lean`) at each deployment. M's deployment at the capacity
(`deploymentOf`) has the facts of `Deployed` from the facts of M's circuit and setup (`deployed_of`), and the
release's constants are the games' from the facts of the release (`model_of`). `EipFormal.Xmss` is the instance.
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
  have hnew : Spec.Middle.Setup.new c b sh x =
      (do
        guard (b.length = 2 ^ Spec.Middle.bits b.length)
        guard (c.ports.size = Spec.Middle.inputPorts + 3 * (Spec.Middle.bits b.length + 1))
        guard (c.shuffles.all fun s ↦ s.src.length = s.dst.length)
        pure (Middle.Proof.setupOf c b sh x)) := rfl
  rw [hnew]
  simp only [guard, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
  rfl

variable {k : Class} {p : LeanIsa.LeanIsaProgram} {c : Spec.VerifierCircuit.Circuit}
  {e : Spec.VerifierCircuit.Universal.PoolEncoding} {rate : Nat} {address : Vector UInt8 20}
  {nonzero : address.toList.any (· != 0) = true}

theorem middleIs_of (facts : MiddleFacts k p c e) :
    MiddleIs (deploymentOf k p c e.serialize rate address nonzero).toProtocol k c e.serialize where
  verifier := rfl
  wellFormed := facts.wellFormed
  setup root := by
    obtain ⟨st, hnew, hlay⟩ := facts.setup
    obtain ⟨hx, rfl⟩ := setup_new_root hnew (Spec.LeanPcs.digestBytes root.root)
    refine ⟨_, hx, ?_⟩
    unfold layoutAt
    rw [← hlay]
    rfl
  digest := facts.digest

theorem deployed_of (facts : MiddleFacts k p c e) :
    Deployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) k where
  circuit := ⟨facts.admitted, rfl, c, e, facts.circuit, rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  middle c' e' h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans facts.circuit))
    exact middleIs_of facts
  honest c' e' h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans facts.circuit))
    rfl
  compiled _ _ := rfl
  fixedRoot := rfl
  release := ⟨rfl, rfl⟩

theorem model_of (facts : Facts k p c e)
    (hd : Deployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) k) :
    ModelIsDeployed (deploymentOf k p c e.serialize rate address nonzero) (releaseOf k) := by
  refine ⟨facts.programIv, ?_, fun fold ↦ ?_⟩
  · obtain ⟨st, hnew, -⟩ := facts.setup
    have hroot := facts.fixedRoot st hnew
    obtain ⟨href, rfl⟩ := setup_new_root hnew (Spec.LeanPcs.digestBytes Middle.Statement.refRoot.root)
    dsimp only [deploymentOf, Middle.Statement.protocolOf]
    rw [href]
    exact hroot
  · dsimp only
    rw [instanceAt_eq hd]
    exact facts.release fold

/-- The facts of M's circuit and setup give its sizes. -/
theorem middleCounts_of (facts : MiddleFacts k p c e) : MiddleCounts k p c e := by
  obtain ⟨st, hnew, hlay⟩ := facts.setup
  obtain ⟨hsize, hcounts, hshape⟩ := counts_data k.mem facts.wellFormed hnew (by rw [hlay])
  exact ⟨facts.circuit, facts.admitted, hsize, hcounts, hshape⟩

/-- **The end theorems at each deployment**, each part from its own hypotheses. -/
theorem closed (k : Class) : Closed k where
  leanPcs := leanPcs_holds
  membership := membership_holds
  stock _ _ _ _ _ _ := stock_holds _
  middle p c e rate address nonzero facts := by
    rw [middleExtractor_eq (d := deploymentOf k p c e.serialize rate address nonzero) facts.circuit]
    exact middleTheorems ⟨facts.admitted, rfl, c, e, facts.circuit, rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩ facts.circuit
      ⟨rfl, facts.size, facts.counts, facts.shape⟩ rfl
  chain _ _ _ _ _ _ facts views witness witnessUniform :=
    have hd := deployed_of facts.toMiddleFacts
    chain_holds
      { model := model_of facts hd
        views := views
        deployed := hd
        witness := witness
        witnessUniform := witnessUniform }

end EipFormal

end
