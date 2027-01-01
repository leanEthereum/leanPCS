module

public import Pi1.Proof.HonestLink
public import Pi1.Proof.HonestGood
public import Pi1.Proof.HonestPorts
public import Pi1.Proof.HonestSetup
public import Pi1.Proof.HonestTables

/-!
# The front of the honest run

For each setup of a deployment of π1 and each witness, the honest ports are the public values, and the honest `C2`
makes the first five challenges good at every `α` off the poles (**`frontFacts`**). The honest `C1` holds π1's
relations (`tables_honest`), the setup places `C2` as the prover writes it (`setup_c2`), and the honest `C2` makes every
identity zero (`good_honest`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)
open Security.Pi1 (Protocol)

/-- **The front of the honest run holds** at each setup of a deployment of π1. -/
theorem frontFacts {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Spec.Bytes}
    (hm : IsPi1 m c bytecode shape) : FrontFacts m.program c bytecode shape := by
  intro root s i w hs hw
  obtain ⟨s', hs', hfits, -⟩ := hm.setup root
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  have hsat := hw
  obtain ⟨hpw, hlen, hbc⟩ := ports_honest hm.program hs hsat
  obtain ⟨-, hf, -⟩ := Knowledge.setup_facts hs
  obtain ⟨hL, hvars⟩ := setup_c2 hs hfits
  obtain ⟨σ, hσ⟩ := hfits.copy
  have hcl : CopyLayout s'.layout (baseStacks s' (c1Words s' c w)) σ := hσ _ fun _ ↦ rfl
  obtain ⟨_, _, hsat'⟩ := hsat
  obtain ⟨hcopy, hgate, hlanes, hchi⟩ := tables_honest hs hsat' hcl
  exact ⟨hpw, hlen, hbc, hf, fun x hx ↦
    good_honest s' hfits (setupShape hs) hvars hL _ _ σ hcl hcopy hgate hlanes hchi x hx⟩

end Pi1.Proof.Honest

end
