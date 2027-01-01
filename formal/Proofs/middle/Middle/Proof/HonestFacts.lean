module

public import Middle.Proof.HonestLink
public import Middle.Proof.HonestGood
public import Middle.Proof.HonestPorts
public import Middle.Proof.HonestSetup
public import Middle.Proof.HonestTables

/-!
# The front of the honest run

For each setup of a deployment of M and each witness, the honest ports are the public values, and the honest `C2`
makes the first five challenges good at every `α` off the poles (**`frontFacts`**). The honest `C1` holds M's
relations (`tables_honest`), the setup places `C2` as the prover writes it (`setup_c2`), and the honest `C2` makes every
identity zero (`good_honest`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof.Honest

open Spec.Field Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit)
open LeanPCS.Security.Middle (Protocol)

/-- **The front of the honest run holds** at each setup of a deployment of M. -/
theorem frontFacts {m : Protocol} {c : Circuit} {bytecode : List UInt64} {shape : Spec.Bytes}
    (hm : IsMiddle m c bytecode shape) : FrontFacts m.program c bytecode shape := by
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

end Middle.Proof.Honest

end
