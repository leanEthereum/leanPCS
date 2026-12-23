module

public import Security.Frame
public import Spec.Membership.Prover
public import Spec.Membership.Contract

/-!
# Membership v5d's security statements

Knowledge soundness (a straight-line extractor from the record of the permutation's calls), completeness, zero
knowledge (an explicit simulator in the programmable random-permutation model; pre-proof and multi-proof variants) and
simulation-extractability; their bounds as `Rat`.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Security.Membership

open Spec

/-- **An extractor**: the witness from the statement and the record of the calls of `π`, `π⁻¹`. STUB(WP-Sec) -/
abbrev Extractor : Type := Spec.Membership.Statement → Rpm.Log → Spec.Membership.Witness

/-- **A simulator** in the programmable model: from the statement and the edges programmed so far, a frame's data and
the edges programmed after. STUB(WP-Sec) -/
abbrev Simulator : Type := Spec.Membership.Statement → Rpm.Edges → Rpm.Comp (Bytes × Rpm.Edges)

/-- The knowledge-soundness bound at `Q` calls. STUB(WP-Sec) -/
opaque ksBound (Q : Nat) : Rat

/-- The completeness bound. STUB(WP-Sec) -/
opaque completenessBound : Rat

/-- The zero-knowledge bound at `Q` calls. STUB(WP-Sec) -/
opaque zkBound (Q : Nat) : Rat

/-- **Knowledge soundness** (`ksBound`). STUB(WP-Sec) -/
opaque KnowledgeSoundness (extractor : Extractor) : Prop

/-- **Completeness** (`completenessBound`). STUB(WP-Sec) -/
opaque Completeness : Prop

/-- **Zero knowledge**, one proof (`zkBound`). STUB(WP-Sec) -/
opaque ZeroKnowledge (simulator : Simulator) : Prop

/-- Zero knowledge with a pre-proof phase. STUB(WP-Sec) -/
opaque ZeroKnowledgePre (simulator : Simulator) : Prop

/-- Zero knowledge for several proofs under one `π`. STUB(WP-Sec) -/
opaque ZeroKnowledgeMulti (simulator : Simulator) : Prop

/-- Simulation-extractability, the challenge proof verified without programmed edges. STUB(WP-Sec) -/
opaque SimExtractable (extractor : Extractor) (simulator : Simulator) : Prop

end Security.Membership

end
