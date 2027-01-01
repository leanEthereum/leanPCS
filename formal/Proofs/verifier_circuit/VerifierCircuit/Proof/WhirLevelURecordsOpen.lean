module

public import VerifierCircuit.Proof.LeafClaimsOpenRecords

/-! # The Merkle opening of a level in the records direction

The hypothesis `OpenRecords` of the level loop holds (`openRecords`). It is `LeafClaims.open_records`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

theorem openRecords : OpenRecords := ⟨LeafClaims.open_records⟩

end VerifierCircuit.Proof
