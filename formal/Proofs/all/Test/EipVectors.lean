module

public import Spec.Evm.Run
public import Spec.Chacha
public import Test.EipVectors.Data
public import Test.Chacha.Data

/-!
# `lake exe eip-vectors`

Checks `Spec`'s frame, its hashes and its coins against the Rust's vectors: `Test/EipVectors/Data.lean`
(`crates/pcs_claim/tests/lean_eip_vectors.rs`: the EIP draft's test cases, `h40`, `well_formed`, `pcs_statement`,
`proof_start`, the statement, `LEANPCS_VERIFIER`'s PIOP input, `block_proves`, the elements' bytes) and
`Test/Chacha/Data.lean` (`crates/membership/quotient/tests/lean_chacha_vectors.rs`: ChaCha12's words, the KDF). It
also checks that the EVM's word of an element (`Evm.ofE`) is its 24 bytes as a number, and that the Frobenius code and
`FIELD_MUL` compute `E`'s on those words. It prints each failure and exits with `1` if there is one.
-/

@[expose] public section

namespace Test.EipVectors

open Spec LeanVM.Parameters

/-- A hexadecimal digit's value. -/
def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0

/-- The bytes of a hexadecimal string. -/
def unhex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => (16 * hexDigit a + hexDigit b).toUInt8 :: go rest
    | _ => []
  go s.toList

/-- An element of `E` from its limbs. -/
def element (c0 c1 c2 : UInt64) : E := ⟨K.ofLane c0, K.ofLane c1, K.ofLane c2⟩

/-- Every check: its name and whether it passes. -/
def checks : List (String × Bool) :=
  let shake := Data.shake.zipIdx.map fun ((d, h), i) ↦
    (s!"shake {i}", LeanPcs.digestBytes (Id.run (LeanPcs.shake256_320With keccakPerm (unhex d))) == unhex h)
  let ood := Data.ood.zipIdx.map fun ((n, root, z), i) ↦
    (s!"ood {i}", (Id.run (LeanPcs.oodPointWith keccakPerm ⟨n, 0⟩ (LeanPcs.digestOfBytes (unhex root)))).map
      elementBytes == z.map unhex)
  let h40 := Data.h40.zipIdx.map fun ((tag, x, out), i) ↦
    (s!"h40 {i}", Frame.h40 (unhex tag) (unhex x) == unhex out)
  let claims := Data.claimHashes.zipIdx.map fun ((c, h), i) ↦
    (s!"claimHash {i}", Frame.claimHash (unhex c) == unhex h)
  let statements := Data.statements.zipIdx.map fun ((cs, st), i) ↦
    (s!"pcsStatement {i}", Frame.pcsStatement (cs.map unhex) == unhex st)
  let words := [("kWords", (List.range 5).map (fun k ↦ (wordOfBytes (((unhex Data.kWords.1).drop (8 * k)).take 8)).lane)
      == Data.kWords.2)]
  let forms := Data.wellFormed.zipIdx.map fun ((c, ok), i) ↦ (s!"wellFormed {i}", Frame.wellFormed (unhex c) == ok)
  let frames := Data.frames.zipIdx.map fun ((d, start, st, input), i) ↦
    let d := unhex d
    (s!"frame {i}", Frame.proofStart d == start && Frame.statement d == st.map unhex &&
      Frame.piopInput d == input.map unhex &&
      (Frame.resolvedClaim d).map Frame.ResolvedClaim.bytes == start.map d.take &&
      Evm.leanPcsVerifier (fun x ↦ if some x == input.map unhex then st.map unhex else none) d == st.isSome)
  let proves := Data.blockProves.zipIdx.map fun ((st, cs, verifies, proven), i) ↦
    (s!"blockProves {i}", Frame.blockProves (unhex st) (cs.map unhex) (fun j _ ↦ verifies.getD j false) == proven)
  let elements := Data.elements.zipIdx.map fun ((c0, c1, c2, bytes), i) ↦
    let x := element c0 c1 c2
    (s!"element {i}", elementBytes x == unhex bytes && elementOfBytes (unhex bytes) == x &&
      Evm.ofE x == beNat (unhex bytes) && Evm.toE (Evm.ofE x) == x &&
      Evm.frobWord (Evm.ofE x) == Evm.ofE x.frobenius &&
      Evm.fieldMul (Evm.ofE x) (Evm.ofE x.frobenius + 2 ^ 200) == Evm.ofE (x * x.frobenius))
  let fills := Test.Chacha.Data.fills.zipIdx.map fun ((key, stream, count, ws), i) ↦
    (s!"chacha {i}", (Chacha.words (unhex key) stream count).map K.lane == ws)
  let kdfs := Test.Chacha.Data.kdfs.zipIdx.map fun ((seed, label, digest, key), i) ↦
    (s!"kdf {i}", Chacha.kdf (unhex seed) (unhex label) (unhex digest) == unhex key)
  shake ++ ood ++ h40 ++ claims ++ statements ++ words ++ forms ++ frames ++ proves ++ elements ++ fills ++ kdfs

end Test.EipVectors

open Test.EipVectors in
/-- Run every check. -/
def main : IO UInt32 := do
  let failed := checks.filter (!·.2)
  for (name, _) in failed do
    IO.println s!"FAIL {name}"
  IO.println s!"eip-vectors: {checks.length - failed.length} of {checks.length} checks pass"
  return if failed.isEmpty then 0 else 1

end
