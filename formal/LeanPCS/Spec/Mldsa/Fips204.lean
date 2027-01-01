module

public import LeanPCS.Spec.Mldsa.Fips204.Verify
public import LeanPCS.Spec.Mldsa.Fips204.SigEncode

/-!
# ML-DSA-87 verification (FIPS 204)

The specification of ML-DSA-87's verification, literal to FIPS 204 and checked against
`crates/mldsa/circuit/src/mldsa.rs` (itself byte-identical to OpenSSL 3.6.2) by `lake exe mldsa-fips204-diff`:
- `Spec.Mldsa.Fips204.Params`: the parameters (Table 1);
- `Spec.Mldsa.Fips204.Shake`: SHAKE128 and SHAKE256 (`G`, `H`) over Keccak-f[1600];
- `Spec.Mldsa.Fips204.Ntt`: `R_q`, the NTT and its inverse (Algorithms 41–45);
- `Spec.Mldsa.Fips204.Rounding`: `mod±`, Decompose, UseHint, `‖·‖∞` (Algorithms 36, 40);
- `Spec.Mldsa.Fips204.Encode`: bits and bytes, the unpackings, HintBitUnpack, pkDecode, sigDecode, w1Encode
  (Algorithms 9–28);
- `Spec.Mldsa.Fips204.SigEncode`: BitPack, HintBitPack and sigEncode (Algorithms 17, 20, 26), which the verifier
  does not run: the byte string of a decoded signature;
- `Spec.Mldsa.Fips204.Sample`: CoeffFromThreeBytes, SampleInBall, RejNTTPoly, ExpandA (Algorithms 14, 29, 30, 32);
- `Spec.Mldsa.Fips204.Verify`: Verify_internal on `μ` and the expanded key (`verifyMu`, `trace`), and Verify on
  bytes (Algorithms 3, 8).
-/
