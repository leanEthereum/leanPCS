module

public import LeanPCS.Spec.Mldsa.Circuit.Gb
public import LeanPCS.Spec.Mldsa.Circuit.Keccak
public import LeanPCS.Spec.Mldsa.Circuit.Finish
public import LeanPCS.Spec.Mldsa.Circuit.Verify
public import LeanPCS.Spec.Mldsa.Circuit.Deployed
public import LeanPCS.Spec.Mldsa.Circuit.Key
public import LeanPCS.Spec.Mldsa.Circuit.Signature

/-!
# ML-DSA-87's circuit

`crates/mldsa/circuit` (`gadgets.rs`, `circuit.rs`) and `quotient::circuit::Builder::finish` with its equalities, in
Lean: the gadgets (`Spec.Mldsa.Circuit.Gb`), Keccak-f[1600] and SHAKE256 on wires (`…Keccak`), the wiring with merged
cycles and `Gb::finish` (`…Finish`), the verification circuit for an expanded key (`…Verify`: `run`, `build`); OpenSSL's
key and the Rust's circuit for it (`…Data`, generated), the circuit for it and its evaluated check (`…Deployed`:
`deployed`, `deployedOkCheck`); the key as FIPS 204's and its evaluated checks (`…Key`: `fipsKey`,
`deployedKeyBoundCheck`, `opensslPk`, `pkKeyCheck`); the `μ` and the signature the circuit's cells spell
(`…Signature`: `muOf`, `sigOf`). The padding (`HalfCircuit::of`) and the pole condition are membership's
(`Spec.Membership.paddedSigma`, `peel`). `lake exe mldsa-circuit-check` checks `deployed ()` against the Rust's
circuit.
-/
