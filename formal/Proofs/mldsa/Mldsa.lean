-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Circuit
public import Mldsa.Ball.Fips
public import Mldsa.Ball.Gadgets
public import Mldsa.Ball.Scan
public import Mldsa.Ball.Select
public import Mldsa.Ball.Sound
public import Mldsa.Ball.Steps
public import Mldsa.Bits.Compare
public import Mldsa.Bits.Decompose
public import Mldsa.Bits.Gadgets
public import Mldsa.Bits.Range
public import Mldsa.Bits.Ripple
public import Mldsa.Bits.Sections
public import Mldsa.Bits.Weighted
public import Mldsa.Circuit.KeccakSim
public import Mldsa.Circuit.ShakeSim
public import Mldsa.Circuit.Sim
public import Mldsa.Exp.ExpInt
public import Mldsa.Exp.Order
public import Mldsa.Exp.Reduce
public import Mldsa.Exp.Rows
public import Mldsa.Ntt.Basic
public import Mldsa.Ntt.Bounds
public import Mldsa.Ntt.Inverse
public import Mldsa.Ntt.Lazy
public import Mldsa.Ntt.Pointwise
public import Mldsa.Shake.Gadgets
public import Mldsa.Shake.KeccakF
public import Mldsa.Shake.Semantics
public import Mldsa.Shake.Shake256
public import Mldsa.Shake.Sponge
public import Mldsa.Wire.Sound
public import Mldsa.Wire.Check
public import Mldsa.Fips.Encode
public import Mldsa.Fips.Lists
public import Mldsa.Fips.Ntt
public import Mldsa.Fips.NttZq
public import Mldsa.Fips.Rounding
public import Mldsa.Fips.Sample
public import Mldsa.Fips.Shake
public import Mldsa.Fips.SigEncode
public import Mldsa.Fips.Verify
public import Mldsa.Link.Sat
public import Mldsa.Link.Spec
public import Mldsa.Link.Konst
public import Mldsa.Link.Exp
public import Mldsa.Link.Shake
public import Mldsa.Link.Ntt
public import Mldsa.Run.Hash.All
public import Mldsa.Run.Main.Basic
public import Mldsa.Run.Main.KeyCheck
public import Mldsa.Run.Main.Ntt
public import Mldsa.Run.Main.Run
public import Mldsa.Soundness

/-! # ML-DSA-87 verification as a v5p circuit

`crates/mldsa/circuit`: FIPS 204's Verify_internal on `μ` (external μ) for one key, as a circuit of membership's gate
`V = Y + C + X·C` over `GF(2^64)`, its arithmetic in exponents of `g = x`, proven by v5p (`Plain`). Its pieces:

- `Mldsa.Exp`: `g` of order `2^64 − 1`, the exponent-integer gadgets sound with the bounds the Rust tracks;
- `Mldsa.Ntt`: the lazily reduced NTT is Algorithm 41 mod `q`, the pointwise check gives `w = w'_approx`;
- `Mldsa.Bits`: the bit gadgets, the decomposition of `w` unique and UseHint's bits, `z`'s range, the hints' weight;
- `Mldsa.Ball`: the SampleInBall circuit is FIPS 204's SampleInBall on the first block;
- `Mldsa.Shake`: the circuit's Keccak-f and multi-block SHAKE256 compute SHAKE256;
- `Mldsa.Circuit`: the Lean builder (`Spec.Mldsa.Circuit`) emits the rows of the gadgets above;
- `Mldsa.Fips`: FIPS 204's NTT, SampleInBall and SHAKE256 (`Spec.Mldsa.Fips204`) against the pieces' forms;
  `verifyMu_of_circuit`, the circuit's parts in the forms the pieces deliver give `verifyMu`; sigDecode inverts
  sigEncode on canonical signatures, and Verify_internal on bytes accepts the encoding of a signature `verifyMu`
  accepts (`verifyInternal_sigEncode`);
- `Mldsa.Link`: satisfying valuations of the builder (`GSat`) and every gadget's specification on it, from the
  pieces above (the NTT's `spec_ntt`, the pointwise check's `spec_pointwise`), under the builder's `ok`;
- `Mldsa.Run`: the circuit's sections on the builder (`Run.Inputs`: μ, `z`, the hints, `w` and UseHint; `Run.Hash`: c̃,
  the stream, SampleInBall, c's integers, the message's words);
- `Mldsa.Run.Main`: `spec_run`, the whole circuit's meaning (`RunPost`: on the wires of `μ` and of the signature,
  `verifyMu_of_circuit`'s parts and the message's words); the key's checks sound (`KeyCheck`);
- `Mldsa.Wire`: cells satisfying v5p's relation on the circuit's wiring give a valuation of the builder's sources
  satisfying its rows and equalities (an evaluated check, `deployedWireCheck`, true on the deployed key);
- `Mldsa.Soundness`: the end theorems, `relation_of_sat` (satisfying cells spell a `μ` and a signature `verifyMu`
  accepts) and `knowledgeSoundness`, `knowledgeSoundness_pk` (v5p's knowledge soundness at `ksBound Q`, 157.29 bits,
  with the extracted cells spelling a `μ` whose `h40` is the frame's message and a signature valid on it, for
  OpenSSL's public key; `Security.Mldsa`), and `knowledgeSoundness_bytes` (the signature encoded by sigEncode,
  accepted by ML-DSA.Verify_internal on OpenSSL's public key bytes), from the evaluated checks `Checks` and
  `pkKeyCheck`
  (`mldsa-soundness-check`).
-/
