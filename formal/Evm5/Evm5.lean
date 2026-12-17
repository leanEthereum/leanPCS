-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Evm5.Contract
import Evm5.Semantics
import Evm5.Graph
import Evm5.Tau
import Evm5.Constants
import Evm5.Formula
import Evm5.Program
import Evm5.Blocks
import Evm5.Interp
import Evm5.Leaves
import Evm5.Reduce
import Evm5.Calldata
import Evm5.Verifier

/-!
# The v5z contract is v5z's verifier (WP-R of `docs/LEAN_V5Z_PLAN.md`)

The v5z membership verifier is an EVM contract (`crates/membership/evm/src/v5z.rs`) compiled, as today's, from an
operation graph recorded from the Rust verifier (`quotient::v5z::verifier::reduce` on `record.rs`'s recorder, the
transcript named `membership-v5z`): it reads a statement and the reduction's proof from calldata (no selector, `321`
bytes: the statement, the roots of `W` and `T` as words, `W`'s and `T`'s out-of-domain answers, `X, C, Y, V`,
`next_u`, `next_v`, the index of the transaction's frame of PCS claims), runs the reduction, and checks that the
transaction declares the three PCS claims it leaves (the witness claim on `W` in its `h, a` layout, the wiring claim
on the circuit's commitment, the copy claim on `T` in its kernel layout). `Evm5/Graph.lean` is that graph, written by
the Rust (`crates/membership/evm/src/lean5.rs`, whose test `graph5_lean_is_current` fails when the file is stale);
`Evm5/Interp.lean` interprets it as `Implementation` interprets today's (the same node semantics, `FIELD_MUL`,
`KECCAK256`, the claims' packing), with v5z's name, inputs, length and nonzero check.

**What is proved**, for every statement `stmt`, v5z proof `proof` (the reduction's proof and the three openings),
frame index and circuit commitment `index` in storage, with the deployed Keccak-256:

* **The recorded graph is v5z's verifier at every input.** `Program.reduceIds_eq`, `Program.checkId_eq` (kernel
  evaluation): the Lean transcription of `v5z::verifier::reduce` over node indices finds every node it asks for in
  the graph, gives exactly the words of the three claims the contract checks, and the node it requires nonzero;
  `reduceIds_spec`, `checkId_spec`: on `Primitives.F192` with its Rust limbs those nodes hold `formal/Statement5`'s
  formulas (`Formula.claims`, the `some` branch of `PcsQuotient5.claimsAt5`, `Formula.claimsAt5_eq`) at the leaves'
  values, and the nonzero node the product of the inverted denominators times `s Z'(s)`; the graph's constants are
  the Statement's (`Constants.lean`: `rowsVanishing5 23` through `Tau.lean`'s elimination, v5z's pins' points and
  Lagrange weights, `γ = point(2^23)`, `Y³`, the limb coordinates and their scale); `leafOK_calldata`: on the
  calldata of a statement and a proof the leaves are the Statement's (the statement's words, the roots' halves, the
  scalars, the transcript's states and challenges `α, s, c₀, c₂₃, r`, `chainVals`; `reduce_eq`: `reduce5` is
  `claimsAt5` at them).
* **`run_calldata`**, `accepts_calldata`: on such calldata the contract reaches its checks exactly when
  `PcsQuotient5.reduce5` accepts, and the three claims it checks declared are then, byte for byte, the EIP encodings
  `pcsClaimBytes` of the reduction's three claims on their commitments (`Implementation.checkPairs`, the order of
  `Claims::on`).
* **The degenerate-coin reverts**: `run_none_iff` (the contract reverts exactly when `reduce5` rejects),
  `revert_of_degenerate` (on every challenge `degenerate5` names: a zero among `1 + w_k(s)`, `1 + ζ`, `ζ + D_u D_v`,
  `s + p_k`, `s`, `Z'(s)`; `Formula.degenerate_iff`: exactly the zeros of the node the contract requires nonzero).
* **The claims' frame check**: `evm_accepts_eq_verify`, `evm_accepts_iff_verifyWith`: modelling what the block
  proves of declared claim `k` by `Evm.pcsOpen` (the claim's bytes read back as the block reads them, then
  `PcsQuotient.pcsOpening` with the proof's opening `k`), the contract accepts exactly when
  `PcsQuotient5.verifyWith5` at Keccak-f[1600] accepts.
* **The fail-closed entry checks**, over **all** calldata: `accepts_of_not_wellFormed` (any other length reverts),
  `calldata_surjective` (every calldata of `321` bytes is a proof's: the inverse of `v5z.rs`'s `calldata`, its
  `parse`), so **`evm_accepts_iff_exists`**: the contract accepts `cd` exactly when `cd` is the calldata of a
  statement, a reduction proof and a frame index that, with the openings, `verify5` accepts.

**What remains tested, not proved**, as for today's contract (`formal/EndToEnd/Evm.lean`): that the bytecode computes
the graph as this interpreter reads it (`v5z.rs`'s parity tests against the Rust verifier, `contract_is_the_verifier`,
`contract_checks_the_declared_claims`, `contract_checks_its_entry_and_storage`); that `FIELD_MUL` is `mulE` and the
EVM's `KECCAK256` the Statement's `keccak256`; how the frame of PCS claims is checked (its mode, its scheme byte,
`FRAMEDATALOAD`), the call's value and the owner's `setIndexCommitment` are not modelled: a claim is attested or not
(`attest k`), and the theorems hold for whatever commitment `index` is stored.
-/

/-- info: 'Evm5.Program.reduceIds_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Evm5.Program.reduceIds_eq

/-- info: 'Evm5.Program.checkId_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Evm5.Program.checkId_eq

/-- info: 'Evm5.Tau.rowsVanishing5_23_lanes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.Tau.rowsVanishing5_23_lanes

/-- info: 'Evm5.reduceIds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.reduceIds_spec

/-- info: 'Evm5.checkId_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.checkId_spec

/-- info: 'Evm5.Formula.degenerate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.Formula.degenerate_iff

/-- info: 'Evm5.leafOK_calldata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.leafOK_calldata

/-- info: 'Evm5.reduce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.reduce_eq

/-- info: 'Evm5.run_calldata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.run_calldata

/-- info: 'Evm5.accepts_calldata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.accepts_calldata

/-- info: 'Evm5.run_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.run_none_iff

/-- info: 'Evm5.revert_of_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.revert_of_degenerate

/-- info: 'Evm5.evm_accepts_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.evm_accepts_eq_verify

/-- info: 'Evm5.evm_accepts_iff_verifyWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.evm_accepts_iff_verifyWith

/-- info: 'Evm5.accepts_of_not_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.accepts_of_not_wellFormed

/-- info: 'Evm5.calldata_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.calldata_surjective

/-- info: 'Evm5.evm_accepts_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Evm5.evm_accepts_iff_exists
