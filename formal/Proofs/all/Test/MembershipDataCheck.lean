module

public import LeanPCS.Spec.Membership.Data.Circuit
public import Test.Fast.Contracts
public import LeanPCS.Spec.Membership.Data.Index

/-!
# The membership specification's generated data, evaluated

`lake exe membership-data-check` builds the deployed circuit (`membership logRows`, `2^22` rows) and its index in
Lean and checks them against the data the Rust writes (`crates/membership/quotient/tests/lean_data.rs`): the rows
used (`Data.circuitUsedRows`, `usedRows`), the padded wiring's digest (`Data.circuitDigest`), the pole condition
(`peel` resolves every term, as `Index::new` asserts), and the index commitment: `membershipIndexCheck ()`, the
hypothesis `index` of `EipFormal.MembershipHypotheses` decided (`Security.Contracts.MembershipIndexIsDeployed`, by
`membershipIndexCheck_iff`: leanPCS's commitment with Keccak-f[1600] of the index's words, by the Lean's prover, is
`Data.indexCommitment`). It exits `0` exactly when every check holds.
-/

open LeanPCS

open Spec Spec.Membership

public def main : IO UInt32 := do
  let c := membership logRows
  let sigma := paddedSigma c
  let digest := sigmaDigest sigma
  let p := peel sigma
  IO.println s!"rows {c.rows.size}, used {c.usedRows}, cells {sigma.size}; peel: {p.terms} terms, {p.resolved} resolved"
  let circuitOk := c.usedRows == Data.circuitUsedRows && c.usedRows == usedRows && digest == Data.circuitDigest &&
    p.complete
  IO.println s!"circuit: {if circuitOk then "agrees" else "DISAGREES"}"
  let indexOk := Security.Contracts.membershipIndexCheck ()
  IO.println s!"index commitment (MembershipIndexIsDeployed): {if indexOk then "agrees" else "DISAGREES"}"
  return if circuitOk && indexOk then 0 else 1
