<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Limitations

What the end statements (`Security/Pi1.lean`, proved for each guest program of at most `2^27` instructions
by `EipFormal.genericClosed`, and at the deployment of the capacity 32, `LeanVM.Parameters.Whir.maxLogStack`, by
`EipFormal.Xmss.theorems_hold`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random
   permutation in its place. For each proof system here this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The chain's theorems cover each layer in its own model. π2's theorem ends at an accepted
   run of π1's verifier (`OuterReduction`), π1's at an accepted stock proof U (`Pi1Theorems`), and the stock system's
   at a valid execution (`StockKnowledgeSoundness`). π2 verifies π1's transcript with the real Keccak, and π1 verifies U
   with the real Keccak, so the execution of the guest follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- π1 and the chain have no zero knowledge statement.
- leanPCS's theorems (`Security/LeanPcs.lean`) are for the rate 1/2 only (`LeanPcs.logInvRate` is 1). No other rate
  has a theorem.
- The end statements at a deployment (`EipFormal.Closed`) take the facts that the runners evaluate
  (`Pi1Facts`, `Facts`, `Views`, `witness`), membership's two checks and one assumption (`witnessUniform`). Each
  other fact of the deployment holds by the definition of `EipFormal.deploymentOf` (`README.md`, "Hypotheses").
- The program is fixed by its IV and π1's circuit by its digest, each only up to a Keccak-256 collision.
- `witnessUniform` (π2's check on π1 has at every fixed root its value at the deployed root) is assumed, not proved,
  because π2's compiler branches on constant values, so that a proof is a correctness proof of the compiler for every
  constant value.
- Soundness depends on no honest prover. The soundness fields are proved without `Deployed.honest`, so a difference
  between the Rust prover and the Lean one can cost completeness, not soundness.
- A frame's `pcs_statement` binds its claims only up to an `h40` (SHAKE256-320) collision at the real Keccak
  (`Pr[Collision]` in `OuterReduction`). Membership's relation evaluates `h40` at the real Keccak too, so the step
  from a witness of `msg` to a consumer's `(y, root)` rests on the collision resistance of SHAKE256-320 there.
  `Membership.Tree` states its analogue over `π`.
- π1's completeness is probabilistic and covers only a U that the stock verifier accepts within the capacity
  (`InScope`). The honest proof of such a U is rejected with probability at most `completenessBound Q` (`Completeness`
  in `Security/Pi1/Protocol.lean`).
- The chain's completeness leaves free the failures of the honest runs of π1 and of the stock prover at the real Keccak
  (`Pr[pi1Failure]`, `Pr[stockFailure]` in `ChainCompleteness`).
- The deployed EVM bytecode is tested, not proved equal to its recorded graph. `evm-graph-diff` tests membership's
  and π2's on an honest proof and on changed inputs, π2's in both folds on the guests of 8, 128 and 400 signatures. On the same inputs
  `pi2-differential` also compares π2's with `verifyFrame` at the released roots.
- The deployed membership prover draws its coins from ChaCha12 with a Keccak-256 key derivation. So its zero
  knowledge is computational, while the statement is for uniform coins.
- The Rust verifiers and provers are tested against `Spec` (the differential runners, `README.md`), not proved
  equal to it. The evaluated checks rest on Lean's compiler, not on the kernel.
