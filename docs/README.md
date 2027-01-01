# Design documents

The current figures are in [`../AGENTS.md`](../AGENTS.md), "Numbers"; the EIP draft is
[`../eip-draft_leanPCS.md`](../eip-draft_leanPCS.md).

- [`frame.md`](frame.md): the leanPCS proof frame: `pcs_statement`, `h40`, `LEANPCS_VERIFIER`, the gas model, what a
  consumer must know.
- [`pcs.md`](pcs.md): the PCS claim, leanPCS as used, why a root binds one table (unique decoding at level 0).
- [`membership.md`](membership.md): the zero-knowledge Merkle membership proof (v5g): circuit, PIOP, soundness, the
  pole condition, zero knowledge over plain WHIR (masked and pruned layouts, padding rows), the contract.
- [`verifier_circuit.md`](verifier_circuit.md) describes the stock leanVM verifier as a fixed circuit, with the
  builder, the transcript ports, each upstream check, the height class and the Merkle trees.
- [`middle.md`](middle.md) describes the middle proof M of a stock leanVM proof U, with its circuit, commitments,
  packed χ argument, copy argument, transcript, verifier, prover and soundness.
- [`recursion.md`](recursion.md): π2v12: the circuit compiler, D8t and S32, the linear copy argument with virtual
  pushes, the block fold of recursion Fast-Prover/High-Gas, soundness, the contract.
- [`mldsa.md`](mldsa.md): ML-DSA-87 verification (FIPS 204) as a circuit of membership's gate, proven by
  v5p (v5z without zero knowledge); its figures and what its Lean proves.
- [`prover.md`](prover.md): how the provers are measured, their memory modes, where their time goes.
- [`mobile/PHONES.md`](mobile/PHONES.md): the benchmarks on phones, and how to reproduce them.
- [`leanpcs/zk_for_free.tex`](leanpcs/zk_for_free.tex): leanPCS's zero knowledge (from leanVM, adapted to a commitment
  that is its root alone).
