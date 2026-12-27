# Design documents

The current figures are in [`../AGENTS.md`](../AGENTS.md), "Numbers"; the EIP draft is
[`../eip-draft_leanPCS.md`](../eip-draft_leanPCS.md).

- [`frame.md`](frame.md): the leanPCS proof frame: `pcs_statement`, `h40`, `LEANPCS_VERIFIER`, the gas model, what a
  consumer must know.
- [`pcs.md`](pcs.md): the PCS claim, leanPCS as used, why one out-of-domain answer binds a root.
- [`membership.md`](membership.md): the zero-knowledge Merkle membership proof (v5g): circuit, PIOP, soundness, the
  pole condition, zero knowledge over plain WHIR (masked and pruned layouts, padding rows), the contract.
- [`pi1.md`](pi1.md): π1-rec4, the univariate PIOP for the Keccak VM: statement, heap bus, Flock on the Keccak-f
  block, Fiat–Shamir shape, soundness, prover.
- [`recursion.md`](recursion.md): π2v11: the circuit compiler, D8t and S32, the linear copy argument with virtual
  pushes, the block fold of recursion Fast-Prover/High-Gas, soundness, the contract.
- [`stark-note.tex`](stark-note.tex): the circuit and the STARK from first principles (membership's PIOP without
  zero knowledge; `pdflatex` it).
- [`prover.md`](prover.md): how the provers are measured, their memory modes, where their time goes.
- [`pareto.md`](pareto.md): the recursion's prover-time / gas frontier: the profile, six prototype designs (p1–p6),
  the measured points and their plot ([`pareto.svg`](pareto.svg)).
- [`hybrid.md`](hybrid.md): prototypes p2 and p5, π1's chain split between the contract and π2.
- [`pi2z.md`](pi2z.md): prototypes p4 and p6, a sumcheck π2 on the same circuit (no quotient): protocol, prover,
  soundness, gas.
- [`mobile/PHONES.md`](mobile/PHONES.md): the benchmarks on phones, and how to reproduce them.
- [`leanpcs/zk_for_free.tex`](leanpcs/zk_for_free.tex): leanPCS's zero knowledge (from leanVM, unchanged).
