# leanPCS

The draft EIP is here: [eip-draft_leanPCS.md](./eip-draft_leanPCS.md). What is built, its figures, what is tested and
proved: [AGENTS.md](./AGENTS.md); the design documents: [docs/](./docs/README.md).

(WIP)

## Benchmarks

Three applications, each a leanPCS proof frame whose PIOP contract reduces a statement to leanPCS claims:

- **Membership** ([docs/membership.md](./docs/membership.md)): a zero-knowledge SHAKE256-320 Merkle membership proof.
- **Recursion** ([docs/recursion.md](./docs/recursion.md)): leanVM proofs (an aggregate of leanXMSS signatures)
  verified by recursion, in two variants, Slow-Prover/Low-Gas and Fast-Prover/High-Gas.
- **ML-DSA-87** ([docs/mldsa.md](./docs/mldsa.md)): FIPS 204 signature verification as a circuit.

```sh
sh bench.sh
```

prints each prover's time, the aggregation of its openings into one leanVM proof, and the frames' gas (AGENTS.md,
"Numbers"; phones: [docs/mobile/PHONES.md](./docs/mobile/PHONES.md)).
