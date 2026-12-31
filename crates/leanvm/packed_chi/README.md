<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# packed_chi

The packed χ argument proves that each call of a list is Keccak-f[1600]. Sixteen calls are a pack, and the
embedding of leanVM's Keccak puts one bit of each call of a pack in one word of `K`. A round is then linear in its
state after θ, ρ and π, except for one product per bit in χ. The committed words are five columns `B(x)`, each
round's state after θ, ρ and π, and the raw lanes, the input and the output of each call.

The argument gives a host protocol terms of its rounds.

- The prover writes the words (`prover::witness`), sends one message for each of the six Frobenius folds
  (`prover::fold`) and adds the messages of `prover::cubic::Cubic` to the host's row rounds.
- The verifier gets the target from `round_constants` and the weights at the row point from `factors` and
  `terminal`. Then `cover` adds the weights of the products.

What remains are claims on `B(0) … B(4)` and the raw lanes at the row point. M uses it for its Keccak table
([`docs/middle.md`](../../../docs/middle.md) §5.2 and §10).

```sh
cargo test --release -p packed_chi
```
