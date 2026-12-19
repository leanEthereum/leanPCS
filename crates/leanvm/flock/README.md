<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# flock

π1's Flock prover of the Keccak-f block: leanVM `42422001`'s Flock prover (`crates/flock` there, the last leanVM
commit that has one), on leanVM `10a632c8`'s `primitives` and `parallel`. What it uses of
`42422001`'s `primitives` and `pcs` that those lack is a module here (`field`: GF(2^8) and φ₈; `lagrange`; `ntt`: the
GF(2^8) additive NTT; `pack`: the bit packing's constants and padding); its transcript is a trait (`transcript`). Its BLAKE2s block is left out; the Keccak-f block
(`keccak`) and the univariate-skip zerocheck (`zerocheck::skip`) are new here. Design:
[`docs/leanvm/univariate/FLOCK.md`](../../../docs/leanvm/univariate/FLOCK.md).

```sh
cargo test --release -p flock
```
