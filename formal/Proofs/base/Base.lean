module

public import Base.Facts
public import Base.Field.F64
public import Base.Field.KernelMul
public import Base.Heap.Cantor
public import Base.Chi.Cantor
public import Base.Chi.Protocol
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import Base.Keccak.Bits
public import Base.Keccak.Sponge
public import Base.Keccak.Bytes
public import LeanPcs.Common.Weight
public import Base.Flock.Flock
public import Base.Heap.Bus
public import Base.Ntt.BetaAgree

/-!
# Base

The generic lemmas the proofs share, on leanPCS's proofs (`Proofs/leanpcs`):

* `Base.Evm` (imported by the contracts' proofs, not here): a contract's words and bytes (`Base.Evm.Words`), its graph
  run node by node (`Base.Evm.Eval`), and a verifier replayed against a recorded graph (`Base.Evm.Look`,
  `Base.Evm.Ops`);
* `Base.Facts`: generic lemmas on lists, arrays, folds, monads, each stated once for every package;
* `Base.Field.F64`: CompPoly's `BF64` as `Primitives.F64`, the statement's `K` (`F64.ringEquivK`), a word the sum of
  its bits' powers of `x` (`F64.sum_testBit`);
* `Base.Field.KernelMul`: `K`'s product on the lanes' values, for `decide +kernel` (`mul_eq_mulNat`);
* `Base.Keccak.Bits`: Keccak-f[1600] bit by bit (`keccakF_bits`), which the membership circuit and the Keccak VM's
  Keccak-f block compute;
* `Base.Keccak.Sponge`: a sponge's bytes bit by bit (a block's lanes, a padded block, a SHAKE256-320 digest);
* `Base.Keccak.Bytes`: an element and its 24 bytes determine each other;
* `LeanPcs.Common.Weight` (re-exported): query weights of a prefix and through a simulation;
* `Base.QuotientSecurity`, `Base.Chi`, `Base.Heap`: the Cantor and novel bases, multilinear extensions, tables, the
  sums over a Cantor subspace, the membership circuit's gate, and the heap's tree lemmas the membership, π1 and π2
  proofs build on (namespaces `QuotientSecurity`, `Chi`, `Heap`);
* `Base.Ntt`: the statement's Cantor basis, cube points as numbers, the additive transform as the novel-basis
  evaluation and the novel basis (namespaces `Base.Ntt`, `Base.Novel`), which membership, π1 and π2 share.
-/
