module

public import Base.Evm.Ops
public import Base.Evm.Words
public import Base.Field.F64
public import Base.Heap.Cantor
public import Base.Kc3.Cantor
public import Base.Kc3.Protocol
public import Base.Keccak.Bytes
public import Base.Rpm.Weight

/-!
# Base

The generic lemmas the proofs share, on leanVM `3f48028f`'s `common` and `lean_vm`:

* `Base.Evm`: a contract's words and bytes (`Base.Evm.Words`), its graph run node by node (`Base.Evm.Eval`), and a
  verifier replayed against a recorded graph (`Base.Evm.Look`, `Base.Evm.Ops`): membership's and π2's contracts;
* `Base.Field.F64`: CompPoly's `BF64` as `Primitives.F64`, the statement's `K` (`F64.ringEquivK`), a word the sum of
  its bits' powers of `x` (`F64.sum_testBit`);
* `Base.Keccak.Bytes`: an element and its 24 bytes determine each other;
* `Base.Rpm.Weight`: query weights of a prefix and through a simulation (leanerVM `mumbai`'s, which `3f48028f` lacks);
* `Base.QuotientSecurity`, `Base.Kc3`, `Base.Heap`: the Cantor and novel bases, multilinear extensions, tables, the
  sums over a Cantor subspace, the membership circuit's gate, and the heap's tree lemmas the membership, π1 and π2
  proofs build on (namespaces `QuotientSecurity`, `Kc3`, `Heap`).
-/
