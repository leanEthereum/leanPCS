module

public import Base.Field.Bridge
public import Common.RandomPermutation
public import Common.QueryCost
public import Common.Prob
public import Base.Rpm.Rerun
public import Common.Lanes
public import Common.Sponge
public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.ExperimentRpm
public import Base.Keccak.Chain
public import Base.QuotientSecurity.Protocol
public import Base.Kc3.Cantor
public import Base.Heap.Cantor

/-!
# Base

The generic lemmas the proofs share, on leanVM `3f48028f`'s `common` and `lean_vm`:

* `Base.Field`: CompPoly's `BF64` and `BF64.Ext3` as `Primitives.F64`, `Primitives.F192`, with the
  Rust's constructors and limbs, their samplers, and their ring isomorphisms with `Spec.Field`'s
  `K` and `E` (`F64.ringEquivK`, `F192.ringEquivE`, the samplers agreeing);
* `Base.Rpm`: leanerVM `mumbai`'s random-oracle and random-permutation lemmas that `3f48028f`
  lacks: recomputing a coin-free computation (`Common.run_rerun`), prefix and simulation weights
  (`Common.QueryCostAtMost.of_bind`, `Common.isWeightBound_simulateQ`), a hash query's step
  (`Common.le_of_mem_support_roStep`, `Common.run_query_bind_evalDistEq`), identical until bad
  and invariants (`Common.prEvent_run_bad_eq`, `Common.inv_of_mem_support_run`), Keccak-256 over
  `π` through simulations and in permutation calls (`Common.simulateQ_absorbWith`,
  `Common.isWeightBound_absorbWith`), the transcript's paths on lanes and bytes
  (`Base.Paths.transcriptPaths_eq`);
* `Base.Bridge`: a security statement over the statement's model (`Rpm.Comp`, `Rpm.Pr`) is the
  same statement in VCVio, for any experiment (`forall_Pr_le_iff_vcv`) and for recorded ones
  (`recorded_secure_iff_vcv`);
* `Base.Keccak.Chain`: the membership chain's words (`chainWord_injective`) and challenges, a
  uniform state's challenge uniform (`prEvent_challengeOf`);
* `Base.QuotientSecurity`, `Base.Kc3`, `Base.Heap`: the Cantor and novel bases, multilinear
  extensions, tables and the round lemmas the membership and π1 proofs build on (namespaces
  `QuotientSecurity`, `Kc3`, `Heap`).
-/
