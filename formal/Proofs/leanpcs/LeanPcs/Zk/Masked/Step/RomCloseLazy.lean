module

public import LeanPcs.Zk.Masked.Step.MerkleUntilBad
public import LeanPcs.Zk.Masked.Step.M2Le
public import LeanPcs.Zk.Masked.Step.M1Le
public import LeanPcs.Zk.Masked.Step.HashedLe
public import LeanPcs.Zk.Masked.Step.LeafBad

/-!
# The Merkle-lazy step

Generalizes `LeanPcs.Zk.Step.RomCloseLazy` (`Proofs/leanpcs`) from leanPCS's zero-knowledge layout to any `ZkLayout`.

`rom_close_lazy : RomCloseLazy`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest
table output `true` with probabilities within `lazyError Q`, from the three parts of
`MerkleDefs.lean` (`rom_close_lazy_of`):

* `merkleLazy_untilBad` (`MerkleUntilBad.lean`): the two runs are one until `H` is asked at the bytes of a planted leaf
  that is not opened (`M1`) or two planted leaves are equal (`M2`);
* `m1_le` (`M1Le.lean`'s `m1_le_proved`, from `leafBad_le_proved` and `hashed_le_proved`): a leaf that is not
  opened keeps uniform words `ZkLayout.rowBlock` given all the prover's
  moves, for good challenges (`ZkLayoutFacts.moveBlock`), so each call of `H` meets one with
  probability at most `2^-1088`;
* `m2_le_proved` (`M2Le.lean`): the low cells of every lane are masks, so two rows agree with probability at most
  `2^-64` in each lane.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare]

/-- `M1` is rare. -/
theorem m1_le : M1Le :=
  m1_le_proved leafBad_le_proved hashed_le_proved fun _ ↦ le_rfl

/-- `H1` and the Merkle-lazy world on the honest table are close (`RomCloseLazy`). -/
theorem rom_close_lazy : RomCloseLazy := rom_close_lazy_of merkleLazy_untilBad m1_le m2_le_proved

end LeanPcs.Zk.Masked

end
