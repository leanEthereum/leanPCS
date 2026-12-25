-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Model
public import Pi1.Sound.Code.Link

@[expose] public section

/-!
# `C2`'s leaf chunks

**`leafChunksOf_code`**: the identity model's leaf chunks (`heapRelationsE`'s second part) are the code link's
(`Pi1.Sound.Code.leafChunksOf`), each heap block's `leafChunkOf` at its index.
-/

namespace Pi1.Ids

open Spec Spec.Pi1

theorem leafChunksOf_code (S : Shape) : leafChunksOf S = Pi1.Sound.Code.leafChunksOf S := by
  unfold leafChunksOf Pi1.Sound.Code.heapRelationsE
  dsimp only
  rw [Pi1.Sound.Code.heapFold_snd, Pi1.Sound.Code.leafChunksOf_eq]
  simp

end Pi1.Ids

end
