-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Glue
public import Pi1.Sound.Decode
public import Pi1.Sound.Code.Rounds

/-!
# π1's first round's commitment and the first link, in `Parts.link`'s terms

* `chunk0_commitment`: round `0`'s chunk names `C1`'s commitment as the extractor reads it off the stream
  (`c1Commitment`: the root after the six row counts, then the answer);
* `not_relK`: when the extracted witness is not a valid execution, round `0`'s relation (`RelK`) is false of `C1`'s
  extracted words, at any row counts (the first link `kvHolds_decode`, contraposed).
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 Spec.Field Pi1.Rounds Pi1.Sound.Code Security.Pi1

/-- **Round `0`'s chunk names `C1`'s commitment as the extractor reads it** (`c1Commitment`). -/
theorem chunk0_commitment (shape : Shape) (hh : shape.heights.length = 6) (stream : Bytes) :
    chunkCommitment (layout shape) 0 ((chunksFrom (layout shape) 0 (rounds shape) stream).getD 0 []) =
      c1Commitment stream := by
  have hc : 0 ≠ c2Round shape := by unfold c2Round; omega
  have hb : (layout shape).roundBytes 0 ⟨true, shape.heights.length + 1, 3⟩ = 88 := by
    simp [Layout.roundBytes, layout, hh]
  have hg : (chunksFrom (layout shape) 0 (rounds shape) stream).getD 0 [] = stream.take 88 := by
    simp only [rounds, List.cons_append, chunksFrom, List.getD_cons_zero, hb]
  have hr : rootStart (layout shape) 0 = 24 := by simp [rootStart, layout, hh, hc]
  rw [hg]
  simp only [chunkCommitment, hr, c1Commitment]
  rw [take_drop_take (by norm_num), take_drop_take (by norm_num)]

/-- **The first link, contraposed**: an extracted witness that is not a valid execution makes round `0`'s relation
false of `C1`'s extracted words. -/
theorem not_relK {deployment : Deployment} (hd : deployment.shape ∈ shapes) (hval : deployment.Valid)
    {pi stream : Bytes} {log : Security.Rpm.Log} {W : Vector K (2 ^ (c1Shape deployment.shape).n)}
    (hW : LeanPcs.pcsExtractor (c1Shape deployment.shape) (c1Commitment stream) log = some W)
    (hkv : ¬ Spec.KeccakVm.KvHolds deployment.program pi
      (extractor LeanPcs.pcsExtractor decode deployment pi stream log)) (counts : List ℕ) :
    ¬ RelK deployment pi counts ⟨_, W⟩ := fun h ↦ hkv (by
  simp only [extractor, hW]
  exact kvHolds_decode hd hval _ W h)

end Pi1.Sound.Link

end
