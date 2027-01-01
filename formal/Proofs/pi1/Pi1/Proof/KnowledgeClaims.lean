module

import PcsUse.ChainBytes
import LeanPcs.OpenPruned
import LeanPcs.RomCalls
public import Pi1.Proof.KnowledgeProg
public import Pi1.Proof.Parts.Deployment
public import Pi1.Proof.FiatShamir.Trace

/-!
# The run's claims and rounds

A claim that the calls extract has words under its root at its shape that it holds of (`extracted_of_claim`). A root
read off the stream travels as its 40 bytes (`rootBytes_parse`), and `F`'s root as the root (`rootBytes_rootHalves`).
π1's rounds start with round `0` and round `1` (`roundsOf_cons`), whose chunks are the stream's first bytes
(`chunk_zero`, `chunk_one`). The opened transcript has the run's messages and challenges (`getD_openedOf`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open Spec LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Security Security.Pi1 Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (rootBytes rootHeadOfBytes)
open Pi2.Rounds (RoundSpec Op)
open Pi2.Chain (Words)

/-- **An extracted claim.** The extractor has words under its root at its shape, and the claim holds of them. -/
theorem extracted_of_claim {cl : Claim E} {log : Rpm.Log}
    (h : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimBytes cl))
    (hv : (⟨cl.point.length⟩ : Spec.LeanPcs.Shape).Valid) :
    ∃ W, LeanPcs.pcsExtractor ⟨cl.point.length⟩
      ⟨Spec.LeanPcs.digestOfBytes (rootBytes cl.root.1 cl.root.2)⟩ log = some W ∧
      LeanVM.Protocol.Verifier.multilinearEval (W.toList.map ofK) cl.point = cl.value := by
  obtain ⟨W, hW, hH⟩ := h _ (by rw [claimBytes, PcsUse.decodeClaim_claimBytes hv]; rfl)
  exact ⟨W, hW, by simpa [Spec.LeanPcs.PcsClaim.Holds] using hH⟩

theorem rootBytes_parse {b : Bytes} (hb : 40 ≤ b.length) :
    rootBytes (rootHeadOfBytes (b.take 16)) (Spec.Chain.scalarOfBytes ((b.drop 16).take 24)) = b.take 40 := by
  unfold rootBytes rootHeadOfBytes
  rw [show (Spec.Chain.eNew (Spec.Chain.beWord (((b.take 16).drop 8).take 8)) (Spec.Chain.beWord ((b.take 16).take 8))
      0).c1.lane = Spec.Chain.beWord ((b.take 16).take 8) from rfl,
    show (Spec.Chain.eNew (Spec.Chain.beWord (((b.take 16).drop 8).take 8)) (Spec.Chain.beWord ((b.take 16).take 8))
      0).c0.lane = Spec.Chain.beWord (((b.take 16).drop 8).take 8) from rfl,
    PcsUse.ChainBytes.wordBe_beWord (by simp; omega), PcsUse.ChainBytes.wordBe_beWord (by simp; omega),
    PcsUse.ChainBytes.scalarBytes_scalarOfBytes (by simp; omega), List.take_take, List.drop_take,
    List.take_take, show min 8 16 = 8 from rfl, show min 8 (16 - 8) = 8 from rfl, ← List.take_add,
    show 16 = 8 + 8 from rfl, ← List.take_add]

theorem rootBytes_rootHalves (root : Root) :
    rootBytes (rootHalves (Spec.LeanPcs.digestBytes root.root)).1 (rootHalves (Spec.LeanPcs.digestBytes root.root)).2 =
      Spec.LeanPcs.digestBytes root.root := by
  have h := LeanPcs.length_digestBytes root.root
  rw [rootHalves, rootBytes_parse (by omega), List.take_of_length_le (by omega)]

/-- π1's rounds start with round `0` and round `1`. -/
theorem roundsOf_cons (L : Layout) : roundsOf L = roundAt L 0 :: roundAt L 1 ::
    (List.range (7 + L.rows + L.packs.tables.length + L.slots)).map fun j ↦ roundAt L (j + 2) := by
  rw [roundsOf, show 9 + L.rows + L.packs.tables.length + L.slots =
    7 + L.rows + L.packs.tables.length + L.slots + 1 + 1 by omega, List.range_succ_eq_map,
    List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem chunk_zero (L : Layout) (stream : Bytes) :
    (chunksFrom chainLayout 0 (roundsOf L) stream).getD 0 [] =
      stream.take (chainLayout.roundBytes 0 (roundAt L 0)) := by
  rw [roundsOf_cons]
  rfl

theorem chunk_one (L : Layout) (stream : Bytes) :
    (chunksFrom chainLayout 0 (roundsOf L) stream).getD 1 [] =
      (stream.drop (chainLayout.roundBytes 0 (roundAt L 0))).take (chainLayout.roundBytes 1 (roundAt L 1)) := by
  rw [roundsOf_cons]
  rfl

theorem getD_openedOf (ws : List (Option Words)) {done : Done} {k : ℕ} (hk : k < done.length) :
    (openedOf ws done).getD k default = ((ws.getD k none, (done[k]).1.2), (done[k]).2) := by
  rw [openedOf, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem length_openedOf (ws : List (Option Words)) (done : Done) : (openedOf ws done).length = done.length := by
  simp [openedOf]

end Pi1.Proof.Knowledge

end
