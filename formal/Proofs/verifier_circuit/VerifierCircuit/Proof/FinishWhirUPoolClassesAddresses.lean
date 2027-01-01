module

public import VerifierCircuit.Proof.FinishWhirUPoolClasses
public import VerifierCircuit.Proof.FinishPoolAddresses

/-! # Compact addresses of the Merkle pool with the ladder words of the walk

The words that the serializer reads from a pool with the evidence `PoolReachedU W` have compact addresses in the
finished circuit when each `W` word and each entry after entry 0 of the row one-hot of an opening has one. A covered
word has one at a builder that is ready for the finisher.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open Spec.VerifierCircuit.Universal (PoolEncoding)

/-- The words of a pool encoding have compact addresses when its front words and the entries after entry 0 of the row
one-hot of each opening have them, its pool has the evidence `PoolReachedU W` and each `W` word has a compact
address. -/
theorem PoolReachedU.encodingWords {W : Builder → Word → Prop} {b : Builder} (hb : ForestReady b)
    (ready : FinishReady b) (walk : ∀ i, W b i → i < b.parent.size ∧ Addressable b i) {e : PoolEncoding}
    (front : EncodingWordsU e.toFront (fun i => i < b.parent.size ∧ Addressable b i))
    (rows : ∀ o ∈ e.pool.openings, ∀ v ∈ o.rowWords.entries.drop 1, ∀ c ∈ v.cells, ∀ i ∈ c.toList,
      i < b.parent.size ∧ Addressable b i) (h : PoolReachedU W e.pool b) :
    EncodingWordsPool e (fun i => i < b.parent.size ∧ Addressable b i) := by
  have near {i : Word} (h : Reached b i ∨ CoveredWord b i) : i < b.parent.size ∧ Addressable b i :=
    h.elim (·.address hb) (·.address ready)
  refine ⟨front,fun o ho => ?_,fun u hu => let words := h.2 u hu
    ⟨fun d hd i hi => (words.1 d hd i hi).address hb,words.2.1.address hb,words.2.2.address hb⟩⟩
  obtain ⟨tree,back,entries,-⟩ := h.1 o ho
  refine ⟨fun v hv c hc i hi => ?_,
    fun x hx => ⟨(entries x hx).1.address hb,fun i hi => ((entries x hx).2 i hi).address hb⟩⟩
  simp only [List.mem_append] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · exact (or_assoc.mpr (tree v hv c hc i hi)).elim near (walk i)
  · exact rows o ho v hv c hc i hi
  · exact near (back v (List.mem_append_left _ hv) c hc i hi)
  · exact near (back v (List.mem_append_right _ hv) c hc i hi)

end VerifierCircuit.Proof
