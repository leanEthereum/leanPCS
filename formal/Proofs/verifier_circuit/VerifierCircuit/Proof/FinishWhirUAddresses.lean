module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishWhirUAddressesClasses

/-! # Compact addresses of the front words that reach the circuit through gates

A word that reaches a covered word through the gates, each read at its first output limb, keeps a compact address in
the finished circuit, unless it is a two-use product output that fusion removes (`Reaches.address_or_product`). A
source word with a descriptor class is not such an output (`Reaches.address`). At the end of a recording with no
pending value, each front word reaches a covered word (`FrontReaches.covered`). So each front word has a compact
address where `FrontClasses` holds (`frontReaches_address`). At an empty queue the backed front words are covered, so
they have covered copy classes (`FrontBacked.classes`), the start of WHIR.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.VerifierCircuit

/-- A word that reaches a covered word through the gates keeps a compact address, or it is a two-use product output. -/
theorem Reaches.address_or_product {b : Builder} (hb : ForestReady b) {i : Word} (r : Reaches b (CoveredWord b) i)
    (bound : i < b.parent.size) : Addressable b i ∨ twoUseProduct b i :=
  r.raw.address_or_product hb.toFinishReady bound

/-- A source word with a descriptor class that reaches a covered word through the gates is allocated and keeps a
compact address. -/
theorem Reaches.address {b : Builder} (hb : ForestReady b) {i : Word} (r : Reaches b (CoveredWord b) i)
    (src : SourceWord b i) (d : DescriptorClass b i) : i < b.parent.size ∧ Addressable b i := by
  have bound : i < b.parent.size := hb.allocated.size ▸ src.bound
  refine ⟨bound, (r.address_or_product hb bound).elim id fun product => ?_⟩
  rcases d with alone | covered
  · obtain ⟨_, _, _, k, _, different, same⟩ := src.product_copy hb product
    exact absurd (alone.only k same) different
  · exact covered.address hb

/-- At an empty queue each front word reaches a covered word through the gates. -/
theorem FrontReaches.covered {b : Builder} {t : Transcript} (h : FrontReaches b t) (empty : t.sponge.pending = [])
    {i : Word} (hi : i ∈ t.front) : Reaches b (CoveredWord b) i :=
  (h.words i hi).move (fun _ => id) fun _ hj => .here (hj.elim id fun ⟨_, _, m, _⟩ => by simp [empty] at m)

/-- At an empty queue each front word with front classes is allocated and keeps a compact address. -/
theorem frontReaches_address {b : Builder} {t : Transcript} (hb : ForestReady b) (h : FrontReaches b t)
    (empty : t.sponge.pending = []) (classes : FrontClasses b t) :
    ∀ j ∈ t.front, j < b.parent.size ∧ Addressable b j :=
  fun j hj => (classes j hj).elim (fun c => ⟨c.1, c.address hb⟩) fun ⟨src, alone⟩ =>
    (h.covered empty hj).address hb src (.inl alone)

/-- At an empty queue each backed front word is covered, so each allocated backed front word has a covered copy
class. -/
theorem FrontBacked.classes {b : Builder} {t : Transcript} (hb : ForestReady b) (h : FrontBacked b t)
    (empty : t.sponge.pending = []) (allocated : ∀ j ∈ t.front, j < b.values.size) : FrontClasses b t := fun j hj =>
  have bound : j < b.parent.size := hb.allocated.size ▸ allocated j hj
  .inl ⟨bound, j, bound, (h.words j hj).elim id fun ⟨_, _, m, _⟩ => by simp [empty] at m, rfl⟩

end VerifierCircuit.Proof
