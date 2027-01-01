module

public import VerifierCircuit.Proof.FinishComputedAssertions

/-! # Copy classes of the front words

`FrontClasses` says that each front word is in a covered copy class, or a source word alone in its copy class. Such a
word keeps a compact address where it reaches a covered word through the gates. A step that keeps the classes of the
input words keeps it for the old front words (`FrontClasses.keep`). A step that joins no class gives each new word its
own class or caches it (`Pins.Quiet.descriptor`), so it also keeps it for the words that it reads (`FrontClasses.quiet`,
`FrontClasses.walkQuiet`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.VerifierCircuit
attribute [local instance] growthInvariant

/-- Each front word is in a covered copy class, or it is a source word alone in its copy class. -/
def FrontClasses (b : Builder) (t : Transcript) : Prop :=
  ∀ j ∈ t.front, CoveredClass b j ∨ SourceWord b j ∧ Pins.Alone b j

/-- A step that keeps the classes of the input words keeps the classes of the old front words. -/
theorem FrontClasses.keep {s b : Builder} {tr u : Transcript} (h : FrontClasses s tr) (hs : ForestReady s)
    (g : RecordingGrowth s b) (k : InputClassesKept s b)
    (front : ∀ j ∈ u.front, j ∈ tr.front ∨ CoveredClass b j ∨ SourceWord b j ∧ Pins.Alone b j) : FrontClasses b u :=
  fun j hj => (front j hj).elim (fun old => (h j old).elim (fun c => .inl (c.grow hs g)) fun ⟨src, alone⟩ =>
    (k j src (.inl alone)).elim (fun a => .inr ⟨g.sourceWord src, a⟩) .inl) id

/-- A step that joins no class leaves each word that it allocates alone in its class or cached. -/
theorem Pins.Quiet.descriptor {s t : Builder} (hs : ForestReady s) (q : Pins.Quiet s t) {j : Word}
    (lo : s.parent.size ≤ j) (hi : j < t.parent.size) : DescriptorClass t j := by
  by_cases cached : ∃ k : UInt64, t.constants[k]? = some j
  · exact .inr ⟨hi, j, hi, .inr cached, rfl⟩
  refine .inl ⟨hi, fun w same => ?_, fun k e => cached ⟨k, e⟩⟩
  rw [q.root_new lo hi] at same
  by_cases old : w < s.parent.size
  · rw [q.root_old old] at same
    have := (root_le s.parent w).trans_lt old
    word_omega
  by_cases inside : w < t.parent.size
  · exact (q.root_new (Nat.le_of_not_lt old) inside).symm.trans same
  · have base : 1 < s.values.size := hs.allocated.base
    have size : s.parent.size = s.values.size := hs.allocated.size
    rw [Pins.root_out (Nat.le_of_not_lt inside)] at same
    word_omega

/-- A step that joins no class keeps the classes of the old front words and of each new front word that is a new
source word. -/
theorem FrontClasses.quiet {s t : Builder} {tr u : Transcript} (h : FrontClasses s tr) (hs : ForestReady s)
    (g : RecordingGrowth s t) (q : Pins.Quiet s t)
    (front : ∀ j ∈ u.front, j ∈ tr.front ∨ s.values.size ≤ j ∧ SourceWord t j) : FrontClasses t u := by
  intro j hj
  rcases front j hj with old | ⟨lo, src⟩
  · exact (h j old).imp (·.grow hs g) fun ⟨src, alone⟩ => ⟨g.sourceWord src, alone.quiet q⟩
  · have hi : j < t.parent.size := (g.forest hs).allocated.size ▸ src.bound
    exact (q.descriptor hs (hs.allocated.size ▸ lo) hi).elim (fun alone => .inr ⟨src, alone⟩) .inl

/-- A walk that joins no class keeps the front classes where each new front word is a new source word. -/
theorem FrontClasses.walkQuiet {α : Type} {f : Walk α} (q : Pins.WalkQuietly f) (keep : PortsKept f) {s t : Builder}
    {tr u : Transcript} {x : α} (h : FrontClasses s tr) (hs : ForestReady s) (run : (f.run tr).run s = some ((x, u), t))
    (front : ∀ j ∈ u.front, j ∈ tr.front ∨ s.values.size ≤ j ∧ SourceWord t j) : FrontClasses t u :=
  h.quiet hs ((keep tr).eq run) (q tr run hs.allocated.size) front

end VerifierCircuit.Proof
