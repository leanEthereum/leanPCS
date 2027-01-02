module

public import VerifierCircuit.Proof.FinishDescriptorClasses
import VerifierCircuit.Proof.FinishPermutation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Recorder
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
attribute [local instance] growthInvariant

/-- Every descriptor held at the start retains its class invariant at the end. -/
def ClassesKept (s t : Builder) := ∀ j, DescriptorClass s j → DescriptorClass t j

theorem free_alone {s t : Builder} (hs : ForestReady s) {v j} (run : (Word.free v).run s = some (j,t)) :
    Pins.Alone t j := by
  have q := Pins.Word.free_quiet v run hs.allocated.size
  cases run
  have bound : 1 < s.values.size := hs.allocated.base
  have sz : s.parent.size = s.values.size := hs.allocated.size
  have fresh := q.root_new (u := s.values.size) sz.le (by simp [sz])
  refine ⟨by simp [sz],?_,?_⟩
  · intro u eq
    rw [fresh] at eq
    by_cases old : u < s.parent.size
    · rw [q.root_old old] at eq
      have h := Nat.lt_of_le_of_lt (root_le s.parent u) old
      exact False.elim ((Nat.ne_of_lt (sz ▸ h)) eq)
    · by_cases here : u < s.parent.size + 1
      · exact (Nat.le_antisymm (Nat.le_of_lt_succ here) (Nat.le_of_not_lt old)).trans sz
      · rw [Pins.root_out (by simpa using Nat.le_of_not_lt here)] at eq
        exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_of_lt bound)) eq.symm)
  · intro k cached
    exact (Nat.lt_irrefl _) (hs.allocated.pin k _ cached).1

end VerifierCircuit.Proof
