module

public import VerifierCircuit.Proof.WhirRunsLevel

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem levelsFrom_folds : ∀ fuel remaining prevFold prevRate reduction,
    ∀ g ∈ Whir.levelsFrom fuel remaining prevFold prevRate reduction, 0 < g.1
  | 0, _, _, _, _ => by simp [Whir.levelsFrom]
  | fuel + 1, remaining, prevFold, prevRate, reduction => by
    unfold Whir.levelsFrom
    split
    · simp
    · rename_i h
      rintro g (_ | ⟨_, hg⟩)
      · simp only [Whir.subsequentFold, Whir.residualMaxLog] at h ⊢
        omega
      · exact levelsFrom_folds _ _ _ _ _ g hg

/-- Each level of a ladder folds at least one variable. -/
theorem ladder_folds {logN rate : Nat} {levels : List Whir.Level} (h : Whir.ladder logN rate = some levels) :
    ∀ l ∈ levels, 0 < l.fold := by
  unfold Whir.ladder at h
  split at h <;> [skip; cases h]
  dsimp only at h
  split at h <;> [skip; cases h]
  cases h
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [List.getElem_zipWith]
  have hi' : i < (Whir.ladderShape logN rate).length := by
    simp only [List.length_zipWith] at hi
    omega
  rcases List.mem_cons.mp (List.getElem_mem hi') with h | h
  · rw [h]
    exact Nat.zero_lt_succ _
  · exact levelsFrom_folds _ _ _ _ _ _ h

end VerifierCircuit.Proof
