/-
  LeanPcs.WhirProver.Ntt

  The executable stack word, lane by lane.
-/

module

public import LeanVM.Prover.Ntt
public import LeanPcs.Protocol.Compile.Prog

namespace LeanPcs.WhirProver.Enc

open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The stack word at `64` lanes, lane by lane. -/
theorem stackWordFast_eq_range (μ R : ℕ) (stack : Array K) (p : ℕ) :
    stackWordFast μ R 64 stack p =
      (List.range 64).map fun u ↦ ((stackCodes μ R 64 stack).getD u #[]).getD p 0 := by
  have hs : (stackCodes μ R 64 stack).size = 64 := by simp only [stackCodes, Array.size_ofFn]
  simp only [stackWordFast, stackWordFast.stackWordOf]
  refine List.ext_getElem (by simp [hs]) fun i _ h ↦ ?_
  have hi : i < (stackCodes μ R 64 stack).size := by simpa [hs] using h
  simp [Array.getD_eq_getD_getElem?, hi]

end
end LeanPcs.WhirProver.Enc
