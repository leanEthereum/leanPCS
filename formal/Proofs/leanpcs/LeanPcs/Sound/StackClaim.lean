module

public import LeanPcs.RomCalls
public import LeanPCS.Security.LeanPcs
public import LeanPcs.Protocol.EndToEnd.Front.StackAt
public import LeanPcs.Protocol.Compile.Prog
import LeanPcs.Protocol.Compile.Rom.Encoding
import LeanPcs.Protocol.EndToEnd.Complete.TableMath
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.Protocol.Rpm.Lanes
import LeanPcs.Protocol.KeccakHash

/-!
# A claim on a stack, and the bytes of a claim

* `stackAt_eq_multilinearEval`, `PcsClaim.holds_of_stackClaim`: the extension of a stack
  (`stackAt`) is the multilinear extension of its words, so a stack claim at `eq(point, ·)` is
  the claim on the stack's words: what the extractor's words satisfy.
* `eq_of_elementOfBytes`: an element's 24 bytes determine it, for the claim's bytes.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs Spec.Keccak Spec.Field LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.KeccakHash
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile LeanPcs.Protocol.EndToEnd
open LeanPcs.Protocol.EndToEnd.Front (stackAt)

variable {μ : ℕ}

/-! ## The extension of a stack -/

/-- **The extension of a stack is the multilinear extension of its words**, at a point of `μ`
coordinates. -/
theorem stackAt_eq_multilinearEval (q : Column μ) {z : List E} (hz : z.length = μ) :
    stackAt q z = multilinearEval ((q.values : Vector K (2 ^ μ)).toList.map ofK) z := by
  rw [Whir.Complete.multilinearEval_eq_sum μ _ z (by simp) hz, stackAt, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Whir.Complete.eqEval_comm, mul_comm]
  congr 1
  simp [Vector.getD, x.isLt]

end LeanPcs
end

namespace LeanPCS.Spec.LeanPcs

@[expose] public section

open _root_.LeanPcs
open Spec.Keccak Spec.Field LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.KeccakHash
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile LeanPcs.Protocol.EndToEnd
open LeanPcs.Protocol.EndToEnd.Front (stackAt)

/-- **A stack claim at `eq(point, ·)` is the claim on the stack's words.** -/
theorem PcsClaim.holds_of_stackClaim {n : ℕ} {claim : PcsClaim n} {q : Column n}
    (h : StackClaim.Holds n (eqEval claim.point.toList, claim.value) q) :
    claim.Holds q.values := by
  rw [PcsClaim.Holds, ← stackAt_eq_multilinearEval q (by simp)]
  exact h

end
end LeanPCS.Spec.LeanPcs

@[expose] public section
namespace LeanPcs

open Spec.LeanPcs Spec.Keccak Spec.Field LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.KeccakHash
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile

/-! ## The bytes of a claim -/

/-- **24 bytes are determined by their element** (`elementOfBytes`). -/
theorem eq_of_elementOfBytes {B B' : Bytes} (hB : B.length = 24) (hB' : B'.length = 24)
    (h : elementOfBytes B = elementOfBytes B') : B = B' := by
  have hlane : ∀ i < 3, littleEndianLane B.reverse i = littleEndianLane B'.reverse i := by
    intro i hi
    have := congrArg (fun e : E ↦ (e.limb ⟨i, hi⟩).lane) h
    interval_cases i <;> simpa [elementOfBytes] using this
  have hrev : B.reverse = B'.reverse := by
    refine List.ext_getElem (by simp [hB, hB']) fun p h1 h2 ↦ ?_
    have hp : p < 24 := by simpa [hB] using h1
    have := congrArg (fun w ↦ (wordBytes w).getD (p % 8) 0) (hlane (p / 8) (by omega))
    simp only [Rpm.wordBytes_leLane_getD _ _ _ (Nat.mod_lt _ (by norm_num)),
      show 8 * (p / 8) + p % 8 = p by omega] at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact List.reverse_inj.mp hrev

end LeanPcs

end
