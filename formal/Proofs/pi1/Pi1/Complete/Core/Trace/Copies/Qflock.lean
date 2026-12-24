-- New here: `q_flock`'s words by block.
module

public import Pi1.Complete.Core.Trace.Copies.Block

/-!
# `q_flock`'s words by block

`Spec.Pi1.Prover.qflockOf` concatenates one block (`blockWords`, `2^11` words) a placed `SHA3` row: its word
`(i <<< 11) ||| w` is word `w` of row `i`'s block (`qflockOf_getD`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockBlock

/-- The first `n` blocks. -/
def blocksOf (trace : Trace) (n : ℕ) : Array K :=
  (List.range n).foldl (fun acc i ↦ acc ++ (blockWords (rowInput trace i)).map K.ofLane) #[]

theorem blocksOf_succ (trace : Trace) (n : ℕ) :
    blocksOf trace (n + 1) = blocksOf trace n ++ (blockWords (rowInput trace n)).map K.ofLane := by
  unfold blocksOf
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `n` blocks have `2048 * n` words. -/
theorem blocksOf_size (trace : Trace) : ∀ n, (blocksOf trace n).size = 2048 * n
  | 0 => rfl
  | n + 1 => by
    rw [blocksOf_succ, Array.size_append, blocksOf_size trace n, Array.size_map, blockWords_size]
    omega

/-- **Block `i`'s word `w`** of the first `n` blocks. -/
theorem blocksOf_get (trace : Trace) (n : ℕ) : ∀ i < n, ∀ w < 2048,
    (blocksOf trace n)[2048 * i + w]?.getD 0 = K.ofLane ((blockWords (rowInput trace i))[w]?.getD 0) := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi w hw
    rw [blocksOf_succ]
    by_cases hin : i < n
    · rw [Array.getElem?_append_left (by rw [blocksOf_size]; omega)]
      exact ih i hin w hw
    · have hi' : i = n := by omega
      subst hi'
      rw [Array.getElem?_append_right (by rw [blocksOf_size]; omega), blocksOf_size,
        show 2048 * i + w - 2048 * i = w by omega, Array.getElem?_map]
      cases (blockWords (rowInput trace i))[w]? <;> rfl

/-- `(i <<< 11) ||| w` is `2048 i + w` below `2^11`. -/
theorem shift_or (i w : ℕ) (hw : w < 2048) : (i <<< qflockRowBits) ||| w = 2048 * i + w := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := qflockRowBits) (by simpa [qflockRowBits] using hw), Nat.shiftLeft_eq]
  simp only [qflockRowBits, show (2 : ℕ) ^ 11 = 2048 from rfl]
  omega

/-- **`q_flock`'s word `(i <<< 11) ||| w`** is word `w` of row `i`'s block. -/
theorem qflockOf_getD (trace : Trace) (i : ℕ) (hi : i < 2 ^ trace.shape.heights.getD Spec.KeccakVm.opSha3 0) (w : ℕ)
    (hw : w < 2048) :
    (qflockOf trace).getD ((i <<< qflockRowBits) ||| w) 0 = K.ofLane ((blockWords (rowInput trace i))[w]?.getD 0) := by
  rw [shift_or i w hw, Array.getD_eq_getD_getElem?]
  exact blocksOf_get trace _ i hi w hw

end Pi1.Complete.Core.Trace.Copies

end

/-- info: 'Pi1.Complete.Core.Trace.Copies.qflockOf_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.qflockOf_getD
