module

public import Pi1.Flock.Bridge.Parts

/-!
# The verifier's structured terminal is `KeccakFlock`'s

π1's verifier checks Flock's lincheck on the Keccak-f block against `Spec.Pi1.structuredTerminal`
(`crates/leanvm/statement/src/keccak_flock.rs`, `structured_terminal`), generic over the verifier's machine. On `E`
(the channel monad `Spec.Pi1.ChannelM m`, any lawful `m`) it is pure, and its value is
`KeccakFlock.Terminal.structuredTerminal` (`structuredTerminal_eq`), for every input: the function
`KeccakVmProofs`'s Flock soundness reads (`KeccakFlock.Core.structuredTerminal_eq_walked`,
`structuredTerminal_eq_bilinear`), so the verifier's terminal is the matrices' bilinear form with the `C = I` claim
and the constant position's pin (`structuredTerminal_eq_bilinear`).

The proof makes the code pure (`Bridge/Pure.lean`), names its loops' values (`Bridge/Parts.lean`: the memoised
correlations, ι's accumulators, `g`'s two offsets a lane), unfolds `KeccakFlock`'s named parts, and compares the two
sums term by term, the arrays read in range.
-/

@[expose] public section

namespace Pi1.Flock

open Spec Spec.Pi1 LeanVM.Parameters Finset

variable {m : Type → Type} [Monad m] [LawfulMonad m]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **The structured terminal on `E`** is `KeccakFlock.Terminal.structuredTerminal`, for every input. -/
theorem structuredTerminal_eq (zSkip : Option E) (rowLow chiIn chiInPrime s : List E) (alpha : E) :
    (structuredTerminal zSkip rowLow chiIn chiInPrime s alpha : ChannelM m E) =
      pure (KeccakFlock.Terminal.structuredTerminal zSkip rowLow chiIn chiInPrime s alpha) := by
  unfold structuredTerminal
  rcases zSkip with _ | z <;>
  simp only [add_eq, mul_eq, one_eq, zero_eq, square_eq, pure_bind, Array.mapM_pure, List.mapM_pure,
    List.forIn_pure_yield_eq_foldl, eqKernel_eq, lagrangeWeights_eq, sumList_eq, sumMap_pure, eqEval_eq,
    flatMapM_pure', grouped]
  all_goals
    rw [forIn_option_pure' _ _ (fun b s ↦ s.1[b % 2 ^ max (packing - rowLow.length) 3]!) _ _ _ fun b s ↦ ?side]
    case side => split <;> rename_i h <;> simp only [h] <;> rfl
    simp only [pure_bind, List.forIn_pure_yield_eq_foldl, ite_pure, ite_yield]
    refine congrArg pure ?_
    unfold KeccakFlock.Terminal.structuredTerminal KeccakFlock.Terminal.structuredCore
      KeccakFlock.Terminal.packingAt KeccakFlock.Terminal.correlation
    simp only [Array.getElem!_eq_getD, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, default_E]
    generalize UniStatement.eqKernel (List.take 5 chiIn) = lr
    generalize UniStatement.eqKernel (List.drop 6 chiIn) = rd
    generalize UniStatement.eqKernel (List.take 5 chiInPrime) = lh
    generalize UniStatement.eqKernel (List.drop 6 chiInPrime) = rh
    generalize chiIn[5]?.getD 0 = kr5
    generalize chiInPrime[5]?.getD 0 = kh5
    simp only [Spec.Pi1.packing]
    generalize 6 - rowLow.length = k
    generalize max k 3 = p
    generalize hlow : (List.flatMap _ (UniStatement.eqKernel (List.take (p - k) rowLow)).toList).toArray = eLow
    generalize UniStatement.eqKernel (List.drop (p - k) rowLow) = eHigh
    generalize s.toArray = sA
    simp only [corr_getD, g_getD, rc_foldl, esum_take_drop]
    simp only [KeccakFlock.Terminal.oneCoefficient, KeccakFlock.Terminal.tOne, KeccakFlock.Terminal.rcOne,
      KeccakFlock.Terminal.rcMid, KeccakFlock.Terminal.rcLast, KeccakFlock.Terminal.constants,
      KeccakFlock.Terminal.bOne, KeccakFlock.Terminal.diagonal, KeccakFlock.Terminal.freeW,
      KeccakFlock.Terminal.copiesW, KeccakFlock.Terminal.aTMid, KeccakFlock.Terminal.aTLast,
      KeccakFlock.Terminal.shifts, KeccakFlock.Terminal.gAt, KeccakFlock.Terminal.laneTerms,
      KeccakFlock.Terminal.laneV, KeccakFlock.Terminal.laneU, KeccakFlock.Terminal.laneLast,
      KeccakFlock.Terminal.portW, KeccakFlock.Terminal.groupW, KeccakFlock.Terminal.colSum, sumRange_eq,
      KeccakFlock.Terminal.grouped, KeccakFlock.Terminal.laneOf, Keccak.lanes, Keccak.rounds, Keccak.laneOf,
      Keccak.roleX, Keccak.roleY, Keccak.roleC, Keccak.roleV, Keccak.xQuad, kd_getD_mod, kd_getD_zero,
      kd_getD_one, esum_take, toList_getD, Array.toList_map, Nat.zero_mod, Nat.zero_div, zero_add,
      getD_map_range, neededOffsets_eq, range'_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceMul, ↓reduceIte]
    repeat' (first
      | with_reducible rfl
      | (with_reducible refine esum_map_congr2 _ _ _ _ (by with_unfolding_all rfl) fun i hi ↦ ?_
         simp only [List.mem_range, List.mem_filter] at hi
         have := source_fst_lt i
         simp (disch := omega) only [ite_of, source_eq', rcBits_eq', ite_bnot])
      | with_reducible apply add_congr'
      | with_reducible apply mul_congr'
      | (split <;> rename_i h <;> simp only [h, ↓reduceIte])
      | (refine ite_congr₂ ?_ ?_ ?_ <;> with_unfolding_all rfl))

/-- **The structured terminal on `E` is the walked one** (`KeccakFlock.Terminal.walkedTerminal`), at the shapes the
verifier passes: at most 6 packing bits left to rounds, none only without a skip, `chi_in` and `chi_in'` of 11. -/
theorem structuredTerminal_eq_walked (zSkip : Option E) (rowLow chiIn chiInPrime s : List E) (alpha : E)
    (hrl : rowLow.length ≤ 6) (hz : zSkip = none → rowLow.length = 6) (hci : chiIn.length = 11)
    (hcp : chiInPrime.length = 11) :
    (structuredTerminal zSkip rowLow chiIn chiInPrime s alpha : ChannelM m E) =
      pure (KeccakFlock.Terminal.walkedTerminal zSkip rowLow chiIn chiInPrime s alpha) := by
  rw [structuredTerminal_eq, KeccakFlock.Core.structuredTerminal_eq_walked _ _ _ _ _ _ hrl hz hci hcp]

/-- **The structured terminal on `E` is the bilinear form** of the Keccak-f block's matrices, with the `C = I`
claim's and the constant position's terms. -/
theorem structuredTerminal_eq_bilinear (zSkip : Option E) (rowLow chiIn chiInPrime s : List E) (alpha : E)
    (hrl : rowLow.length ≤ 6) (hz : zSkip = none → rowLow.length = 6) (hci : chiIn.length = 11)
    (hcp : chiInPrime.length = 11) :
    (structuredTerminal zSkip rowLow chiIn chiInPrime s alpha : ChannelM m E) =
      pure (KeccakFlock.Terminal.bilinear zSkip rowLow chiIn chiInPrime s alpha +
        alpha * alpha * UniStatement.eqEval chiIn chiInPrime *
          UniStatement.dot (UniStatement.Flock.rowLowWeights zSkip rowLow).2 s +
        alpha * alpha * alpha * UniStatement.eqEval KeccakFlock.Terminal.constantBits chiInPrime * s.getD 0 0) := by
  rw [structuredTerminal_eq, KeccakFlock.Core.structuredTerminal_eq_bilinear _ _ _ _ _ _ hrl hz hci hcp]

end Pi1.Flock

/-- info: 'Pi1.Flock.structuredTerminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.structuredTerminal_eq

/-- info: 'Pi1.Flock.structuredTerminal_eq_walked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.structuredTerminal_eq_walked

/-- info: 'Pi1.Flock.structuredTerminal_eq_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.structuredTerminal_eq_bilinear

/-- info: 'Pi1.Flock.lagrangeWeights_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.lagrangeWeights_eq

/-- info: 'Pi1.Flock.eqKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Flock.eqKernel_eq

end
