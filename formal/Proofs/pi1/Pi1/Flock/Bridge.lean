module

public import Pi1.Flock.Bridge.Parts

@[expose] public section

namespace Pi1.Flock

open Spec Spec.Pi1 LeanVM.Parameters Finset

variable {m : Type → Type} [Monad m] [LawfulMonad m]

example (zSkip : Option E) (rowLow chiIn chiInPrime s : List E) (alpha : E) :
    (structuredTerminal zSkip rowLow chiIn chiInPrime s alpha : ChannelM m E) =
      pure (KeccakFlock.Terminal.structuredTerminal zSkip rowLow chiIn chiInPrime s alpha) := by
  unfold structuredTerminal
  rcases zSkip with _ | z <;>
  simp only [const_eq, add_eq, mul_eq, one_eq, zero_eq, square_eq, pure_bind, Array.mapM_pure, List.mapM_pure,
    List.forIn_pure_yield_eq_foldl, eqKernel_eq, lagrangeWeights_eq, sumList_eq, sumMap_pure, eqEval_eq, dot_eq,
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
    show False

end Pi1.Flock

end
