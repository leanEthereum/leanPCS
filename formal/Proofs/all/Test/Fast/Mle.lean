module

public import Test.Fast.Par
public import Spec.Prover.Mle

/-!
# The multilinear extension on arrays

The statement's `multilinearEval` folds a list, a pair of entries at a time, once a coordinate; the prover's `mleA`
folds an array the same way (`foldPairsA`). They agree (`multilinearEval_eq_mleA`): the folded list is the folded
array's (`foldPairs_toList`). `multilinearEval` compiles as `mleA` on the list's array, whose folds are computed by
tasks where `foldPairsA` is (`Test/Fast/Base.lean`).
-/

namespace Test.Fast

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

theorem length_foldPairs (r : E) : ∀ l : List E, (foldPairs r l).length = l.length / 2
  | a :: b :: rest => by
    rw [foldPairs, List.length_cons, length_foldPairs r rest]
    simp only [List.length_cons]
    omega
  | [] => rfl
  | [_] => by simp [foldPairs]

theorem getElem_foldPairs (r : E) :
    ∀ (l : List E) (i : Nat) (h : i < (foldPairs r l).length),
      (foldPairs r l)[i] = l[2 * i]'(by rw [length_foldPairs] at h; omega) * (1 + r) +
        l[2 * i + 1]'(by rw [length_foldPairs] at h; omega) * r
  | a :: b :: rest, 0, _ => by simp [foldPairs]
  | a :: b :: rest, i + 1, h => by
    simp only [foldPairs, List.getElem_cons_succ]
    rw [getElem_foldPairs r rest i]
    simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getElem_cons_succ]
  | [], i, h => by simp [foldPairs] at h
  | [_], i, h => by simp [foldPairs] at h

/-- **The folded list is the folded array's.** -/
theorem foldPairs_toList (r : E) (a : Array E) : foldPairs r a.toList = (foldPairsA r a).toList := by
  apply List.ext_getElem
  · simp [length_foldPairs, foldPairsA]
  · intro i h1 h2
    rw [getElem_foldPairs]
    simp [foldPairsA]

theorem multilinearEval_eq_mleA (l point : List E) : multilinearEval l point = mleA l.toArray point := by
  have h : ∀ (a : Array E), (point.foldl (fun cur r ↦ foldPairs r cur) a.toList) =
      (point.foldl (fun cur r ↦ foldPairsA r cur) a).toList := by
    induction point with
    | nil => intro a; rfl
    | cons r point ih =>
      intro a
      simp only [List.foldl_cons]
      rw [foldPairs_toList, ih]
  have hl := h l.toArray
  rw [List.toList_toArray] at hl
  rw [multilinearEval, mleA, hl]
  cases (point.foldl (fun cur r ↦ foldPairsA r cur) l.toArray) with
  | mk xs => cases xs <;> rfl

/-- `multilinearEval` on the list's array. -/
def multilinearEvalA (l point : List E) : E := mleA l.toArray point

@[csimp] theorem multilinearEval_eq : @multilinearEval = @multilinearEvalA := by
  funext l point
  exact multilinearEval_eq_mleA l point

end

end Test.Fast
