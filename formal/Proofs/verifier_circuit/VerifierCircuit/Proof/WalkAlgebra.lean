module

public import VerifierCircuit.Proof.Multilinear
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

structure BaseWords (w : Word → UInt64) : Prop where
  one : w 1 = 1
  zero : w 0 = 0

theorem BaseWords.oneExt {w : Word → UInt64} (h : BaseWords w) : readExt w oneExt = 1 := by
  simp [Spec.VerifierCircuit.oneExt,readExt,h.zero,h.one]; rfl

theorem BaseWords.zeroExt {w : Word → UInt64} (h : BaseWords w) : readExt w zeroExt = 0 := by
  simp [Spec.VerifierCircuit.zeroExt,readExt,h.zero]; rfl

@[simp] theorem eval_constant (w : Word → UInt64) (x : E) : eval w (.constant x) = x := by
  simp [eval,Val.constant]

theorem sum_reads (w : Word → UInt64) (h : BaseWords w) (xs : List Val) :
    Reads w (sum xs) (fun v => eval w v = LeanVM.Protocol.Verifier.sumE (xs.map (eval w))) := by
  simpa only [sum,LeanVM.Protocol.Verifier.sumE,List.foldl_map,eval_constant] using
    Reads.fold w Val.add (eval w) (fun a x => a + eval w x)
      (fun a x => (Emits.reads (add_emits w h.oneExt a x))) xs (.constant 0)

theorem product_reads (w : Word → UInt64) (h : BaseWords w) (xs : List Val) :
    Reads w (product xs) (fun v => eval w v = LeanVM.Protocol.Verifier.prodE (xs.map (eval w))) := by
  simpa only [product,LeanVM.Protocol.Verifier.prodE,List.foldl_map,eval_constant] using
    Reads.fold w Val.mul (eval w) (fun a x => a * eval w x)
      (mul_reads w h.oneExt h.zeroExt) xs (.constant 1)

theorem polyEval_reads (w : Word → UInt64) (h : BaseWords w) (xs : List Val) (r : Val) :
    Reads w (polyEval xs r) (fun v => eval w v = LeanVM.Protocol.Verifier.polyEval (xs.map (eval w)) (eval w r)) := by
  unfold polyEval LeanVM.Protocol.Verifier.polyEval
  rw [List.foldr_map, ← List.foldl_reverse]
  apply (Reads.fold w _ (eval w) (fun a x => a * eval w r + eval w x) _ xs.reverse (.constant 0)).imp
  · intro v hv
    simpa only [eval_constant] using hv
  · intro a x
    apply (mul_reads w h.oneExt h.zeroExt a r).bind (fun ar => (Emits.reads (add_emits w h.oneExt ar x)))
    intro ar v hm ha
    simpa only [hm] using ha

theorem Reads.guarded {α : Type} {w : Word → UInt64} (p : Prop) [Decidable p] {f : Build α} {P : α → Prop}
    (hf : p → Reads w f P) : Reads w (do guard p; f) P := by
  by_cases hp : p
  · simpa [hp] using hf hp
  · constructor
    intro s x t he
    simp [hp, Option.failure_eq_none] at he

private theorem zip_fold {α : Type} (f : α → E → E → α) (w : Word → UInt64)
    (left right : List Val) (z : α) :
    (left.zip right).foldl (fun a (x,y) => f a (eval w x) (eval w y)) z =
    ((left.map (eval w)).zip (right.map (eval w))).foldl (fun a (x,y) => f a x y) z := by
  induction left generalizing right z with
  | nil => simp
  | cons x xs ih => cases right <;> simp [ih]

theorem dot_reads (w : Word → UInt64) (h : BaseWords w) (left right : List Val) :
    Reads w (dot left right) (fun v => eval w v = LeanVM.Protocol.Verifier.dot (left.map (eval w)) (right.map (eval
                                                                                                                w))) :=
                                                                                                                    by
  apply Reads.guarded
  intro _
  apply (Reads.fold w _ (eval w) (fun a (x,y) => a + eval w x * eval w y) _ (left.zip right) (.constant 0)).imp
  · intro v hv
    rw [hv,eval_constant,zip_fold (fun a x y => a+x*y)]
    simp [LeanVM.Protocol.Verifier.dot,← List.map_uncurry_zip_eq_zipWith,List.foldl_map,Function.uncurry_def]
  · rintro a ⟨x,y⟩
    apply (mul_reads w h.oneExt h.zeroExt x y).bind (fun xy => (Emits.reads (add_emits w h.oneExt a xy)))
    intro xy v hm ha
    simpa only [hm] using ha

theorem eqEval_reads (w : Word → UInt64) (h : BaseWords w) (left right : List Val) :
    Reads w (eqEval left right)
    (fun v => eval w v = LeanVM.Protocol.Verifier.eqEval (left.map (eval w)) (right.map (eval w))) := by
  apply Reads.guarded
  intro _
  apply (Reads.fold w _ (eval w) (fun a (x,y) => a * (1 + eval w x + eval w y)) _ (left.zip right) (.constant 1)).imp
  · intro v hv
    rw [hv,eval_constant,zip_fold (fun a x y => a*(1+x+y))]
    simp [LeanVM.Protocol.Verifier.eqEval,← List.map_uncurry_zip_eq_zipWith,List.foldl_map,Function.uncurry_def]
  · rintro a ⟨x,y⟩
    apply (Emits.reads (add_emits w h.oneExt (.constant 1) x)).bind (Q := fun bx v =>
        eval w v = eval w a * (eval w bx + eval w y))
    · intro bx
      apply (Emits.reads (add_emits w h.oneExt bx y)).bind (fun s => mul_reads w h.oneExt h.zeroExt a s)
      intro s v hs hv
      simpa only [hs] using hv
    · intro bx v hx hv
      simpa only [hx,eval_constant] using hv

end VerifierCircuit.Proof
