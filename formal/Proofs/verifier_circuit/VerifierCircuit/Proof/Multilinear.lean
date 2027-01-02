module

public import VerifierCircuit.Proof.Values
public import Spec.VerifierCircuit.Multilinear
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Reads.fold {α β γ : Type} (w : Word → UInt64) (f : β → α → Build β)
    (value : β → γ) (step : γ → α → γ)
    (hf : ∀ x a, Reads w (f x a) (fun y => value y = step (value x) a))
    (xs : List α) (init : β) :
    Reads w (xs.foldlM f init) (fun r => value r = xs.foldl step (value init)) := by
  induction xs generalizing init with
  | nil => exact Reads.pure w init rfl
  | cons a xs ih =>
    apply (hf init a).bind (fun y => ih y)
    intro y r hy hr
    simpa [hy] using hr

private theorem line_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (r a b : Val) : Reads w (do a.add (← r.mul (← a.add b)))
      (fun z => eval w z = eval w a * (1 + eval w r) + eval w b * eval w r) := by
  apply Reads.bind (Emits.reads (add_emits w ho a b))
    (Q := fun ab z => eval w z = eval w a + eval w r * eval w ab)
  · intro ab
    apply (mul_reads w ho hz r ab).bind (fun t => Emits.reads (add_emits w ho a t))
    intro t z ht he
    rw [he,ht]
  · intro ab z hab he
    rw [he,hab]
    ring

private theorem pairs_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (r : Val) (xs : List Val) :
    Reads w (foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs)
      (fun ys => ys.map (eval w) = LeanVM.Protocol.Verifier.foldPairs (eval w r) (xs.map (eval w))) := by
  match xs with
  | [] => exact Reads.pure w [] rfl
  | [_] => constructor; intro s z t h; simp [foldPairs, Option.failure_eq_none] at h
  | a :: b :: rest =>
    apply (line_reads w ho hz r a b).bind
      (Q := fun v ys => ys.map (eval w) = eval w v :: LeanVM.Protocol.Verifier.foldPairs (eval w r) (rest.map (eval w)))
    · intro v
      apply (pairs_reads w ho hz r rest).bind (fun zs => Reads.pure w _ (P := (· = v :: zs)) rfl)
      rintro zs _ he rfl
      simp [he]
    · intro v ys hv hy
      simpa [LeanVM.Protocol.Verifier.foldPairs, hv] using hy

theorem multilinearEval_reads (w : Word → UInt64) (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0)
    (values point : List Val) :
    Reads w (multilinearEval values point)
      (fun r => eval w r = LeanVM.Protocol.Verifier.multilinearEval (values.map (eval w)) (point.map (eval w))) := by
  let fold := fun xs (r : Val) => foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs
  let step := fun (vs : List E) (r : Val) => LeanVM.Protocol.Verifier.foldPairs (eval w r) vs
  by_cases hn : values.length = 2 ^ point.length
  · have hf := Reads.fold w fold (List.map (eval w)) step (fun xs r => pairs_reads w ho hz r xs) point values
    simp [multilinearEval, hn]
    apply hf.bind (Q := fun xs v => xs.head? = some v)
    · intro xs
      constructor
      intro s x t h ht
      cases xs with
      | nil => contradiction
      | cons a xs =>
        change some (a,s) = some (x,t) at h
        cases h
        exact ⟨ht,rfl⟩
    · intro xs v hx hv
      cases xs with
      | nil => contradiction
      | cons a xs =>
        simp at hv
        subst v
        change eval w a :: _ = _ at hx
        simp [LeanVM.Protocol.Verifier.multilinearEval, List.foldl_map, ← hx, step]
  · constructor
    intro s x t h
    simp [multilinearEval, hn, Option.failure_eq_none] at h

end VerifierCircuit.Proof
