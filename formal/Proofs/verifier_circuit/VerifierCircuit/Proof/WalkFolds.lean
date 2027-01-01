module

public import VerifierCircuit.Proof.BusForms
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

theorem forIn_fold {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : β → α → m β) (xs : List α) (b : β) :
    forIn xs b (fun x a => do return .yield (← f a x)) = xs.foldlM f b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.forIn_cons,bind_assoc,pure_bind,List.foldlM_cons,ih]

private theorem low_high (w : Word → UInt64) (h : BaseWords w) (r v : Val) :
    Reads w (do let hi ← v.mul r; pure (← v.add hi,hi))
      (fun p => (eval w p.1,eval w p.2) = (eval w v * (1+eval w r),eval w v * eval w r)) := by
  apply (mul_reads w h.oneExt h.zeroExt v r).bind (Q := fun hi p =>
      (eval w p.1,eval w p.2) = (eval w v + eval w hi,eval w hi))
  · intro hi
    apply (Emits.reads (add_emits w h.oneExt v hi)).bind (fun x => Reads.pure w _ (P := (· = (x,hi))) rfl)
    rintro x _ hx rfl
    rw [hx]
  · intro hi p hh hp
    rw [hp,hh,mul_add,mul_one]

theorem eqKernel_reads (w : Word → UInt64) (h : BaseWords w) (pt : List Val) :
    Reads w (eqKernel pt) (fun vs => vs.map (eval w) = Spec.Verifier.eqKernel (pt.map (eval w))) := by
  unfold eqKernel Spec.Verifier.eqKernel
  rw [List.foldl_map]
  apply (Reads.fold w _ (List.map (eval w))
    (fun (vs : List E) r => vs.map (· * (1+eval w r)) ++ vs.map (· * eval w r)) _ pt [.constant 1]).imp
  · intro a ha; simpa using ha
  · intro vs r
    let read := fun p : Val × Val => (eval w p.1,eval w p.2)
    have pairs := Reads.mapList _ read (low_high w h r) vs
    apply pairs.bind (fun ps => Reads.pure w _ (P := (· = ps.map Prod.fst ++ ps.map Prod.snd)) rfl)
    rintro ps _ hp rfl
    have lo := congrArg (List.map Prod.fst) hp
    have hi := congrArg (List.map Prod.snd) hp
    simp only [List.map_map,Function.comp_def,read] at lo hi ⊢
    simp only [List.map_append,List.map_map,Function.comp_def,lo,hi]

private def powersStep (r : Val) (p : Val × Array Val) (_ : Nat) : Build (Val × Array Val) := do
  return (← p.1.mul r,p.2.push p.1)

theorem powers_reads (w : Word → UInt64) (h : BaseWords w) (r : Val) (n : Nat) :
    Reads w (powers r n) (fun xs => xs.map (eval w) = Spec.Verifier.powers (eval w r) n) := by
  have go (indices : List Nat) (a : Val) (arr : Array Val) :
      Reads w ((indices.foldlM (powersStep r) (a,arr)) >>= fun p => pure p.2.toList)
        (fun xs => xs.map (eval w) = arr.toList.map (eval w) ++
            Spec.Verifier.powersFrom (eval w a) (eval w r) indices.length) := by
    induction indices generalizing a arr with
    | nil => apply Reads.pure; simp [Spec.Verifier.powersFrom]
    | cons i is ih =>
      simp only [List.foldlM_cons,powersStep,bind_assoc,pure_bind]
      apply (mul_reads w h.oneExt h.zeroExt a r).bind (fun v => ih v (arr.push a))
      intro v xs hv hx
      simpa [Spec.Verifier.powersFrom,hv] using hx
  have loop := forIn_fold (m := Build) (powersStep r) (List.range' 0 n) (.constant 1,#[])
  simp only [powersStep,bind_assoc,pure_bind] at loop
  unfold powers
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [loop]
  exact (go _ _ _).imp (fun xs hx => by simpa [Spec.Verifier.powers] using hx)

private def indexStep (p : Val × E) (r : Val) : Build (Val × E) := do
  return (← p.1.mul (← (Val.constant 1).add (← r.mul (.constant (1+p.2)))),p.2*p.2)

theorem indexMle_reads (w : Word → UInt64) (h : BaseWords w) (pt : List Val) :
    Reads w (indexMle pt) (fun v => eval w v = Spec.Verifier.indexMle (pt.map (eval w))) := by
  have go (xs : List Val) (v : Val) (g : E) :
      Reads w ((xs.foldlM indexStep (v,g)) >>= fun p => pure p.1)
        (fun z => eval w z = Spec.Verifier.indexMleFrom g (xs.map (eval w)) (eval w v)) := by
    induction xs generalizing v g with
    | nil => exact Reads.pure w v rfl
    | cons r xs ih =>
      simp only [List.foldlM_cons,indexStep,bind_assoc,pure_bind,List.map_cons,Spec.Verifier.indexMleFrom,pow_two]
      apply Reads.calc (v := eval w) (fun a => Spec.Verifier.indexMleFrom (g*g) (xs.map (eval w)) (eval w v*(1+a)))
        (by simpa only [eval_constant] using mul_reads w h.oneExt h.zeroExt r (.constant (1+g)))
      intro rg
      apply Reads.calc (v := eval w) (fun a => Spec.Verifier.indexMleFrom (g*g) (xs.map (eval w)) (eval w v*a))
        (by simpa only [eval_constant] using (Emits.reads (add_emits w h.oneExt (.constant 1) rg)))
      intro a
      exact (mul_reads w h.oneExt h.zeroExt v a).bind (fun z => ih z (g*g)) (fun _ _ hv hx =>
          by simpa only [hv] using hx)
  have loop := forIn_fold (m := Build) indexStep pt (.constant 1,gen)
  simp only [indexStep,bind_assoc,pure_bind] at loop
  simp only [indexMle,loop]
  simpa only [Spec.Verifier.indexMle,eval_constant] using go pt (.constant 1) gen

end VerifierCircuit.Proof
