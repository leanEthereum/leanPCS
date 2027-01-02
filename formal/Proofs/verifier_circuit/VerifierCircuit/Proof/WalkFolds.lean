module

public import VerifierCircuit.Proof.BusForms
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem forIn_fold {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : β → α → m β) (xs : List α) (b : β) :
    forIn xs b (fun x a => do return .yield (← f a x)) = xs.foldlM f b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.forIn_cons,bind_assoc,pure_bind,List.foldlM_cons,ih]

/-- A run of `mapM` gives one output for each input. -/
theorem mapM_run_length {α β : Type} (f : α → Build β) (xs : List α) {s t : Builder} {ys : List β}
    (run : (xs.mapM f).run s = some (ys, t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => simp only [List.mapM_nil] at run; cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨y, u⟩, _, rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at rest
    obtain ⟨⟨zs, v⟩, rz, last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    simp [ih rz]

/-- The equality table of `n` points has `2^n` entries. -/
theorem eqKernel_size (pt : List Val) {s b : Builder} {vs : List Val}
    (run : (eqKernel pt).run s = some (vs, b)) : vs.length = 2 ^ pt.length := by
  unfold eqKernel at run
  generalize hlow : [Val.constant 1] = low at run
  have len : low.length = 1 := by rw [← hlow]; rfl
  rw [← Nat.mul_one (2 ^ pt.length), ← len]
  clear hlow len
  induction pt generalizing low s with
  | nil => cases run; simp
  | cons r pt ih =>
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨mid, u⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at first
    obtain ⟨⟨pairs, v⟩, rp, last⟩ := Option.bind_eq_some_iff.mp first
    cases last
    rw [ih _ rest]
    simp only [List.length_append, List.length_map, mapM_run_length _ _ rp, List.length_cons, pow_succ]
    rw [Nat.mul_assoc, Nat.two_mul]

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
    Reads w (eqKernel pt) (fun vs => vs.map (eval w) = LeanVM.Protocol.Verifier.eqKernel (pt.map (eval w))) := by
  unfold eqKernel LeanVM.Protocol.Verifier.eqKernel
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
    Reads w (powers r n) (fun xs => xs.map (eval w) = LeanVM.Protocol.Verifier.powers (eval w r) n) := by
  have go (indices : List Nat) (a : Val) (arr : Array Val) :
      Reads w ((indices.foldlM (powersStep r) (a,arr)) >>= fun p => pure p.2.toList)
        (fun xs => xs.map (eval w) = arr.toList.map (eval w) ++
            LeanVM.Protocol.Verifier.powersFrom (eval w a) (eval w r) indices.length) := by
    induction indices generalizing a arr with
    | nil => apply Reads.pure; simp [LeanVM.Protocol.Verifier.powersFrom]
    | cons i is ih =>
      simp only [List.foldlM_cons,powersStep,bind_assoc,pure_bind]
      apply (mul_reads w h.oneExt h.zeroExt a r).bind (fun v => ih v (arr.push a))
      intro v xs hv hx
      simpa [LeanVM.Protocol.Verifier.powersFrom,hv] using hx
  have loop := forIn_fold (m := Build) (powersStep r) (List.range' 0 n) (.constant 1,#[])
  simp only [powersStep,bind_assoc,pure_bind] at loop
  unfold powers
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [loop]
  exact (go _ _ _).imp (fun xs hx => by simpa [LeanVM.Protocol.Verifier.powers] using hx)

private def indexStep (p : Val × E) (r : Val) : Build (Val × E) := do
  return (← p.1.mul (← (Val.constant 1).add (← r.mul (.constant (1+p.2)))),p.2*p.2)

theorem indexMle_reads (w : Word → UInt64) (h : BaseWords w) (pt : List Val) :
    Reads w (indexMle pt) (fun v => eval w v = LeanVM.Protocol.Verifier.indexMle (pt.map (eval w))) := by
  have go (xs : List Val) (v : Val) (g : E) :
      Reads w ((xs.foldlM indexStep (v,g)) >>= fun p => pure p.1)
        (fun z => eval w z = LeanVM.Protocol.Verifier.indexMleFrom g (xs.map (eval w)) (eval w v)) := by
    induction xs generalizing v g with
    | nil => exact Reads.pure w v rfl
    | cons r xs ih =>
      simp only
          [List.foldlM_cons,indexStep,bind_assoc,pure_bind,List.map_cons,LeanVM.Protocol.Verifier.indexMleFrom,pow_two]
      apply Reads.calc (v := eval w) (fun a => LeanVM.Protocol.Verifier.indexMleFrom (g*g) (xs.map (eval w)) (eval w
                                                                                                               v*(1+a)))
        (by simpa only [eval_constant] using mul_reads w h.oneExt h.zeroExt r (.constant (1+g)))
      intro rg
      apply Reads.calc (v := eval w) (fun a => LeanVM.Protocol.Verifier.indexMleFrom (g*g) (xs.map (eval w)) (eval w
                                                                                                               v*a))
        (by simpa only [eval_constant] using (Emits.reads (add_emits w h.oneExt (.constant 1) rg)))
      intro a
      exact (mul_reads w h.oneExt h.zeroExt v a).bind (fun z => ih z (g*g)) (fun _ _ hv hx =>
          by simpa only [hv] using hx)
  have loop := forIn_fold (m := Build) indexStep pt (.constant 1,gen)
  simp only [indexStep,bind_assoc,pure_bind] at loop
  simp only [indexMle,loop]
  simpa only [LeanVM.Protocol.Verifier.indexMle,eval_constant] using go pt (.constant 1) gen

end VerifierCircuit.Proof
