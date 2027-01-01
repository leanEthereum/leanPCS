module

public import VerifierCircuit.Proof.WalkFolds
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

def rowBit (rows i : Nat) := eOfNat ((rows >>> i) % 2)

private def padStep (p : Val) (pair : Val × Val) : Build Val := do
  let z ← (Val.constant 1).add pair.2
  (← z.mul pair.1).add (← (← z.add pair.1).mul p)

private theorem pad_step (w : Word → UInt64) (h : BaseWords w) (p r b : Val) :
    Reads w (padStep p (r,b)) (fun v => eval w v =
      (1+eval w b)*eval w r + (1+eval w b+eval w r)*eval w p) := by
  apply Reads.calc (v := eval w) (fun z => z * eval w r + (z + eval w r)*eval w p)
    (by simpa using Emits.reads (add_emits w h.oneExt (.constant 1) b))
  intro z
  apply Reads.calc (v := eval w) (fun a => a + (eval w z + eval w r)*eval w p) (mul_reads w h.oneExt h.zeroExt z r)
  intro a
  apply Reads.calc (v := eval w) (fun b => eval w a + b*eval w p) (Emits.reads (add_emits w h.oneExt z r))
  intro b
  apply Reads.calc (v := eval w) (fun c => eval w a + c) (mul_reads w h.oneExt h.zeroExt b p)
  exact fun c => Emits.reads (add_emits w h.oneExt a c)

private theorem zip_values (w : Word → UInt64) (pt bs : List Val) (n start : Nat)
    (hb : bs.map (eval w) = (List.range' start (pt.length+1)).map (rowBit n)) (v : E) :
    (pt.zip bs).foldl (fun p (r,b) => (1+eval w b)*eval w r+(1+eval w b+eval w r)*p) v =
      ((pt.map (eval w)).zipIdx start).foldl (fun p (r,i) => (1+rowBit n i)*r+(1+rowBit n i+r)*p) v := by
  induction pt generalizing bs start v with
  | nil => simp
  | cons r rs ih =>
    cases bs with
    | nil => simp [List.range'_succ] at hb
    | cons b bs =>
      simp only [List.length_cons,List.range'_succ,List.map_cons,List.cons.injEq] at hb
      simp only [List.zip_cons_cons,List.foldl_cons,List.map_cons,List.zipIdx_cons,hb.1]
      apply ih
      simpa only [List.range'_succ,List.map_cons] using hb.2

theorem paddingWeight_back (w : Word → UInt64) (h : BaseWords w) (pt bs : List Val) :
    Reads w (paddingWeight pt bs) (fun _ => True) := by
  apply Reads.guarded
  intro _
  have loop := forIn_fold (m := Build) padStep (pt.zip bs) (.constant 1)
  simp only [padStep,bind_assoc] at loop
  simp only [loop]
  apply (Reads.fold w padStep (eval w)
    (fun p (r,b) => (1+eval w b)*eval w r+(1+eval w b+eval w r)*p)
    (fun p (r,b) => pad_step w h p r b) _ (.constant 1)).bind
    (Q := fun _ _ => True)
  · intro p
    apply (Emits.reads (add_emits w h.oneExt (.constant 1) bs.getLast!)).bind (fun v =>
        mul_reads w h.oneExt h.zeroExt v p)
    exact fun _ _ _ _ => trivial
  · exact fun _ _ _ _ => trivial

theorem paddingWeight_stock (w : Word → UInt64) (h : BaseWords w) (pt bs : List Val) (n : Nat)
    (hb : bs.map (eval w) = (List.range (pt.length+1)).map (rowBit n)) :
    Reads w (paddingWeight pt bs) (fun v => eval w v = Spec.Verifier.paddingWeight (pt.map (eval w)) n) := by
  have len : bs.length = pt.length+1 := by simpa using congrArg List.length hb
  have top : eval w bs.getLast! = rowBit n pt.length := by
    rw [List.getLast!_eq_getElem!,len,Nat.add_sub_cancel,eval_getElem!,hb]
    simp [List.getD,List.range_succ]
  have loop := forIn_fold (m := Build) padStep (pt.zip bs) (.constant 1)
  simp only [padStep,bind_assoc] at loop
  simp only [paddingWeight,len,guard_true,pure_bind,loop]
  apply (Reads.fold w padStep (eval w)
    (fun p (r,b) => (1+eval w b)*eval w r+(1+eval w b+eval w r)*p)
    (fun p (r,b) => pad_step w h p r b) _ (.constant 1)).bind
    (Q := fun p out => eval w out = (1+eval w bs.getLast!)*eval w p)
  · intro p
    apply (Emits.reads (add_emits w h.oneExt (.constant 1) bs.getLast!)).bind (fun v =>
        mul_reads w h.oneExt h.zeroExt v p)
    intro v out hv hout
    simpa [hv] using hout
  · intro p out hp ho
    rw [ho,top,hp,eval_constant,zip_values w pt bs n 0 (by simpa [← List.range_eq_range'] using hb)]
    simp [Spec.Verifier.paddingWeight,rowBit]

theorem constraints_stock (w : Word → UInt64) (h : BaseWords w) (t : Spec.Verifier.Table)
    (ht : t ∈ Spec.Verifier.tables) (xs : List Val) :
    Reads w (constraints t xs) (fun cs => cs.map (eval w) = t.constraints (xs.map (eval w)) ∧
      cs.length = t.nConstraints) := by
  have jump (a b v : Val) : Reads w (do pure [← b.add (← a.mul v),← a.mul (← b.add (.constant 1))])
      (fun cs => cs.map (eval w) = [eval w b + eval w a * eval w v,eval w a * (eval w b+1)] ∧ cs.length = 2) := by
    apply (mul_reads w h.oneExt h.zeroExt a v).bind (Q := fun av cs =>
      cs.map (eval w) = [eval w b + eval w av,eval w a*(eval w b+1)] ∧ cs.length = 2)
    · intro av
      apply (Emits.reads (add_emits w h.oneExt b av)).bind (Q := fun x cs =>
        cs.map (eval w) = [eval w x,eval w a*(eval w b+1)] ∧ cs.length = 2)
      · intro x
        apply (Emits.reads (add_emits w h.oneExt b (.constant 1))).bind (Q := fun y cs =>
          cs.map (eval w) = [eval w x,eval w a*eval w y] ∧ cs.length = 2)
        · intro y
          apply (mul_reads w h.oneExt h.zeroExt a y).bind (fun z => Reads.pure w _ (P := (· = [x,z])) rfl)
          rintro z _ hz rfl
          simp [hz]
        · intro y cs hy hi
          simpa [hy] using hi
      · intro x cs hx hi; simpa [hx] using hi
    · intro av cs hav hi; simpa [hav] using hi
  simp only [Spec.Verifier.tables,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> try exact Reads.pure w [] ⟨rfl,rfl⟩
  let i := Spec.Verifier.columnIndexByName Spec.Verifier.jumpColumns
  change Reads w (do pure [← xs[i "b"]!.add (← xs[i "v_cond"]!.mul xs[i "w"]!),
    ← xs[i "v_cond"]!.mul (← xs[i "b"]!.add (.constant 1))])
    (fun cs => cs.map (eval w) = Spec.Verifier.jumpConstraints (xs.map (eval w)) ∧ cs.length = 2)
  simpa only [Spec.Verifier.jumpConstraints,eval_getElem!,i] using
    jump xs[Spec.Verifier.columnIndexByName Spec.Verifier.jumpColumns "v_cond"]!
      xs[Spec.Verifier.columnIndexByName Spec.Verifier.jumpColumns "b"]!
      xs[Spec.Verifier.columnIndexByName Spec.Verifier.jumpColumns "w"]!

end VerifierCircuit.Proof
