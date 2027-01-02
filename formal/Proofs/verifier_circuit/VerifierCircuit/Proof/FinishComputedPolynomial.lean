module

public import VerifierCircuit.Proof.FinishComputedCells
import VerifierCircuit.Proof.BusOffsetPolynomials

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

structure CellRun {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run {x b} : f.run s = some (x,b) → RecordingGrowth s b ∧ P x b

theorem CellRun.pure {α : Type} {s : Builder} {x : α} {P : α → Builder → Prop} (h : P x s) :
    CellRun s (pure x) P := ⟨fun r => by cases r; exact ⟨growthInvariant.refl _,h⟩⟩

theorem CellRun.bind {α β : Type} {s : Builder} {f : Build α} {k : α → Build β} {P : α → Builder → Prop}
    {Q : β → Builder → Prop}
    (h : CellRun s f P) (next : ∀ x b, RecordingGrowth s b → P x b → CellRun b (k x) Q) : CellRun s (f >>= k) Q := by
  constructor; intro x t re; rw [StateT.run_bind] at re
  obtain ⟨⟨y,b⟩,first,rest⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g,ok⟩ := h.run first
  obtain ⟨tail,last⟩ := (next y b g ok).run rest
  exact ⟨growthInvariant.trans g tail,last⟩

theorem CellRun.ofKeep {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
    (keep : KeepsPorts f) (post : ∀ {x b}, f.run s = some (x,b) → P x b) : CellRun s f P :=
  ⟨fun r => ⟨keep.eq r,post r⟩⟩

abbrev Known (b : Builder) (v : Val) := ComputedVal (fun _ => False) b v
abbrev Coeffs (s : Builder) (xs : List Val) := ∀ v ∈ xs, Known s v ∧ v.offset = 0

private theorem evalPairs {s : Builder} (r : Val) (xs : List Val) (hs : ForestReady s) (cs : Coeffs s xs) :
    CellRun s (foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs) (fun tail t => Coeffs t tail) := by
  match xs with
  | [] => exact .pure (by simp [Coeffs])
  | [a] => exact ⟨fun raw => by simp [foldPairs, Option.failure_eq_none] at raw⟩
  | a::b::rest =>
    have ha := cs a (by simp)
    have hb := cs b (by simp)
    simp only [foldPairs,bind_assoc]
    apply (CellRun.ofKeep (KeepsPorts.add a b) (P := fun v t => Known t v ∧ v.offset = 0)
      (fun run => ⟨computed_add ha.1 hb.1 run,(add_zero_offsets a b ha.2 hb.2).run run⟩)).bind
    rintro v u g ⟨cv,zv⟩
    apply (CellRun.ofKeep (KeepsPorts.mul r v) (P := fun v t => Known t v ∧ v.offset = 0)
      (fun run => ⟨computed_mul_right zv cv run,(mul_offset_zero r v (.inr zv)).run run⟩)).bind
    rintro m e p ⟨cm,zm⟩
    have before := growthInvariant.trans g p
    apply (CellRun.ofKeep (KeepsPorts.add a m) (P := fun v t => Known t v ∧ v.offset = 0)
      (fun run => ⟨computed_add (ha.1.grow hs before) cm run,(add_zero_offsets a m ha.2 zm).run run⟩)).bind
    rintro n f q ⟨cn,zn⟩
    have head := growthInvariant.trans before q
    have hf := head.forest hs
    apply (evalPairs r rest hf (fun x mem => let ⟨c,z⟩ := cs x (by simp [mem]); ⟨c.grow hs head,z⟩)).bind
    intro tail b gtail htail
    exact .pure (by simpa only [Coeffs,List.forall_mem_cons] using And.intro (And.intro (cn.grow hf gtail) zn) htail)

/-- Multilinear evaluation of unshifted computed coefficients has computed cells for arbitrary evaluation
coordinates. -/
theorem computed_multilinear {s t xs pt v} (hs : ForestReady s)
    (cs : ∀ a ∈ xs, ComputedVal (fun _ => False) s a ∧ a.offset = 0)
    (run : (multilinearEval xs pt).run s = some (v,t)) : ComputedVal (fun _ => False) t v ∧ v.offset = 0 := by
  have fold (ys : List Val) (ys' : List Val) {b : Builder} (hb : ForestReady b) (hc : Coeffs b ys') :
      CellRun b (ys.foldlM (fun vs r => foldPairs (fun a b => do a.add (← r.mul (← a.add b))) vs) ys') (fun vs b =>
          Coeffs b vs) := by
    induction ys generalizing ys' b with
    | nil => exact .pure hc
    | cons r rs ih =>
      rw [List.foldlM_cons]
      exact (evalPairs r ys' hb hc).bind (fun vs _ g h => ih vs (g.forest hb) h)
  unfold multilinearEval at run
  obtain ⟨⟨_,b⟩,guardRun,rest⟩ := Option.bind_eq_some_iff.mp run
  have g := (show KeepsPorts _ from keepPorts_guard _).eq guardRun
  obtain ⟨⟨ys,c⟩,rr,last⟩ := Option.bind_eq_some_iff.mp rest
  have ⟨_,known⟩ := (fold pt xs (g.forest hs) (fun a m => ⟨(cs a m).1.grow hs g,(cs a m).2⟩)).run rr
  cases ys with
  | nil => cases last
  | cons a as => cases last; exact known _ (by simp)

/-- The final Horner step only needs the first coefficient and the unshifted challenge to have computed cells. -/
theorem computed_horner {s t cs r v c} (hs : ForestReady s) (head : cs.head? = some c)
    (cr : ComputedVal (fun _ => False) s r) (zr : r.offset = 0) (cc : ComputedVal (fun _ => False) s c)
    (run : (polyEval cs r).run s = some (v,t)) : ComputedVal (fun _ => False) t v := by
  cases cs with
  | nil => cases head
  | cons a tail =>
    cases head
    simp only [polyEval,List.reverse_cons,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure] at run
    obtain ⟨⟨acc,b⟩,preRun,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨m,e⟩,prod,last'⟩ := Option.bind_eq_some_iff.mp last
    have g := (show KeepsPorts _ from polyEval_ports tail r).eq preRun
    have h := (KeepsPorts.mul (inv := growthInvariant) acc r).eq prod
    exact computed_add (computed_mul_right zr (cr.grow hs g) prod) (cc.grow hs (growthInvariant.trans g h)) last'

end VerifierCircuit.Proof
