module

public import VerifierCircuit.Proof.WalkAlgebra
public import Spec.VerifierCircuit.Bus
import Std.Data.TreeMap.Lemmas
import LeanVM.ToMathlib.List
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Reads.calc {α β γ δ : Type} {w : Word → UInt64} {f : Build α} {g : α → Build β}
    {v : α → γ} {out : β → δ} {b : γ} (k : γ → δ) (hf : Reads w f (fun a => v a = b))
    (hg : ∀ a, Reads w (g a) (fun y => out y = k (v a))) : Reads w (f >>= g) (fun y => out y = k b) :=
  hf.bind hg (fun _ _ e h => e ▸ h)

def termValue (w : Word → UInt64) (col : Nat → E) (t : List Nat × Val) :=
  eval w t.2 * (t.1.map col).prod

def formValue (w : Word → UInt64) (f : SymForm) (col : Nat → E) :=
  (f.toList.map (termValue w col)).sum

private theorem insert_sum (w : Word → UInt64) (col : Nat → E) (f : SymForm) (m : List Nat) (v : Val) :
    formValue w (f.insert m v) col =
      termValue w col (m,v) + ((f.toList.filter (fun p => decide (m ≠ p.1))).map (termValue w col)).sum := by
  have perm := (Std.TreeMap.toList_insert_perm (t := f) (k := m) (v := v)).map (termValue w col)
  simpa [formValue] using perm.sum_eq

private theorem insert_add (w : Word → UInt64) (col : Nat → E) (f : SymForm) (m : List Nat) (v : Val)
    (d : E) (hv : eval w v = eval w (f.getD m (.constant 0)) + d) :
    formValue w (f.insert m v) col = formValue w f col + d * (m.map col).prod := by
  rw [insert_sum]
  rw [Std.TreeMap.getD_eq_getD_getElem?] at hv
  cases he : f[m]? with
  | none =>
    have keep : f.toList.filter (fun p => decide (m ≠ p.1)) = f.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨k,c⟩ hk
      have h := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hk
      by_cases eq : m = k
      · subst k; rw [he] at h; contradiction
      · simp [eq]
    rw [keep]
    simp [termValue,formValue,he] at hv ⊢
    rw [hv,add_comm]
  | some old =>
    have unchanged : (f.insert m old).toList = f.toList := by
      apply Std.TreeMap.equiv_iff_toList_eq.mp
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro k
      by_cases eq : m = k
      · subst k; simp [he]
      · simp [Std.TreeMap.getElem?_insert,eq]
    have previous := insert_sum w col f m old
    unfold formValue at previous
    rw [unchanged] at previous
    change _ = (f.toList.map (termValue w col)).sum + _
    rw [previous]
    simp only [termValue,he,Option.getD_some] at hv ⊢
    rw [hv]
    ring

theorem form_evaluate_terms (f : LeanVM.Protocol.Verifier.Form) (col : Nat → E) :
    f.evaluate col = (f.terms.map (fun t => t.2 * (t.1.map col).prod)).sum := by
  simp only [LeanVM.Protocol.Verifier.Form.evaluate,LeanVM.Protocol.Verifier.sumE,← List.sum_eq_foldl]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [← List.foldl_mul_eq_mul_prod, List.foldl_map]

private theorem add_term (ts : List (List Nat × E)) (m : List Nat) (c : E) (col : Nat → E) :
    ((LeanVM.Protocol.Verifier.addTerm ts m c).map (fun t => t.2 * (t.1.map col).prod)).sum =
    (ts.map (fun t => t.2 * (t.1.map col).prod)).sum + c * (m.map col).prod := by
  induction ts with
  | nil => simp [LeanVM.Protocol.Verifier.addTerm]
  | cons t ts ih =>
    obtain ⟨k,v⟩ := t
    by_cases h : k = m
    · subst k; simp [LeanVM.Protocol.Verifier.addTerm,add_mul,add_right_comm]
    · simp [LeanVM.Protocol.Verifier.addTerm,h,ih,add_assoc]

theorem form_addScaled_value (f g : LeanVM.Protocol.Verifier.Form) (k : E) (col : Nat → E) :
    (f.addScaled g k).evaluate col = f.evaluate col + k * g.evaluate col := by
  simp only [form_evaluate_terms,LeanVM.Protocol.Verifier.Form.addScaled]
  generalize f.terms = init
  induction g.terms generalizing init with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih,add_term]
    simp only [List.map_cons,List.sum_cons]
    ring

private theorem add_terms (w : Word → UInt64) (h : BaseWords w) (f : SymForm)
    (ts : List (List Nat × Val)) (k : Val) (col : Nat → E) :
    Reads w (f.addTerms ts k) (fun g => formValue w g col =
      formValue w f col + eval w k * (ts.map (termValue w col)).sum) := by
  induction ts generalizing f with
  | nil => apply Reads.pure; simp
  | cons t ts ih =>
    obtain ⟨m,c⟩ := t
    simp only [SymForm.addTerms,List.foldlM_cons,bind_assoc,pure_bind]
    apply Reads.calc (v := eval w) (out := fun g => formValue w g col) (fun d =>
        formValue w f col + d * (m.map col).prod +
      eval w k * (ts.map (termValue w col)).sum) (mul_reads w h.oneExt h.zeroExt k c) ?_ |>.imp
    · intro g hg
      rw [hg]
      simp [termValue]; ring
    · intro d
      apply (Emits.reads (add_emits w h.oneExt (f.getD m (.constant 0)) d)).bind (fun v => ih (f.insert m v))
      intro v g hv hg
      rw [hg,insert_add w col _ _ _ _ hv]

theorem addForm_values (w : Word → UInt64) (h : BaseWords w) (f g : SymForm) (k : Val) (col : Nat → E) :
    Reads w (f.addTerms g.toList k)
    (fun out => formValue w out col = formValue w f col + eval w k * formValue w g col) :=
  add_terms w h _ _ k col

/-- Independent of term order, including repeated monomials in the input form. -/
theorem addTerms_stock (w : Word → UInt64) (h : BaseWords w) (f : SymForm) (stock : LeanVM.Protocol.Verifier.Form) (g :
                                                                                                                     LeanVM.Protocol.Verifier.Form) (k : Val) (col : Nat → E) (hf : formValue w f col = stock.evaluate col) :
    Reads w (f.addTerms ((g.terms.mergeSort (fun a b => compare a.1 b.1 != .gt)).map fun (m,c) => (m,Val.constant c)) k)
      (fun out => formValue w out col = (stock.addScaled g (eval w k)).evaluate col) := by
  apply (add_terms w h _ _ k col).imp
  intro out ho
  rw [ho,form_addScaled_value,hf,form_evaluate_terms g]
  congr 2
  have perm := (List.mergeSort_perm g.terms (fun a b => compare a.1 b.1 != .gt)).map
    (fun (t : List Nat × E) => t.2 * (t.1.map col).prod)
  simpa [List.map_map,Function.comp_def,termValue] using perm.sum_eq

theorem eval_getElem! (w : Word → UInt64) (vs : List Val) (i : Nat) :
    eval w vs[i]! = (vs.map (eval w)).getD i 0 := by
  by_cases hi : i < vs.length
  · simp [getElem!_pos,List.getD,hi]
  · simp [getElem!_neg,hi,List.getD]
    change eval w (.constant 0) = 0
    simp

theorem form_evaluate_stock (w : Word → UInt64) (h : BaseWords w) (f : SymForm) (vs : List Val) :
    Reads w (f.evaluate vs) (fun x => eval w x = formValue w f ((vs.map (eval w)).getD · 0)) := by
  let col := fun i => (vs.map (eval w)).getD i 0
  have mon (m : List Nat) (c : Val) : Reads w (m.foldlM (fun v i => v.mul vs[i]!) c)
      (fun x => eval w x = eval w c * (m.map col).prod) := by
    rw [← List.foldl_mul_eq_mul_prod,List.foldl_map]
    apply Reads.fold
    intro a i
    simpa only [col,eval_getElem!] using mul_reads w h.oneExt h.zeroExt a vs[i]!
  unfold SymForm.evaluate formValue
  rw [List.sum_eq_foldl,List.foldl_map]
  apply (Reads.fold w _ (eval w) (fun a t => a + termValue w col t) _ f.toList (.constant 0)).imp
  · intro x hx; simpa only [eval_constant] using hx
  · rintro a ⟨m,c⟩
    apply (mon m c).bind (fun z => Emits.reads (add_emits w h.oneExt a z))
    intro z x hz hx
    simpa only [hz,termValue] using hx

end VerifierCircuit.Proof
