module

public import VerifierCircuit.Proof.BusPadding
import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Reads.forallOf {α ι : Type} [Nonempty ι] {w : Word → UInt64} {f : Build α} {P : ι → α → Prop}
    (reads : ∀ i, Reads w f (P i)) : Reads w f (fun x => ∀ i, P i x) := by
  constructor
  intro s x t he raw
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨((reads i).read he raw).1,fun j => ((reads j).read he raw).2⟩

def blockFormCells (block : LeanVM.Protocol.Verifier.BusBlock) (ws : List Val) (shift : Val) : Build SymForm := do
  let mut form : SymForm := ({} : SymForm).insert [] shift
  for (coord,i) in block.coordinates.zipIdx do
    let terms := (coord.terms.mergeSort (fun a b => compare a.1 b.1 != .gt)).map fun (m,c) => (m,Val.constant c)
    form ← form.addTerms terms ws[i]!
  return form

def FormMatches (w : Word → UInt64) (f : SymForm) (g : LeanVM.Protocol.Verifier.Form) :=
  ∀ col, formValue w f col = g.evaluate col

private def actualForm (w : Word → UInt64) (f : SymForm) : LeanVM.Protocol.Verifier.Form :=
  ⟨f.toList.map (fun (m,c) => (m,eval w c))⟩

private theorem actual_matches (w : Word → UInt64) (f : SymForm) : FormMatches w f (actualForm w f) := by
  intro col
  simp only [formValue,actualForm,form_evaluate_terms,List.map_map,Function.comp_def]
  rfl

theorem blockForm_stock (w : Word → UInt64) (h : BaseWords w) (block : LeanVM.Protocol.Verifier.BusBlock)
    (ws : List Val) (shift : Val) : Reads w (blockFormCells block ws shift)
      (fun f => FormMatches w f (LeanVM.Protocol.Verifier.blockForm block (ws.map (eval w)) (eval w shift))) := by
  let step := fun (f : SymForm) (p : LeanVM.Protocol.Verifier.Form × Nat) =>
    f.addTerms ((p.1.terms.mergeSort (fun a b => compare a.1 b.1 != .gt)).map fun (m,c) => (m,Val.constant c)) ws[p.2]!
  let next := fun (g : LeanVM.Protocol.Verifier.Form) (p : LeanVM.Protocol.Verifier.Form × Nat) =>
    g.addScaled p.1 ((ws.map (eval w)).getD p.2 0)
  let funcStep := fun (F : (Nat → E) → E) (p : LeanVM.Protocol.Verifier.Form × Nat) col =>
    F col + (ws.map (eval w)).getD p.2 0 * p.1.evaluate col
  have each (f : SymForm) (p : LeanVM.Protocol.Verifier.Form × Nat) :
      Reads w (step f p) (fun out => formValue w out = funcStep (formValue w f) p) := by
    apply (Reads.forallOf (P := fun col out => formValue w out col = funcStep (formValue w f) p col) ?_).imp
    · intro out ho; exact funext ho
    · intro col
      have add := addTerms_stock w h f (actualForm w f) p.1 ws[p.2]! col (actual_matches w f col)
      simpa only [step,funcStep,form_addScaled_value,← actual_matches w f col,eval_getElem!] using add
  have commute (xs : List (LeanVM.Protocol.Verifier.Form × Nat)) (a : LeanVM.Protocol.Verifier.Form) :
      xs.foldl funcStep a.evaluate = (xs.foldl next a).evaluate := by
    induction xs generalizing a with
    | nil => rfl
    | cons p xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      congr 1
      funext col
      exact (form_addScaled_value a p.1 _ col).symm
  let init : SymForm := ({} : SymForm).insert [] shift
  have start : formValue w init = (LeanVM.Protocol.Verifier.Form.const (eval w shift)).evaluate := by
    funext col
    change ([(termValue w col ([],shift))] : List E).sum = _
    simp [termValue,form_evaluate_terms,LeanVM.Protocol.Verifier.Form.const]
  have loop := forIn_fold (m := Build) step block.coordinates.zipIdx init
  simp only [step,init] at loop
  simp only [blockFormCells,loop,bind_pure]
  apply (Reads.fold w step (formValue w) funcStep each _ init).imp
  intro out ho col
  rw [ho,start,commute]
  rfl

theorem rowBit_eq (n i : Nat) : rowBit n i = (if n.testBit i then 1 else 0) := by
  simp only [rowBit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.shiftRight_eq_div_pow]
  split <;> rename_i hy
  · rw [hy]; rfl
  · have hz : n / 2^i % 2 = 0 := by omega
    rw [hz]; rfl

end VerifierCircuit.Proof
