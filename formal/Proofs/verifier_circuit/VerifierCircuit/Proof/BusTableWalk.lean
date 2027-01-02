module

public import VerifierCircuit.Proof.BusTableAllocation
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusGkrStep

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem lift_forIn {α β : Type} (xs : List α) (b : β) (f : α → β → Build (ForInStep β)) :
    (liftM (forIn xs b f) : Walk β) = forIn xs b (fun x a => liftM (f x a)) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons,liftM_bind]
    congr 1
    funext s
    cases s with
    | done => simp
    | yield v => exact ih v

open LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (tables Table)

def RowsBound (rs : List TableEvaluations) (s : Builder) := ∀ r ∈ rs, ListBound r.1 s ∧ ListBound r.2 s

private theorem stockWeights_len (hs : List Nat) (bp pt : List E) :
    (LeanVM.Protocol.Verifier.tableWeights hs bp pt).length = hs.length := by
  unfold LeanVM.Protocol.Verifier.tableWeights
  generalize pt.zipIdx = xs
  generalize hd : hs.map (fun _ => (1 : E)) = init
  have n : init.length = hs.length := by simpa using congrArg List.length hd.symm
  clear hd
  induction xs generalizing init with
  | nil => exact n
  | cons x xs ih => apply ih; simp [n]

private theorem term_tables (hs : List Nat) (gs : StockGrid) (weights : List E)
    (hh : hs.length = tables.length) (hg : gs.length = tables.length) (hw : weights.length = tables.length) :
    (tables.zip (hs.zip (gs.zip weights))).map (fun (t,k,_,_) => (t,k)) = tables.zip hs := by
  apply List.ext_getElem (by simp [hh,hg,hw])
  intro i hi _
  simp

private def stockAfterTable (hs : List Nat) (gs : StockGrid) (fp pt weights : List E) (claim : E) :
    VerifierProgram StockRows := do
  let rows ← stockTableRows pt (tables.zip hs)
  let final := stockTerminal fp (tables.zip (hs.zip (gs.zip weights))) rows 0
  VerifierProgram.require (final = claim)
  return rows

private theorem stock_table_grouped (hs : List Nat) (gs : StockGrid) (fp bp : List E) (target : E)
    (hh : hs.length = tables.length) (hg : gs.length = tables.length) :
    LeanVM.Protocol.Verifier.tableSumcheck hs gs fp bp target = (do
      let (cs,v) ← LeanVM.Protocol.Verifier.sumcheck target 4 (List.replicate (hs.foldl max 0) none)
      let pt := cs.reverse
      stockAfterTable hs gs fp pt (LeanVM.Protocol.Verifier.tableWeights hs bp pt) v) := by
  unfold LeanVM.Protocol.Verifier.tableSumcheck
  dsimp only []
  congr 1
  funext p
  rcases p with ⟨cs,v⟩
  simp only [tableTerms_split,term_tables hs gs _ hh hg ((stockWeights_len hs bp cs.reverse).trans hh),
    VerifierCircuit.Proof.stock_bind_assoc,stockAfterTable]
  rfl

theorem stock_table_rows (hs : List Nat) (gs : StockGrid) (fp bp : List E) (target : E)
    (hh : hs.length=tables.length) (hg : gs.length=tables.length) :
    LeanVM.Protocol.Verifier.tableSumcheck hs gs fp bp target = (do
      let (cs,claim) ← LeanVM.Protocol.Verifier.sumcheck target 4 (List.replicate (hs.foldl max 0) none)
      let pt := cs.reverse
      let weights := LeanVM.Protocol.Verifier.tableWeights hs bp pt
      let rows ← stockTableRows pt (tables.zip hs)
      let final := stockTerminal fp (tables.zip (hs.zip (gs.zip weights))) rows 0
      VerifierProgram.require (final=claim)
      pure rows) := stock_table_grouped hs gs fp bp target hh hg

end VerifierCircuit.Proof
