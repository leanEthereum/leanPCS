module

public import VerifierCircuit.Proof.BusTableTerms
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusSide

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Table Form tables)

def tableTerminalCells (fs : FormGrid) (weights : Array Val) (cp fp : List Val) (rs : List TableEvaluations) :
    Build (Nat × Val) :=
  ((tables.zip rs).zipIdx).foldlM
    (fun state ((t,(_,vs)),i) => tableTermCells cp fp t fs[i]! weights[i]! vs state) (0,.constant 0)

private theorem indexed_terms {rs : List TableEvaluations} (ts : List Table) (hs : List Nat)
    (gs : StockGrid) (weights : List E) (hr : rs.length = ts.length) (hh : hs.length = ts.length)
    (hg : gs.length = ts.length) (hw : weights.length = ts.length) :
    ((ts.zip rs).zipIdx.map (fun ((t,_),i) => (t,hs[i]!,gs[i]!,weights.getD i 0))) =
      ts.zip (hs.zip (gs.zip weights)) := by
  apply List.ext_getElem (by simp [hr,hh,hg,hw])
  intro i hi _
  have pos : i < ts.length := by simpa [hr] using hi
  have ph : i < hs.length := hh ▸ pos
  have pg : i < gs.length := hg ▸ pos
  have pw : i < weights.length := hw ▸ pos
  simp [List.getD,List.getElem?_eq_getElem ph,List.getElem?_eq_getElem pg,List.getElem?_eq_getElem pw]

theorem tableTerminal_stock (w : Word → UInt64) (h : BaseWords w) (fs : FormGrid) (gs : StockGrid)
    (weights : Array Val) (hs : List Nat) (cp fp : List Val) (rs : List TableEvaluations)
    (rel : GridMatches w fs gs) (nr : rs.length = tables.length) (nh : hs.length = tables.length)
    (ng : gs.length = tables.length) (nw : weights.size = tables.length) :
    Reads w (tableTerminalCells fs weights cp fp rs) (fun p => (p.1,eval w p.2) =
      stockTerminal (cp.map (eval w)) (fp.map (eval w))
        (tables.zip (hs.zip (gs.zip (arrayValues w weights)))) (rs.map (rowValues w)) (0,0)) := by
  let cells := fun state (d : (Table × TableEvaluations) × Nat) =>
    tableTermCells cp fp d.1.1 fs[d.2]! weights[d.2]! d.1.2.2 state
  let pureTerm := fun state (d : (Table × TableEvaluations) × Nat) => termAt (cp.map (eval w)) (fp.map (eval w))
    d.1.1 gs[d.2]! (eval w weights[d.2]!) (d.1.2.2.map (eval w)) state
  let xs := (tables.zip rs).zipIdx
  let val := fun (p : Nat × Val) => (p.1,eval w p.2)
  have step (p : Nat × Val) (q : Nat × E) (item : (Table × TableEvaluations) × Nat)
      (hit : item ∈ xs) (eq : val p = q) : Reads w (cells p item) (fun x => val x = pureTerm q item) := by
    subst q
    have ht : item.1.1 ∈ tables := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hit)).1
    exact tableTerm_stock w h cp fp item.1.1 ht _ _ _ _ p (grid_row rel item.2)
  have run := Reads.foldRel cells pureTerm (fun x y => val x = y) (fun x => ⟨val x,rfl⟩) xs step
    (0,.constant 0) (0,0) (by simp [val])
  let descriptor := fun (d : (Table × TableEvaluations) × Nat) => (d.1.1,hs[d.2]!,gs[d.2]!,eval w weights[d.2]!)
  have fold (items : List ((Table × TableEvaluations) × Nat)) (p : Nat × E) :
      items.foldl pureTerm p = stockTerminal (cp.map (eval w)) (fp.map (eval w)) (items.map descriptor)
        (items.map (fun d => rowValues w d.1.2)) p := by
    induction items generalizing p with
    | nil => rfl
    | cons d ds ih => exact ih _
  have desc : xs.map descriptor = tables.zip (hs.zip (gs.zip (arrayValues w weights))) := by
    simpa only [xs,descriptor,eval_array_get] using
      indexed_terms (rs := rs) tables hs gs (arrayValues w weights) nr nh ng (by simpa [arrayValues] using nw)
  have rows : xs.map (fun d => rowValues w d.1.2) = rs.map (rowValues w) := by
    apply List.ext_getElem (by simp [xs,nr])
    intro i hi _
    simp [xs]
  exact run.imp (fun p hp => by simpa only [fold,desc,rows] using hp)

end VerifierCircuit.Proof
