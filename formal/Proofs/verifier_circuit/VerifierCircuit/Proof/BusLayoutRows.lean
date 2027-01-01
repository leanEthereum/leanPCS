module

public import VerifierCircuit.Proof.BusSide
public import VerifierCircuit.Proof.KeccakWindows
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (BusBlock Table busBlocks busLayout tables)

def atRows (counts : List Nat) (b : BusBlock) : BusBlock := { b with rows := counts.getD b.owner 0 }

private theorem tableRowsByIndex (hs ns : List Nat) (hh : hs.length = tables.length)
    (hn : ns.length = tables.length) :
    tables.zip (hs.zip ns) = tables.zipIdx.map fun (t,i) => (t,hs.getD i 0,ns.getD i 0) := by
  apply List.ext_getElem (by simp [hh,hn])
  intro i hi _
  have ii : i < tables.length := by simpa [hh,hn] using hi
  have ih : i < hs.length := hh ▸ ii
  have ic : i < ns.length := hn ▸ ii
  simp [List.getD,List.getElem?_eq_getElem ih,List.getElem?_eq_getElem ic]

private theorem table_index {t : Table} {i : Nat} (e : (t,i) ∈ tables.zipIdx) : t.opcode = i := by
  have eq : tables.map Table.opcode = List.range tables.length := rfl
  rw [zipIdx_range] at e
  obtain ⟨j,hj,hp⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  have bound := List.mem_range.mp hj
  have h := congrArg (fun xs : List Nat => xs[j]?) eq
  rw [List.getElem?_map,List.getElem?_eq_getElem bound,List.getElem?_range bound] at h
  simpa only [getElem!_pos tables j bound,Option.map_some,Option.some.injEq] using h

private def blocksFrom (coords : Table → List (List LeanVM.Protocol.Verifier.Form)) (hs ns : List Nat) :=
  (tables.zip (hs.zip ns)).flatMap fun (t,h,n) => (coords t).map (fun c => (⟨h,n,c,t.opcode⟩ : BusBlock))

private theorem blocks_rows (coords : Table → List (List LeanVM.Protocol.Verifier.Form)) (hs ns ms : List Nat)
    (hh : hs.length = tables.length) (hn : ns.length = tables.length) (hm : ms.length = tables.length) :
    blocksFrom coords hs ns = (blocksFrom coords hs ms).map (atRows ns) := by
  simp only [blocksFrom,tableRowsByIndex hs ns hh hn,tableRowsByIndex hs ms hh hm,
    List.flatMap_map,List.map_flatMap,Function.comp_def,List.map_map]
  apply List.flatMap_congr
  rintro ⟨t,i⟩ hi
  simp only [table_index hi,atRows]

theorem busBlocks_rows (hs ns ms : List Nat) (hh : hs.length = tables.length)
    (hn : ns.length = tables.length) (hm : ms.length = tables.length) :
    busBlocks hs ns = let (push,pull,count) := busBlocks hs ms
      (push.map (atRows ns),pull.map (atRows ns),count.map (atRows ns)) := by
  unfold busBlocks
  apply Prod.ext
  · exact blocks_rows (fun t => t.flushes.push) hs ns ms hh hn hm
  · apply Prod.ext
    · exact blocks_rows (fun t => t.flushes.pull) hs ns ms hh hn hm
    · simpa only [blocksFrom,List.map_map,Function.comp_def] using
        blocks_rows (fun t => t.countColumns.map (fun j => [LeanVM.Protocol.Verifier.Form.col j])) hs ns ms hh hn hm

theorem busLayout_rows (front : List Nat) (blocks : List BusBlock) (ns : List Nat) :
    busLayout front (blocks.map (atRows ns)) = busLayout front blocks := by
  simp [busLayout,List.map_map,Function.comp_def,atRows]

private theorem blocks_owner (coords : Table → List (List LeanVM.Protocol.Verifier.Form)) (hs ns : List Nat)
    (hh : hs.length = tables.length) (hn : ns.length = tables.length)
    {b : BusBlock} (mem : b ∈ blocksFrom coords hs ns) :
    b.owner < tables.length ∧ b.logRows = hs.getD b.owner 0 ∧ b.rows = ns.getD b.owner 0 := by
  simp only [blocksFrom,tableRowsByIndex hs ns hh hn,List.flatMap_map,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨⟨t,i⟩,hi,c,_,rfl⟩ := mem
  have bound := hi
  rw [zipIdx_range] at bound
  obtain ⟨j,hj,e⟩ := List.mem_map.mp bound
  have pos : j = i := congrArg Prod.snd e
  simp only [table_index hi,← pos,List.mem_range.mp hj,true_and]

theorem busBlocks_owner (hs ns : List Nat) (hh : hs.length = tables.length) (hn : ns.length = tables.length)
    (b : BusBlock) (mem : b ∈ (busBlocks hs ns).1 ++ (busBlocks hs ns).2.1 ++ (busBlocks hs ns).2.2) :
    b.owner < tables.length ∧ b.logRows = hs.getD b.owner 0 ∧ b.rows = ns.getD b.owner 0 := by
  simp only [List.mem_append] at mem
  rcases mem with (m | m) | m
  · exact blocks_owner (fun t => t.flushes.push) hs ns hh hn m
  · exact blocks_owner (fun t => t.flushes.pull) hs ns hh hn m
  · apply blocks_owner (fun t => t.countColumns.map fun j => [LeanVM.Protocol.Verifier.Form.col j]) hs ns hh hn
    simpa only [blocksFrom,busBlocks,List.map_map,Function.comp_def] using m

def padBits (n k : Nat) : List E := (List.range (k+1)).map (fun i => if n.testBit i then 1 else 0)

theorem paddingForBlock (w : Word → UInt64) (pt pads : List Val) (hs ns : List Nat) (b : BusBlock)
    (hh : hs.length = tables.length) (hn : ns.length = tables.length)
    (mem : b ∈ (busBlocks hs ns).1 ++ (busBlocks hs ns).2.1 ++ (busBlocks hs ns).2.2)
    (values : pads.map (eval w) = List.zipWith (fun k n => LeanVM.Protocol.Verifier.paddingWeight ((pt.map (eval
                                                                                                             w)).take
                                                                                                                 k) n)
                                                                                                                     hs
        ns) :
    eval w pads[b.owner]! = LeanVM.Protocol.Verifier.paddingWeight ((pt.map (eval w)).take b.logRows) b.rows := by
  obtain ⟨bound,rows,count⟩ := busBlocks_owner hs ns hh hn b mem
  have h₁ : b.owner < hs.length := hh ▸ bound
  have h₂ : b.owner < ns.length := hn ▸ bound
  rw [eval_getElem!,values,rows,count]
  simp [List.getD,List.getElem?_zipWith,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂]

end VerifierCircuit.Proof
