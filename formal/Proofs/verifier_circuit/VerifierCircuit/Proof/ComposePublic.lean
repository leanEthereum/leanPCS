module

public import VerifierCircuit.Proof.FinishPublic
import Mathlib.Tactic.IntervalCases
public import VerifierCircuit.Statement
public import Spec.VerifierCircuit.Serialize

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private def encodeValues (xs : List E) := xs.flatMap (fun v => (words v).toList)

private theorem encode_inj {xs ys : List E} (h : encodeValues xs = encodeValues ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [encodeValues,words] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [encodeValues,words] at h
    | cons y ys =>
      change (words x).toList ++ encodeValues xs = (words y).toList ++ encodeValues ys at h
      simp only [words,Vector.toList_mk,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨c0,c1,c2,tail⟩ := h
      exact List.cons_eq_cons.mpr ⟨E.ext_c (congrArg K.ofLane c0) (congrArg K.ofLane c1) (congrArg K.ofLane c2),ih tail⟩

private theorem read_words (w : Word → UInt64) (x : Ext) : (words (readExt w x)).toList = x.toList.map w := by
  apply List.ext_getElem (by simp [words])
  intro j hj _
  have n : j < 3 := by simpa [words] using hj
  interval_cases j <;> simp [words,readExt]

def publicPortList (front : List Word) (point : List Ext) (value : Ext) :=
  front ++ (point ++ [value]).flatMap Vector.toList

/-- Decode the public ports of the fixed circuit, including the bytecode polynomial's point and value. -/
theorem public_ports_iff (w : Word → UInt64) (front : List Word) (length : front.length = 4) (point : List Ext)
    (value : Ext) (input : Security.Pi1.Input) (p : List E) (v : E) :
    (publicPortList front point value).toArray.map w = Statement.publicWords input p v ↔
    front.map w = (List.range 4).map
    (fun k => LeanVM.Protocol.KeccakHash.littleEndianLane ((input.toList.drop (8*k)).take 8).reverse 0) ∧
    point.map (readExt w) = p ∧ readExt w value = v := by
  let bytes := (List.range 4).map (fun k => LeanVM.Protocol.KeccakHash.littleEndianLane ((input.toList.drop (8*k)).take
                                                                                          8).reverse 0)
  have raw : ((point ++ [value]).flatMap Vector.toList).map w = encodeValues (point.map (readExt w) ++
      [readExt w value]) := by
    have e : (point ++ [value]).map (readExt w) = point.map (readExt w) ++ [readExt w value] := by simp
    rw [← e]
    simp only [encodeValues,List.flatMap_map,List.map_flatMap,read_words]
  have form : (publicPortList front point value).toArray.map w = Statement.publicWords input p v ↔
      front.map w ++ encodeValues (point.map (readExt w) ++ [readExt w value]) = bytes ++ encodeValues (p ++ [v]) := by
    rw [← Array.toList_inj]
    simp only [publicPortList,Statement.publicWords,Array.toList_map,List.toList_toArray,List.map_append,raw]
    rfl
  rw [form]
  constructor
  · intro eq
    have left := congrArg (List.take 4) eq
    have right := congrArg (List.drop 4) eq
    have lf : (front.map w).length = 4 := by simp [length]
    have lb : bytes.length = 4 := by simp [bytes]
    rw [← lf,List.take_left,lf,← lb,List.take_left] at left
    rw [← lf,List.drop_left,lf,← lb,List.drop_left] at right
    exact ⟨left,(List.append_inj_left' (encode_inj right) (by simp)),
      by simpa using congrArg List.getLast? (encode_inj right)⟩
  · rintro ⟨eq,pt,value⟩
    rw [eq,pt,value]

private theorem read_ext {read : Word → Option UInt64} {w : Word → UInt64} (x : Ext)
    (h : ∀ i ∈ x.toList, read i = some (w i)) :
    (do let ws ← x.mapM read; pure (E.ofLimbs ⟨ws[0]⟩ ⟨ws[1]⟩ ⟨ws[2]⟩)) = some (readExt w x) := by
  have go (xs : List Word) (hs : ∀ i ∈ xs, read i = some (w i)) : xs.mapM read = some (xs.map w) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.mapM_cons,hs a (by simp),ih (fun _ hi => hs _ (.tail _ hi))]
  have map := go x.toList h
  have eq : Array.toList <$> (Vector.toArray <$> x.mapM read) = x.toList.mapM read := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  rw [← eq] at map
  cases he : x.mapM read with
  | none => simp [he] at map
  | some y =>
    simp [he] at map
    have same : y = x.map w := Vector.toList_inj.mp (by rw [Vector.toList_map]; exact map)
    subst y
    simp [readExt]

theorem bytecodeClaim_reads (e : Encoding) (cells : Array UInt64) (w : Word → UInt64)
    (h : ∀ x ∈ e.bytecodePoint ++ [e.bytecodeValue], ∀ i ∈ x.toList, e.read cells i = some (w i)) :
    e.bytecodeClaim cells = some ⟨e.bytecodePoint.map (readExt w),readExt w e.bytecodeValue⟩ := by
  let ext := fun x : Ext => do let ws ← x.mapM (e.read cells); pure (E.ofLimbs ⟨ws[0]⟩ ⟨ws[1]⟩ ⟨ws[2]⟩)
  have run (x : Ext) (hx : x ∈ e.bytecodePoint ++ [e.bytecodeValue]) : ext x = some (readExt w x) := read_ext x (h x hx)
  have list (xs : List Ext) (includeAll : ∀ x ∈ xs, x ∈ e.bytecodePoint ++ [e.bytecodeValue]) :
      xs.mapM ext = some (xs.map (readExt w)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.mapM_cons,run a (includeAll _ (by simp)),ih (fun x hx => includeAll _ (.tail _ hx))]
  change (do let p ← e.bytecodePoint.mapM ext; let v ← ext e.bytecodeValue; pure
              (LeanVM.Protocol.Verifier.BytecodeClaim.mk p v)) =
      _
  simp [list _ (fun _ hi => List.mem_append_left _ hi),run e.bytecodeValue (by simp)]

end VerifierCircuit.Proof
