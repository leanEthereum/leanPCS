module

public import VerifierCircuit.Proof.FinishOperations
import Batteries.Control.Lemmas
import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A cell outside the gate list survives both gate optimizations. -/
def CoveredWord (s : Builder) (i : Word) := i ∈ externalSlots s.circuit ∨ ∃ k : UInt64, s.constants[k]? = some i

theorem CoveredWord.address {s : Builder} (ready : FinishReady s) {i : Word} (word : CoveredWord s i) :
    i < s.parent.size ∧ Addressable s i := by
  rcases word with ext | ⟨k,pin⟩
  · exact external_address ready ext
  · exact pin_address ready pin

def Cached (s t : Builder) := ∀ (k : UInt64) (i : Word), s.constants[k]? = some i → t.constants[k]? = some i

private theorem const_cache {s t : Builder} {k : UInt64} {j : Word} (run : (Word.constant k).run s = some (j,t)) :
    Cached s t ∧ t.constants[k]? = some j := by
  cases h : s.constants[k]? with
  | some i => simp [Word.constant,h] at run; obtain ⟨rfl,rfl⟩ := run; exact ⟨fun _ _ e => e,h⟩
  | none =>
    simp [Word.constant,h,Word.free] at run; obtain ⟨rfl,rfl⟩ := run
    refine ⟨?_,by simp⟩
    intro v j pin
    by_cases eq : k = v
    · subst v; rw [h] at pin; contradiction
    · simpa [Std.TreeMap.getElem?_insert,eq] using pin

private theorem cache_list (ks : List UInt64) {s t : Builder} {xs : List Word}
    (run : (ks.mapM Word.constant).run s = some (xs,t)) :
    Cached s t ∧ ∀ i ∈ xs, ∃ k : UInt64, t.constants[k]? = some i := by
  induction ks generalizing xs s with
  | nil => cases run; exact ⟨fun _ _ h => h,by simp⟩
  | cons k ks ih =>
    rw [List.mapM_cons] at run
    change (((Word.constant k).run s).bind _) = _ at run
    obtain ⟨⟨i,b⟩,first,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨is,u⟩,rest,last⟩ := Option.bind_eq_some_iff.mp next
    cases last
    obtain ⟨old,pin⟩ := const_cache first
    obtain ⟨keep,all⟩ := ih rest
    refine ⟨fun v j h => keep v j (old v j h),?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k,keep k _ pin⟩
    · exact all x hx

theorem cache_vector {n : Nat} (ks : Vector UInt64 n) {s t : Builder} {xs : Vector Word n}
    (run : (ks.mapM Word.constant).run s = some (xs,t)) :
    Cached s t ∧ ∀ i ∈ xs.toList, ∃ k : UInt64, t.constants[k]? = some i := by
  have eq : Array.toList <$> (Vector.toArray <$> ks.mapM Word.constant) = ks.toList.mapM Word.constant := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  apply cache_list ks.toList
  rw [← eq]; simp only [StateT.run_map,run]; rfl

/-- Every permutation input and output is a raw permutation slot or a cached constant, including the folded calls. -/
theorem keccak_covered {s t : Builder} {a b : Lanes} (run : (keccak_f a).run s = some (b,t)) :
    ∀ i ∈ a.toList ++ b.toList, CoveredWord t i := by
  let v := keccakF1600 (a.map (fun i => s.values[i]!))
  let push (out : Lanes) (u : Builder) : Builder := {u with circuit.permutations := u.circuit.permutations.push ⟨a,out⟩}
  have form : (keccak_f a).run s = if a.toList.all (fun i => s.constants[s.values[i]!]? == some i) then
      (v.mapM Word.constant).run s else (do let (out,u) ← (v.mapM Word.free).run s; pure (out,push out u)) := by
    simp only [keccak_f,StateT.run_bind,StateT.run_get,pure_bind]; split <;> rfl
  rw [form] at run
  split at run
  next all =>
    obtain ⟨keep,pins⟩ := cache_vector v run
    intro i h; right
    rcases List.mem_append.mp h with hi | hi
    · exact ⟨_,keep _ _ (beq_iff_eq.mp (List.all_eq_true.mp all i hi))⟩
    · exact pins i hi
  next =>
    cases e : (v.mapM Word.free).run s with
    | none => simp [e] at run
    | some pair =>
      obtain ⟨lanes,u⟩ := pair; simp [e] at run; obtain ⟨rfl,rfl⟩ := run
      intro i hi; left
      simp only [externalSlots,Circuit.slots,List.flatMap_nil,List.nil_append,List.mem_append]
      exact .inl (.inl (List.mem_flatMap.mpr ⟨⟨a,lanes⟩,by simp [push],hi⟩))

end VerifierCircuit.Proof
