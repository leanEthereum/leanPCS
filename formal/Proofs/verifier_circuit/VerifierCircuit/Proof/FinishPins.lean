module

public import VerifierCircuit.Proof.FinishCells
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

theorem class_pin_iff (b : Builder) (down : Downward b.parent)
    (bound : ∀ (k : UInt64) (i : Word), b.constants[k]? = some i → i < b.parent.size) (r : Word) (k : UInt64) :
    (r,k) ∈ (prepare b).pins ↔ ∃ i, b.constants[k]? = some i ∧ root b.parent i = r := by
  change (r,k) ∈ (b.constants.toList.map _) ↔ _
  constructor
  · intro h
    obtain ⟨⟨k',i⟩,hi,e⟩ := List.mem_map.mp h
    obtain ⟨e,rfl⟩ := Prod.mk.inj e
    have pin := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hi
    exact ⟨i,pin,(root_parent down i (bound _ _ pin)).symm.trans (congrArg Prod.fst e)⟩
  · rintro ⟨i,h,rfl⟩
    exact List.mem_map.mpr ⟨(k,i),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,
      Prod.ext (root_parent down i (bound _ _ h)) rfl⟩

/-- A pin table reads the common value of all entries for a given representative. -/
theorem fold_pins (ps : List (Word × UInt64)) (m : Std.TreeMap Word UInt64) (i : Word) (v : UInt64)
    (consistent : ∀ kv ∈ ps, kv.1 = i → kv.2 = v) :
    (ps.foldl (fun (m : Std.TreeMap Word UInt64) (kv : Word × UInt64) => m.insert kv.1 kv.2) m)[i]? =
      if ps.any (fun kv => kv.1 == i) then some v else m[i]? := by
  induction ps generalizing m with
  | nil => simp
  | cons kv ps ih =>
    rw [List.foldl_cons,ih _ (fun kv h => consistent kv (List.mem_cons_of_mem _ h))]
    by_cases hm : ps.any (fun kv => kv.1 == i) <;> simp [hm]
    by_cases eq : kv.1 = i
    · simp [eq,consistent kv (by simp) eq]
    · simp [eq,Std.TreeMap.getElem?_insert]

theorem finish_pin {b : Builder} (down : Downward b.parent) {i : Word} (hi : i < b.parent.size)
    (unused : (uses (prepare b).body b.values.size)[root b.parent i]! = 0)
    (v : UInt64) (pin : (root b.parent i,v) ∈ (prepare b).pins)
    (consistent : ∀ kv ∈ (prepare b).pins, kv.1 = root b.parent i → kv.2 = v) :
    b.finishWithWires.wires[i]? = some (some (.pin v)) := by
  rw [finish_unused down hi unused]
  have hm : (prepare b).pins.any (fun kv => kv.1 == root b.parent i) := List.any_eq_true.mpr ⟨_,pin,by simp⟩
  simp only [pinTable,fold_pins _ _ _ _ consistent,ite_eq_left hm]
  rfl

theorem class_pins_consistent {b : Builder} {w : Word → UInt64} (down : Downward b.parent)
    (bound : ∀ (k : UInt64) (i : Word), b.constants[k]? = some i → i < b.parent.size)
    (raw : Raw w b) (copies : Copies b.parent w) :
    ∀ kv ∈ (prepare b).pins, w kv.1 = kv.2 := by
  rintro ⟨r,k⟩ hk
  obtain ⟨i,pi,rfl⟩ := (class_pin_iff b down bound r k).mp hk
  exact (copies_root copies i (bound _ _ pi)).trans (raw.2 _ _ pi)

end VerifierCircuit.Proof
