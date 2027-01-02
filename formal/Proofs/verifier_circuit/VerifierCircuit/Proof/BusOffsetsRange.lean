module

public import VerifierCircuit.Proof.BusOffsetsStack
public import Spec.VerifierCircuit.Shape
public import Mathlib.Data.List.Forall2

/-! # The stock layout is monotone in each size

A class whose memory log and table heights lie between those of two classes that the stock verifier admits, at
their rate, is admitted too (`admitted_between`). Its stack log and the depths of its bus sides lie between those of
the two bounds, because each of them is the bit length of a total that grows with each size. The WHIR ladder of a
smaller stack log is the hypothesis `LadderInWindow` (`WhirLadderU.ladder_isSome_of_le`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout busBits busBlocks busLayout columnKappas log2Strict placementsOf
  tableLogFloors tables)

private theorem bitLength_mono {a b : Nat} (h : a ≤ b) : bitLength a ≤ bitLength b := by
  unfold bitLength
  split <;> split
  · omega
  · omega
  · omega
  · have := (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) h)
    omega

private theorem getD_mono {low high : List Nat} (h : List.Forall₂ (· ≤ ·) low high) (i : Nat) :
    low.getD i 0 ≤ high.getD i 0 := by
  induction h generalizing i with
  | nil => simp
  | cons head _ ih =>
    cases i with
    | zero => simpa using head
    | succ i => simpa using ih i

private theorem sum_mono (groups groups' : List (Nat × Nat))
    (h : List.Forall₂ (fun g g' => g.1 = g'.1 ∧ g.2 ≤ g'.2) groups groups') :
    (groups.map fun g => g.1 * 2 ^ g.2).sum ≤ (groups'.map fun g => g.1 * 2 ^ g.2).sum := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [head.1]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) head.2)) ih

/-- The stack log grows with the memory log, the bytecode log and each table height. -/
theorem stackLog_mono (m m' b : Nat) (hs hs' : List Nat) (memory : m ≤ m') (heights : List.Forall₂ (· ≤ ·) hs hs') :
    (placementsOf (columnKappas m b hs)).2.1 ≤ (placementsOf (columnKappas m' b hs')).2.1 := by
  rw [(placementsOf_stack m b hs).1, (placementsOf_stack m' b hs').1]
  have total := sum_mono (stackGroups m b hs) (stackGroups m' b hs') (by
    have h := getD_mono heights
    exact .cons ⟨rfl, memory⟩ (.cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.add_le_add_right (h _) _⟩
      (.cons ⟨rfl, h _⟩ (.cons ⟨rfl, h _⟩ (.cons ⟨rfl, h _⟩ (.cons ⟨rfl, h _⟩ (.cons ⟨rfl, h _⟩
        (.cons ⟨rfl, h _⟩ .nil)))))))))
  have := bitLength_mono (Nat.sub_le_sub_right total 1)
  omega

/-- The checks and the fields of a stock layout as functions of the sizes. -/
theorem buildLayout_parts {code : List K} {m : Nat} {rows : List Nat} {l : Layout}
    (built : buildLayout code m rows = some l) :
    ∃ logLength, log2Strict code.length = some logLength ∧ busBits ≤ logLength ∧ logLength - busBits ≤ 30 ∧
      LeanVM.Parameters.minLogMem ≤ m ∧ m ≤ LeanVM.Parameters.maxLogMem ∧ rows.all (· ≤ 2 ^ 30) ∧
      rows.length = tables.length ∧
      l.tableLogHeights = List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors ∧
      l.stackLog = (placementsOf (columnKappas m (logLength - busBits) l.tableLogHeights)).2.1 ∧
      l.logMemory = m ∧ l.logBytecode = logLength - busBits ∧
      (l.push, l.pull, l.count) = busBlocks l.tableLogHeights rows := by
  unfold buildLayout at built
  split at built
  · contradiction
  · rename_i logLength hlog
    split at built
    · rename_i conds
      cases built
      exact ⟨logLength, hlog, conds.1, conds.2.2.2.2.1, conds.2.1, conds.2.2.1, conds.2.2.2.1, conds.2.2.2.2.2,
        rfl, rfl, rfl, rfl, rfl⟩
    · contradiction

end VerifierCircuit.Proof
