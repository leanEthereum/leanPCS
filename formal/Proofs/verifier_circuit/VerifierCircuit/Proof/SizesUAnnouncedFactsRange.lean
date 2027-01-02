module

public import VerifierCircuit.Proof.SizesUCapacity

/-! # The range of an admitted capacity

A capacity at most the largest stack log, which holds the stack of the smallest class of a bytecode, has a range
(`Range.ofCapacity`) whose layout exists (`capacityRange_of_admitted`). The smallest class is the low bound of the
range, and each search for a largest size starts at a value that fits.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout placementsOf tableLogFloors tables)
open Spec.VerifierCircuit.Universal (Range)

/-- The values from `a` on that pass have a last one below `a + n` when `a` passes. -/
private theorem largest_some (p : Nat → Bool) (a n : Nat) (positive : 0 < n) (first : p a = true) :
    ∃ top, ((List.range' a n).takeWhile p).getLast? = some top ∧ a ≤ top ∧ top < a + n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp positive)
  have nonempty : (List.range' a (m + 1)).takeWhile p ≠ [] := by
    rw [List.range'_succ, List.takeWhile_cons_of_pos first]
    exact List.cons_ne_nil _ _
  refine ⟨_, List.getLast?_eq_some_getLast nonempty, ?_⟩
  have := List.mem_range'_1.mp ((List.takeWhile_sublist _).subset (List.getLast_mem nonempty))
  omega

/-- A `mapM` over options whose each output exists and has a property succeeds with outputs that have it. -/
private theorem mapM_exists {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y ∧ P y) →
      ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, P y
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | x :: xs, each => by
    obtain ⟨y, hy, py⟩ := each x List.mem_cons_self
    obtain ⟨ys, hys, length, all⟩ := mapM_exists (xs := xs) fun z hz => each z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [length], ?_⟩
    simpa [py] using all

/-- A capacity at most the largest stack log that holds the stack of the smallest class has a range with a layout. -/
theorem capacityRange_of_admitted {code : List K} {cap : Nat}
    (bounded : cap ≤ LeanVM.Parameters.Whir.maxLogStack)
    (floor : (buildLayout code LeanVM.Parameters.minLogMem (tableLogFloors.map (2 ^ ·))).map
      (fun l => decide (l.stackLog ≤ cap)) = some true) :
    ∃ r l, Universal.Range.ofCapacity code cap = some r ∧ r.layout code = some l := by
  obtain ⟨lf, built, fits⟩ := Option.map_eq_some_iff.mp floor
  have fits : lf.stackLog ≤ cap := of_decide_eq_true fits
  have floors : tableLogFloors.length = tables.length := by decide
  obtain ⟨logLength, hlog, bus, bytecode, -, -, -, -, zip, stack, -, -, -⟩ := buildLayout_parts built
  have sameLow : lf.tableLogHeights = tableLogFloors := by
    rw [zip]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_zipWith, List.getElem_map, log2Ceil_pow]
    omega
  have stackLow : LeanVM.Parameters.Whir.minLogStack ≤ lf.stackLog := by
    rw [stack]; simp only [placementsOf]; omega
  obtain ⟨ladder, hladder⟩ := Option.isSome_iff_exists.mp (ladder_admissible (logN := lf.stackLog) (rate := 1)
    ⟨stackLow, fits.trans bounded, by decide, by decide⟩)
  have lowLayout : (⟨LeanVM.Parameters.minLogMem, tableLogFloors, 1⟩ : Shape).layout code = some lf := by
    simp [Shape.layout, built, sameLow, hladder, discard]
    rfl
  have lowFits : ((⟨LeanVM.Parameters.minLogMem, tableLogFloors, 1⟩ : Shape).layout code).any
      (fun x => decide (x.stackLog ≤ cap)) = true := by simp [lowLayout, fits]
  obtain ⟨M, hM, memoryLow, memoryHigh⟩ := largest_some
    (fun v => ((⟨v, tableLogFloors, 1⟩ : Shape).layout code).any fun x => decide (x.stackLog ≤ cap))
    LeanVM.Parameters.minLogMem (LeanVM.Parameters.maxLogMem + 1 - LeanVM.Parameters.minLogMem) (by decide) lowFits
  have floorsSmall : ∀ t < tables.length, tableLogFloors[t]! ≤ 30 := by decide
  obtain ⟨HS, hHS, length, small⟩ := mapM_exists (xs := List.range tables.length) (P := (· ≤ 30))
    (f := fun t => ((List.range' tableLogFloors[t]! (30 + 1 - tableLogFloors[t]!)).takeWhile fun v =>
      ((⟨LeanVM.Parameters.minLogMem, tableLogFloors.set t v, 1⟩ : Shape).layout code).any
        fun x => decide (x.stackLog ≤ cap)).getLast?) (by
    intro t member
    have ht := List.mem_range.mp member
    have same : tableLogFloors.set t tableLogFloors[t]! = tableLogFloors := by
      rw [getElem!_pos tableLogFloors t (by omega), List.set_getElem_self]
    obtain ⟨top, htop, -, below⟩ := largest_some
      (fun v => ((⟨LeanVM.Parameters.minLogMem, tableLogFloors.set t v, 1⟩ : Shape).layout code).any
        fun x => decide (x.stackLog ≤ cap)) tableLogFloors[t]! (30 + 1 - tableLogFloors[t]!)
      (by have := floorsSmall t ht; omega)
      (by simp only [same]; exact lowFits)
    exact ⟨top, htop, by have := floorsSmall t ht; omega⟩)
  have hr : Range.ofCapacity code cap =
      some ⟨⟨LeanVM.Parameters.minLogMem, tableLogFloors, 1⟩, ⟨M, HS, 4⟩, cap⟩ := by
    unfold Range.ofCapacity
    simp only [guard, bind, stackLow.trans fits, bounded, and_self, ↓reduceIte]
    rw [hM, hHS]
    rfl
  have memoryTop : M ≤ LeanVM.Parameters.maxLogMem := by
    unfold LeanVM.Parameters.maxLogMem LeanVM.Parameters.minLogMem at *; omega
  obtain ⟨lh, hlh⟩ := Option.isSome_iff_exists.mp (show (buildLayout code M (HS.map (2 ^ ·))).isSome by
    unfold buildLayout
    rw [hlog]
    simp only [List.length_range] at length
    simp [bus, length, memoryLow, memoryTop]
    exact ⟨fun h member => Nat.pow_le_pow_right (by decide) (small h member), Nat.sub_le_iff_le_add.mp bytecode⟩)
  refine ⟨_, { lh with stackLog := min lh.stackLog cap }, hr, ?_⟩
  simp [Range.layout, ofCapacity_has hr lowLayout fits, lowLayout, fits, bounded, hlh]

end VerifierCircuit.Proof
