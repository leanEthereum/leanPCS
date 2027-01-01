module

public import VerifierCircuit.Proof.SizesUClass

/-! # The range of a capacity

`Range.ofCapacity` holds each class that the stock verifier admits with a stack log at most the capacity
(`ofCapacity_has`). A class below an admitted class is admitted with a stack log at most its stack log
(`below_admitted`), so each value up to the size of the class fits the capacity, and the largest value of each size is
at least the size of the class.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout busBits columnKappas placementsOf tableLogFloors tables)
open Spec.VerifierCircuit.Universal (Range)

/-- A class at least the floors and below an admitted class, at an admitted rate, is admitted with a stack log at most
the stack log of that class. -/
theorem below_admitted {code : List K} {c : Shape} {lc : Layout} (admitted : c.layout code = some lc) {s : Shape}
    (rate : 1 ≤ s.logInvRate ∧ s.logInvRate ≤ 4)
    (memory : LeanVM.Parameters.minLogMem ≤ s.logMemory ∧ s.logMemory ≤ c.logMemory)
    (length : s.tableLogHeights.length = tables.length)
    (heights : ∀ i < tables.length, tableLogFloors[i]! ≤ s.tableLogHeights[i]! ∧
      s.tableLogHeights[i]! ≤ c.tableLogHeights[i]!) :
    ∃ ls, s.layout code = some ls ∧ ls.stackLog ≤ lc.stackLog := by
  obtain ⟨built, sameC, -, -⟩ := fixed_facts admitted
  obtain ⟨-, cLength, -, small⟩ := fixed_rows_valid admitted
  obtain ⟨-, -, -, stackHigh⟩ := fixed_layout_limits admitted
  obtain ⟨logLength, hlog, bus, bytecode, -, memoryHigh, -, -, -, stack, -, -, -⟩ := buildLayout_parts built
  have floors : tableLogFloors.length = tables.length := by decide
  have at_ (i : Nat) (hi : i < tables.length) :
      tableLogFloors[i]'(by omega) ≤ s.tableLogHeights[i]'(by omega) ∧
        s.tableLogHeights[i]'(by omega) ≤ c.tableLogHeights[i]'(by omega) := by
    have := heights i hi
    simpa only [getElem!_pos tableLogFloors i (by omega), getElem!_pos s.tableLogHeights i (by omega),
      getElem!_pos c.tableLogHeights i (by omega)] using this
  have rowsFit (h : Nat) (member : h ∈ s.tableLogHeights) : 2 ^ h ≤ 2 ^ 30 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
    exact Nat.pow_le_pow_right (by decide)
      ((at_ i (by omega)).2.trans (small _ (List.getElem_mem (by omega))))
  have exists_ : (buildLayout code s.logMemory (s.tableLogHeights.map (2 ^ ·))).isSome := by
    unfold buildLayout
    rw [hlog]
    simp [bus, length, memory.1, show s.logMemory ≤ LeanVM.Parameters.maxLogMem by omega]
    exact ⟨rowsFit, Nat.sub_le_iff_le_add.mp bytecode⟩
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨logLength', hlog', -, -, -, -, -, -, zip, stackS, -⟩ := buildLayout_parts hls
  rw [hlog] at hlog'
  cases hlog'
  have sameS : ls.tableLogHeights = s.tableLogHeights := by
    rw [zip]
    apply List.ext_getElem (by simp [length, floors])
    intro i h₁ h₂
    simp only [List.getElem_zipWith, List.getElem_map, log2Ceil_pow]
    have := (at_ i (by simp at h₁; omega)).1
    omega
  have below : ls.stackLog ≤ lc.stackLog := by
    rw [stackS, stack, sameS, sameC]
    apply stackLog_mono _ _ _ _ _ memory.2
    rw [List.forall₂_iff_get]
    exact ⟨by rw [length, cLength], fun i h₁ h₂ => (at_ i (by omega)).2⟩
  have floor : LeanVM.Parameters.Whir.minLogStack ≤ ls.stackLog := by
    rw [stackS]; simp only [placementsOf]; omega
  obtain ⟨ladder, hladder⟩ := Option.isSome_iff_exists.mp (ladder_admissible (logN := ls.stackLog)
    (rate := s.logInvRate) ⟨floor, below.trans stackHigh, rate.1, rate.2⟩)
  refine ⟨ls, ?_, below⟩
  simp [Shape.layout, rate, hls, sameS, hladder, discard]
  rfl

/-- The last value that `takeWhile` keeps from `a, a + 1, ...` is at least each `x` whose values up to it pass. -/
private theorem takeWhile_last (p : Nat → Bool) : ∀ (n a x top : Nat), a ≤ x → x < a + n →
    (∀ v, a ≤ v → v ≤ x → p v = true) → ((List.range' a n).takeWhile p).getLast? = some top → x ≤ top
  | 0, _, _, _, h₁, h₂, _, _ => by omega
  | n + 1, a, x, top, h₁, h₂, all, last => by
    rw [List.range'_succ, List.takeWhile_cons_of_pos (all a (Nat.le_refl _) h₁)] at last
    by_cases same : x = a
    · subst same
      obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp last
      have member : top ∈ x :: List.takeWhile p (List.range' (x + 1) n) := by rw [hfront]; simp
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.le_refl _
      · have := List.mem_range'_1.mp ((List.takeWhile_sublist _).subset member)
        omega
    · have next : p (a + 1) = true := all (a + 1) (by omega) (by omega)
      have nonempty : n ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonempty
      rw [List.range'_succ, List.takeWhile_cons_of_pos next, List.getLast?_cons_cons] at last
      apply takeWhile_last p (m + 1) (a + 1) x top (by omega) (by omega) (fun v h₁ h₂ => all v (by omega) h₂)
      rw [List.range'_succ, List.takeWhile_cons_of_pos next]
      exact last

private theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by simp at h; subst h; exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons hy (mapM_some hz)

/-- The range of a capacity holds each class that the stock verifier admits with a stack log at most the capacity. -/
theorem ofCapacity_has {code : List K} {capacity : Nat} {r : Range} (hr : Range.ofCapacity code capacity = some r)
    {c : Shape} {lc : Layout} (admitted : c.layout code = some lc) (fits : lc.stackLog ≤ capacity) :
    r.has c = true := by
  obtain ⟨built, sameC, rate, -⟩ := fixed_facts admitted
  obtain ⟨-, cLength, valid, small⟩ := fixed_rows_valid admitted
  obtain ⟨_, _, -, -, memoryLow, memoryHigh, -, -, -, -, -⟩ := buildLayout_parts built
  have floors : tableLogFloors.length = tables.length := by decide
  unfold Range.ofCapacity at hr
  simp only [guard, bind] at hr
  obtain ⟨_, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at h₁ with window
  obtain ⟨M, hM, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨HS, hHS, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  have floorBelow (i : Nat) (hi : i < tables.length) : tableLogFloors[i]! ≤ c.tableLogHeights[i]! := by
    have := (List.forall₂_iff_get.mp valid).2 i (by omega) (by omega)
    simp only [List.get_eq_getElem] at this
    rw [getElem!_pos tableLogFloors i (by omega), getElem!_pos c.tableLogHeights i (by omega)]
    exact this.1
  have heightSmall (i : Nat) (hi : i < tables.length) : c.tableLogHeights[i]! ≤ 30 := by
    rw [getElem!_pos c.tableLogHeights i (by omega)]
    exact small _ (List.getElem_mem _)
  -- Each class below `c`, at the floors elsewhere and at rate 1, fits the capacity.
  have fitsBelow (s : Shape) (rateOne : s.logInvRate = 1)
      (memory : LeanVM.Parameters.minLogMem ≤ s.logMemory ∧ s.logMemory ≤ c.logMemory)
      (length : s.tableLogHeights.length = tables.length)
      (heights : ∀ i < tables.length, tableLogFloors[i]! ≤ s.tableLogHeights[i]! ∧
        s.tableLogHeights[i]! ≤ c.tableLogHeights[i]!) :
      (s.layout code).any (fun x => decide (x.stackLog ≤ capacity)) = true := by
    obtain ⟨ls, hls, below⟩ := below_admitted admitted (by rw [rateOne]; decide) memory length heights
    simp [hls]
    omega
  have memoryTop : c.logMemory ≤ M := by
    apply takeWhile_last _ _ _ _ _ memoryLow (by unfold LeanVM.Parameters.maxLogMem at *; omega) _ hM
    intro v h₁ h₂
    exact fitsBelow ⟨v, tableLogFloors, 1⟩ rfl ⟨h₁, h₂⟩ floors fun i hi => ⟨Nat.le_refl _, floorBelow i hi⟩
  have tops := mapM_some hHS
  have topsLength : HS.length = tables.length := by simpa using tops.length_eq.symm
  have heightTop (i : Nat) (hi : i < tables.length) : c.tableLogHeights[i]! ≤ HS[i]! := by
    have each := (List.forall₂_iff_get.mp tops).2 i (by simp; omega) (by omega)
    simp only [List.get_eq_getElem, List.getElem_range] at each
    rw [getElem!_pos HS i (by omega)]
    apply takeWhile_last _ _ _ _ _ (floorBelow i hi) (by have := heightSmall i hi; omega) _ each
    intro v h₁ h₂
    refine fitsBelow ⟨LeanVM.Parameters.minLogMem, tableLogFloors.set i v, 1⟩ rfl ⟨Nat.le_refl _, memoryLow⟩
      (by simp [floors]) fun j hj => ?_
    by_cases same : j = i
    · subst same
      simp only [getElem!_pos (tableLogFloors.set j v) j (by simp; omega), List.getElem_set_self]
      exact ⟨h₁, h₂⟩
    · simp only [getElem!_pos (tableLogFloors.set i v) j (by simp; omega), List.getElem_set_ne (Ne.symm same),
        ← getElem!_pos tableLogFloors j (by omega)]
      exact ⟨Nat.le_refl _, floorBelow j hj⟩
  exact has_of_window ⟨memoryLow, memoryTop⟩ ⟨rate.1, rate.2⟩ floors cLength topsLength
    fun i hi => ⟨floorBelow i hi, heightTop i hi⟩

end VerifierCircuit.Proof
