module

public import Pi1.Proof.Parts.Copy
public import Pi1.Proof.CopyPoly

/-!
# The positions and the denominators of a copy layout

The positions are the rows of the blocks and the ports, whose ranges are apart. So a sum over the positions is a sum
over each block's rows and over the ports (`sum_positions`), and the value of a position is the value of its block's
row or its port (`positionValue_block`, `positionValue_port`). The product of the denominators other than `i` is the
product of all over denominator `i` (`others_mul`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The words `[a.1, a.2)` and `[b.1, b.2)` are apart. -/
abbrev Apart (a b : ℕ × ℕ) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

/-! ## The positions -/

theorem mem_foldr_Ico (T : Finset ℕ) (p : ℕ) : ∀ L : List Block,
    p ∈ (L.map fun X ↦ Ico X.offset (X.offset + 2 ^ X.vars)).foldr (· ∪ ·) T ↔
      (∃ X ∈ L, X.offset ≤ p ∧ p < X.offset + 2 ^ X.vars) ∨ p ∈ T
  | [] => by simp
  | X :: L => by
    simp only [List.map_cons, List.foldr_cons, mem_union, mem_Ico, mem_foldr_Ico T p L, List.mem_cons,
      exists_eq_or_imp, or_assoc]

/-- **A position** is a row of a block or a port. -/
theorem mem_positions (layout : Layout) (p : ℕ) : p ∈ positions layout ↔
    (∃ X ∈ layout.blocks, X.offset ≤ p ∧ p < X.offset + 2 ^ X.vars) ∨
      (layout.«public» ≤ p ∧ p < layout.«public» + layout.ports.length) := by
  rw [positions, mem_foldr_Ico, mem_Ico]

variable {layout : Layout} (hd : (ranges layout).Pairwise Apart)
include hd

theorem pairwise_blocks : layout.blocks.Pairwise fun X Y ↦
    Apart (X.offset, X.offset + 2 ^ X.vars) (Y.offset, Y.offset + 2 ^ Y.vars) :=
  List.pairwise_map.mp (List.pairwise_append.mp hd).1

theorem apart_ports {X : Block} (hX : X ∈ layout.blocks) :
    Apart (X.offset, X.offset + 2 ^ X.vars) (layout.«public», layout.«public» + layout.ports.length) :=
  (List.pairwise_append.mp hd).2.2 _ (List.mem_map_of_mem hX) (layout.«public», layout.«public» + layout.ports.length)
    (by simp)

theorem apart_records {X : Block} (hX : X ∈ layout.blocks) :
    Apart (X.offset, X.offset + 2 ^ X.vars) (layout.records.offset, layout.records.offset + 2 ^ layout.records.vars) :=
  (List.pairwise_append.mp hd).2.2 _ (List.mem_map_of_mem hX)
    (layout.records.offset, layout.records.offset + 2 ^ layout.records.vars) (by simp)

theorem apart_ports_records : Apart (layout.«public», layout.«public» + layout.ports.length)
    (layout.records.offset, layout.records.offset + 2 ^ layout.records.vars) := by
  exact List.rel_of_pairwise_cons (List.pairwise_append.mp hd).2.1 List.mem_cons_self

/-- **A sum over the positions** is a sum over each block's rows and over the ports. -/
theorem sum_positions (f : ℕ → E) : ∑ p ∈ positions layout, f p =
    (layout.blocks.map fun X ↦ ∑ i ∈ range (2 ^ X.vars), f (X.offset + i)).sum +
      ∑ j ∈ range layout.ports.length, f (layout.«public» + j) := by
  have hT : ∀ X ∈ layout.blocks,
      Apart (X.offset, X.offset + 2 ^ X.vars) (layout.«public», layout.«public» + layout.ports.length) :=
    fun X hX ↦ apart_ports hd hX
  have hL := pairwise_blocks hd
  unfold positions
  generalize layout.blocks = L at hT hL
  induction L with
  | nil => simp [sum_Ico_eq_sum_range]
  | cons X L ih =>
    obtain ⟨hX, hL⟩ := List.pairwise_cons.mp hL
    have hdisj : Disjoint (Ico X.offset (X.offset + 2 ^ X.vars))
        ((L.map fun X ↦ Ico X.offset (X.offset + 2 ^ X.vars)).foldr (· ∪ ·)
          (Ico layout.«public» (layout.«public» + layout.ports.length))) := by
      refine disjoint_left.mpr fun p hp hp' ↦ ?_
      rw [mem_Ico] at hp
      rcases (mem_foldr_Ico _ p L).mp hp' with ⟨Y, hY, hpY⟩ | hpT
      · have := hX Y hY; simp only [Apart] at this; omega
      · have := hT X List.mem_cons_self; rw [mem_Ico] at hpT; simp only [Apart] at this; omega
    rw [List.map_cons, List.foldr_cons, sum_union hdisj, ih (fun Y hY ↦ hT Y (List.mem_cons_of_mem X hY)) hL,
      List.map_cons, List.sum_cons, add_assoc, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- **The value of a block's row** is the block's value at its tag. -/
theorem positionValue_block (S : ℕ → ℕ → E) (ports : List E) {X : Block} (hX : X ∈ layout.blocks) {i : ℕ}
    (hi : i < 2 ^ X.vars) : positionValue layout S ports (X.offset + i) = limbsAt S X.value (ofK (tag i)) := by
  unfold positionValue
  split
  · next B hB =>
    have hBX : B = X := by
      by_contra hne
      have : Std.Symm fun X Y : Block ↦
          Apart (X.offset, X.offset + 2 ^ X.vars) (Y.offset, Y.offset + 2 ^ Y.vars) := ⟨fun _ _ h ↦ h.symm⟩
      have h := (pairwise_blocks hd).forall (List.mem_of_find?_eq_some hB) hX hne
      have hp := List.find?_some hB
      simp only [decide_eq_true_eq] at hp
      simp only [Apart] at h
      omega
    rw [hBX, Nat.add_sub_cancel_left]
  · next hB =>
    exact absurd (List.find?_eq_none.mp hB X hX) (by simp [hi])

/-- **The value of a port** is its public value. -/
theorem positionValue_port (S : ℕ → ℕ → E) (ports : List E) {j : ℕ} (hj : j < layout.ports.length) :
    positionValue layout S ports (layout.«public» + j) = ports.getD j 0 := by
  unfold positionValue
  split
  · next B hB =>
    have h := apart_ports hd (List.mem_of_find?_eq_some hB)
    have hp := List.find?_some hB
    simp only [decide_eq_true_eq] at hp
    simp only [Apart] at h
    omega
  · rw [Nat.add_sub_cancel_left]

/-! ## The denominators -/

omit hd

theorem prod_zipIdx_ite_of_lt (i : ℕ) : ∀ (L : List E) (s : ℕ), i < s →
    ((L.zipIdx s).map fun dk : E × ℕ ↦ if dk.2 = i then 1 else dk.1).prod = L.prod
  | [], _, _ => rfl
  | d :: L, s, h => by
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, List.prod_cons,
      prod_zipIdx_ite_of_lt i L (s + 1) (by omega)]
    simp only [show s ≠ i by omega, ↓reduceIte]

theorem prod_zipIdx_ite (i : ℕ) : ∀ (L : List E) (s : ℕ), s ≤ i → i < s + L.length →
    ((L.zipIdx s).map fun dk : E × ℕ ↦ if dk.2 = i then 1 else dk.1).prod * L.getD (i - s) 0 = L.prod
  | [], _, h1, h2 => by simp only [List.length_nil, add_zero] at h2; omega
  | d :: L, s, h1, h2 => by
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases hs : s = i
    · subst hs
      rw [prod_zipIdx_ite_of_lt s L (s + 1) (by omega), Nat.sub_self, List.getD_cons_zero]
      simp only [↓reduceIte]
      ring
    · rw [mul_assoc, show i - s = i - (s + 1) + 1 by omega, List.getD_cons_succ,
        prod_zipIdx_ite i L (s + 1) (by omega) (by simp only [List.length_cons] at h2; omega)]
      simp only [hs, ↓reduceIte]

/-- **The product of the denominators other than `i`** times denominator `i` is their product. -/
theorem others_mul (draws : Draws E) {i : ℕ} (hi : i < (denominators layout draws).length) :
    others layout draws i * (denominators layout draws).getD i 0 = (denominators layout draws).prod :=
  prod_zipIdx_ite i _ 0 (Nat.zero_le i) (by omega)

theorem length_flatMap_pair (a b : ℕ → E) (n : ℕ) : ((List.range n).flatMap fun j ↦ [a j, b j]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]; simp; ring

theorem getD_flatMap_pair (a b : ℕ → E) {n j : ℕ} (hj : j < n) :
    ((List.range n).flatMap fun j ↦ [a j, b j]).getD (2 * j) 0 = a j ∧
      ((List.range n).flatMap fun j ↦ [a j, b j]).getD (2 * j + 1) 0 = b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hjn : j < n
    · rw [List.getD_append _ _ _ _ (by rw [length_flatMap_pair]; omega),
        List.getD_append _ _ _ _ (by rw [length_flatMap_pair]; omega)]
      exact ih hjn
    · obtain rfl : j = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_pair]),
        List.getD_append_right _ _ _ _ (by rw [length_flatMap_pair]; omega), length_flatMap_pair,
        Nat.sub_self, show 2 * j + 1 - 2 * j = 1 by omega]
      exact ⟨rfl, rfl⟩

theorem length_denominators (draws : Draws E) :
    (denominators layout draws).length = layout.blocks.length + 1 + 2 * layout.ports.length := by
  simp only [denominators, List.length_append, List.length_map, List.length_singleton, length_flatMap_pair]

/-- Denominator `x` is the pull of block `x`. -/
theorem denominators_block (draws : Draws E) {X : Block} {x : ℕ} (hX : (X, x) ∈ layout.blocks.zipIdx) :
    (denominators layout draws).getD x 0 = digitAt (draws.alpha + ofK (tag X.offset)) X.vars := by
  obtain ⟨hx, hXx⟩ := List.mem_zipIdx' hX
  rw [hXx, denominators, List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]

/-- Denominator `B` is the pull of the shuffle. -/
theorem denominators_records (draws : Draws E) :
    (denominators layout draws).getD layout.blocks.length 0 =
      digitAt (draws.alpha + ofK (tag layout.records.offset)) layout.records.vars := by
  rw [denominators, List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- Denominators `B + 1 + 2 j` and `B + 2 + 2 j` are the pair of port `j`. -/
theorem denominators_port (draws : Draws E) {j : ℕ} (hj : j < layout.ports.length) :
    (denominators layout draws).getD (layout.blocks.length + 1 + 2 * j) 0 =
        draws.alpha + ofK (tag (layout.«public» + j)) ∧
      (denominators layout draws).getD (layout.blocks.length + 2 + 2 * j) 0 =
        draws.alpha + ofK (layout.ports.getD j 0) := by
  have h := getD_flatMap_pair (fun j ↦ draws.alpha + ofK (tag (layout.«public» + j)))
    (fun j ↦ draws.alpha + ofK (layout.ports.getD j 0)) hj
  rw [denominators, List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_singleton]
  rw [show layout.blocks.length + 1 + 2 * j - (layout.blocks.length + 1) = 2 * j by omega,
    show layout.blocks.length + 2 + 2 * j - (layout.blocks.length + 1) = 2 * j + 1 by omega]
  exact h

/-- Each denominator is a block's pull, the shuffle's pull or a port's pair. -/
theorem mem_denominators (draws : Draws E) {d : E} (hd : d ∈ denominators layout draws) :
    (∃ X ∈ layout.blocks, d = digitAt (draws.alpha + ofK (tag X.offset)) X.vars) ∨
      d = digitAt (draws.alpha + ofK (tag layout.records.offset)) layout.records.vars ∨
      ∃ j < layout.ports.length,
        d = draws.alpha + ofK (tag (layout.«public» + j)) ∨ d = draws.alpha + ofK (layout.ports.getD j 0) := by
  simp only [denominators, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (⟨X, hX, rfl⟩ | rfl) | ⟨j, hj, h⟩
  · exact Or.inl ⟨X, hX, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨j, hj, h⟩)

/-! ## Sums of lists -/

theorem sum_zip_range' (F : ℕ × E → E) (hF : ∀ j, F (j, 0) = 0) :
    ∀ (n s : ℕ) (l : List E), (((List.range' s n).zip l).map F).sum = ∑ j ∈ range n, F (s + j, l.getD j 0)
  | 0, _, _ => by simp
  | n + 1, s, [] => by simp [hF]
  | n + 1, s, a :: l => by
    rw [List.range'_succ, List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_range' F hF n (s + 1) l,
      sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.add_right_comm s, add_comm]
    rfl

/-- A sum over the pairs of `0, …, n − 1` and a list, which is `0` past its end. -/
theorem sum_zip_range (F : ℕ × E → E) (hF : ∀ j, F (j, 0) = 0) (n : ℕ) (l : List E) :
    (((List.range n).zip l).map F).sum = ∑ j ∈ range n, F (j, l.getD j 0) := by
  rw [List.range_eq_range', sum_zip_range' F hF]
  simp only [zero_add]

/-- A sum over a list with its indices, where the term does not read the index. -/
theorem sum_zipIdx_eq {β : Type} (L : List β) (F : β × ℕ → E) (G : β → E)
    (h : ∀ a ∈ L.zipIdx, F a = G a.1) : (L.zipIdx.map F).sum = (L.map G).sum := by
  rw [List.map_congr_left h]
  show (L.zipIdx.map (G ∘ Prod.fst)).sum = _
  rw [← List.map_map, List.zipIdx_map_fst]

end Pi1.Proof

end
