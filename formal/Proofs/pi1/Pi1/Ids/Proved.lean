-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Final
public import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Protocol.EndToEnd.Complete.TableMath
public import Pi1.Rounds.Mle

@[expose] public section

/-!
# Bridges proved

* **`allCommitted`** (`FinalBridges.allCommitted`): every commitment has relations at `t`: `C1` the memory's final
  counts, `C2` the heap's value, the setup the memory's addresses; so `combineE` returns a claim on each.
* **`layoutVars`** (`FinalBridges.layoutVars`): every stack has at most the batch's variables.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop

/-- A fold whose steps keep their accumulator's first component keeps it. -/
theorem mem_foldl_fst {α β γ : Type} (l : List α) (f : Array β × γ → α → Array β × γ)
    (h : ∀ acc x, ∀ y ∈ acc.1, y ∈ (f acc x).1) : ∀ (a : Array β × γ), ∀ y ∈ a.1, y ∈ (l.foldl f a).1 := by
  induction l with
  | nil => intro a y hy; exact hy
  | cons x l ih => intro a y hy; exact ih _ y (h a x y hy)

/-- **`C2`'s relations keep the relations before them and hold the heap's value.** -/
theorem heapRelationsE_mem (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    (∀ r ∈ relations, r ∈ (heapRelationsE S active weights beta w m relations).1) ∧
      (⟨[term .heap (w.take S.heap.h) 1], m.heapValue⟩ : Relation E) ∈
        (heapRelationsE S active weights beta w m relations).1 := by
  unfold heapRelationsE
  simp only [Array.mem_push]
  refine ⟨fun r hr ↦ Or.inl (mem_foldl_fst _ _ (fun acc x y hy ↦ ?_) _ _ ?_),
    Or.inl (mem_foldl_fst _ _ (fun acc x y hy ↦ ?_) _ _ ?_)⟩
  · obtain ⟨⟨lv, r, pos⟩, i⟩ := x
    cases lv <;> simp [heapBlockStepE, hy]
  · simp [hr]
  · obtain ⟨⟨lv, r, pos⟩, i⟩ := x
    cases lv <;> simp [heapBlockStepE, hy]
  · simp

theorem mainRelsE_c1 (S : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE S pw alphas weights beta gamma t w vals).relations, r.commitment = .c1 := by
  unfold mainRelsE
  simp only [Array.mem_push]
  exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))), rfl⟩

theorem mainRelsE_setup (S : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE S pw alphas weights beta gamma t w vals).relations, r.commitment = .setup := by
  unfold mainRelsE
  simp only [Array.mem_push]
  exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))), rfl⟩

/-- **Every commitment has a relation at `t`.** -/
theorem mem_relsAt (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    ∀ c, ∃ r ∈ relsAt D s ch fd t vals, r.commitment = c := by
  intro c
  unfold relsAt
  simp only [Array.mem_toList_iff, Array.mem_push]
  cases c
  · obtain ⟨r, hr, hc⟩ := mainRelsE_c1 D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4)
      (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList (ch.getD 1 0) (ch.getD 2 0) t (wOf D.shape t) vals
    exact ⟨r, Or.inl ((heapRelationsE_mem _ _ _ _ _ _ _).1 _ hr), hc⟩
  · exact ⟨_, Or.inl (heapRelationsE_mem _ _ _ _ _ _ _).2, rfl⟩
  · obtain ⟨r, hr, hc⟩ := mainRelsE_setup D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4)
      (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList (ch.getD 1 0) (ch.getD 2 0) t (wOf D.shape t) vals
    exact ⟨r, Or.inl ((heapRelationsE_mem _ _ _ _ _ _ _).1 _ hr), hc⟩

/-- **`allCommitted`**: `combineE` returns a claim on every commitment. -/
theorem allCommitted (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) (ρ : E) (c : Commitment) :
    (combineE (relsAt D s ch fd t vals) c ρ).isSome := by
  obtain ⟨r, hr, hc⟩ := mem_relsAt D s ch fd t vals c
  have hne : ((relsAt D s ch fd t vals).filter (·.commitment == c)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_filter_pos_iff]
    exact ⟨r, hr, by simp [hc]⟩
  unfold combineE
  simp only [hne]
  rfl

/-- **`layoutVars`**: every stack has at most the batch's variables. -/
theorem layoutVars (S : Shape) (c : Commitment) : (layoutOf S c).vars ≤ batchV S := by
  unfold layoutOf batchV batchVarsOf
  generalize layoutsOf S = L
  have key : ∀ (L : List (Commitment × StackLayout)) (m : ℕ), m ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦
      max m x.2.vars) m ∧ ∀ x ∈ L, x.2.vars ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦ max m x.2.vars) m := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons y L ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m y.2.vars)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx
  cases h : List.find? (fun x : Commitment × StackLayout ↦ x.1 == c) L with
  | none => simp only [Option.map_none, Option.getD_none]; exact Nat.zero_le _
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact (key L 0).2 x (List.mem_of_find?_eq_some h)

/-! ## Flock's result has its shape -/

theorem length_decodeSC : ∀ (c : E) (es : List (Option E)) (d : Done),
    (FlockSound.Uni.decodeSC c es d).1.length = min es.length d.length
  | _, [], _ => by simp [FlockSound.Uni.decodeSC]
  | c, e :: es, r :: d => by
    simp only [FlockSound.Uni.decodeSC, List.length_cons, length_decodeSC _ es d]
    omega
  | _, _ :: _, [] => by simp [FlockSound.Uni.decodeSC]

/-- Flock's point on a transcript of its `29 + κ` rounds has `11 + κ` coordinates. -/
theorem flockPoint_length (κ : ℕ) (fd : Done) (h : fd.length = 29 + κ) :
    (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) fd).1.length = _root_.KeccakVm.kWords + κ := by
  unfold UniKeccakSound.KF.kOutT UniKeccakSound.KF.kOutOf
  simp only [List.length_append, List.length_reverse, length_decodeSC, List.length_drop, List.length_map,
    List.length_take, List.length_replicate, UniKeccakSound.KF.sampRec3, FlockSound.Uni.length_squares,
    FlockSound.Uni.length_fixedChallenges, h]
  show _ = 11 + κ
  omega

/-- Flock's last round on a transcript of its rounds: `64` slices, a ring map of `6`. -/
theorem flockLast_lengths (κ : ℕ) (fd : Done) (h : DoneFits (UniKeccakSound.KF.kProg3 κ).rounds fd) :
    (flockLast κ fd).1.2.length = 64 ∧ (ringMapAt κ fd).length = 6 := by
  have e : (UniKeccakSound.KF.kProg3 κ).rounds = (UniKeccakSound.KF.r0Rec3 :: kRoundsMid κ) ++
      [⟨false, 64, 5⟩] := rfl
  have hl := length_kProg3_rounds κ
  rw [e] at h hl
  simp only [List.length_append, List.length_singleton] at hl
  obtain ⟨d1, d2, rfl, h1, h2⟩ := doneFits_append_split _ _ _ h
  have l1 := FlockSound.Uni.doneFits_length h1
  rcases d2 with _ | ⟨⟨m, c⟩, _ | ⟨y, d2⟩⟩
  · exact h2.elim
  · obtain ⟨⟨-, hm⟩, hc, -⟩ := h2
    have hx : (d1 ++ [(m, c)]).getD (28 + κ) ((none, []), []) = (m, c) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [show 28 + κ - d1.length = 0 by omega]
    unfold ringMapAt flockLast
    rw [hx]
    exact ⟨hm, hc⟩
  · exact h2.2.2.elim

/-- **`FlockGood` on a completed run.** -/
theorem flockGood_fdD {n0 nV np : ℕ} (D : Dep) (done : Done) (hd : DoneFits (rec4Rounds n0 D.κ nV np) done) :
    FlockGood D.κ (fdD D.κ done) := by
  have h := doneFits_fdD done hd
  refine ⟨flockPoint_length D.κ _ ?_, flockLast_lengths D.κ _ h⟩
  rw [FlockSound.Uni.doneFits_length h, length_kProg3_rounds]

/-! ## The claims -/

/-- **`HoldsW` is leanPCS's `Holds`** on the claim at the point. -/
theorem holdsW_iff (w : Pi1.Sound.Chain.Words) (pt : List E) (v : E) :
    HoldsW w pt v ↔ ∃ h : pt.length = w.1, (⟨⟨pt.toArray, by simp [h]⟩, v⟩ : LeanPcs.PcsClaim w.1).Holds w.2 := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h.symm, by simpa [LeanPcs.PcsClaim.Holds] using he⟩
  · rintro ⟨h, he⟩
    exact ⟨h.symm, by simpa [LeanPcs.PcsClaim.Holds] using he⟩

theorem wordsFor_setup (D : Dep) (w1 w2 : Pi1.Sound.Chain.Words) :
    wordsFor D w1 w2 .setup = ⟨_, setupWords D.program D.shape⟩ := rfl

theorem wordsFor_c1 (D : Dep) (w1 w2 : Pi1.Sound.Chain.Words) : wordsFor D w1 w2 .c1 = w1 := rfl

theorem wordsFor_c2 (D : Dep) (w1 w2 : Pi1.Sound.Chain.Words) : wordsFor D w1 w2 .c2 = w2 := rfl

/-! ## Round `0`'s relation -/

/-- **Round `0`'s relation from a relation on words** (`RelK`, at the row counts as integers): every words whose
stack is the candidate satisfy it. -/
def relOfWords (RelK : Spec.Bytes → List ℕ → Pi1.Sound.Chain.Words → Prop) (s : St4) (c : Stk) : Prop :=
  ∀ w, stk w = c → RelK s.1 (s.2.map fun x ↦ x.c0.lane.toNat) w

theorem not_relOfWords {RelK : Spec.Bytes → List ℕ → Pi1.Sound.Chain.Words → Prop} (pi : Spec.Bytes)
    (vals : List E) (w : Pi1.Sound.Chain.Words)
    (h : ¬ RelK pi ((vals.take 6).map fun x ↦ x.c0.lane.toNat) w) : ¬ relOfWords RelK (pi, vals.take 6) (stk w) :=
  fun hr ↦ h (hr w rfl)

/-! ## A zero-extended stack's fold -/

theorem foldl_range'_mul (f : ℕ → E) : ∀ (k a : ℕ) (c : E),
    (List.range' a k).foldl (fun acc j ↦ acc * f j) c = c * ∏ i ∈ Finset.range k, f (a + i)
  | 0, _, c => by simp
  | k + 1, a, c => by
    rw [List.range'_succ, List.foldl_cons, foldl_range'_mul f k (a + 1), Finset.prod_range_succ']
    simp only [add_zero]
    rw [show (∏ i ∈ Finset.range k, f (a + 1 + i)) = ∏ i ∈ Finset.range k, f (a + (i + 1)) from
      Finset.prod_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]]
    ring

/-- **`stackFold`**: a zero-extended stack's fold at a point is its multilinear extension at the point's first
coordinates, times the extension's factors. -/
theorem stackFold (w : Pi1.Sound.Chain.Words) (V : ℕ) (r : List E) (hn : w.1 ≤ V) (hr : r.length = V) :
    foldAll (stE (stk w) w.1) r 0 =
      extOf w.1 V r * LeanVM.Protocol.Verifier.multilinearEval (w.2.toList.map ofK) (r.take w.1) := by
  obtain ⟨n, W⟩ := w
  simp only at hn ⊢
  rw [UniSound.foldAll_eq_sum, hr]
  simp only [zero_mul, zero_add]
  have hpow : 2 ^ n ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hn
  rw [← Finset.sum_subset (Finset.range_mono hpow) (fun u hu hu' ↦ by
      simp only [Finset.mem_range, not_lt] at hu hu'
      simp [stE, show ¬ u < 2 ^ n by omega])]
  rw [LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ _ (by simp) (by simp [hr]; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' : u < 2 ^ n := Finset.mem_range.mp hu
  have hst : stE (stk ⟨n, W⟩) n u = (W.toList.map ofK).getD u 0 := by
    simp [stE, stk, hu', List.getD_eq_getElem?_getD]
  have hcube : cubeEq r V u = cubeEq r n u * extOf n V r := by
    unfold extOf
    rw [foldl_range'_mul, one_mul]
    unfold cubeEq
    conv_lhs => rw [show V = n + (V - n) by omega, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [getElem!_pos r (n + i) (by omega), List.getD_eq_getElem _ _ (by omega)]
    norm_num
  have heq : LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.EndToEnd.boolPoint n u) (r.take n) = cubeEq r n u := by
    rw [LeanVM.Protocol.EndToEnd.Complete.eqEval_eq_prod_range _ _ n (by simp [LeanVM.Protocol.EndToEnd.boolPoint])
      (by simp; omega)]
    unfold cubeEq
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    simp only [LeanVM.Protocol.EndToEnd.boolPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk', List.getElem?_take, hk', ↓reduceIte, Option.map_some, Option.getD_some]
    split_ifs <;> ring
  rw [hst, hcube, heq]
  ring

end Pi1.Ids

end
