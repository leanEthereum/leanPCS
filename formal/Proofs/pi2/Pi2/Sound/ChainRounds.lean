module

public import Pi2.Sound.ChainDefs

/-!
# π2's chain, round by round

* **`badHit_roundBad`**: a challenge of the verifier's chain in its bad set (`badHit`) is round `j`'s, for some
  `j < roundCount fold`, in `roundBad`'s terms: the fold's view of the stream and the rates (`viewValues_eq`,
  `viewBlock_eq`) is the public scalars, the challenges `chOf` and `gammaOf`, the fold values or `P`'s coefficients
  and the half row.
* **Locality** (`roundBad_take`): round `j`'s bad set reads the stream up to round `j`'s segment's end (`segEnd`) and
  the rates of the rounds before it; the chain's messages' segments are the stream's (`streamOf_take`,
  `segs_length_eq`, `segs_getD_length`).
* **`card_roundBad_zero_le`**, **`card_roundBad_succ_le`**: round `0`'s bad pairs `α, γ` are at most `2^27 |E|`
  (`card_alpha`, `card_gamma`), round `j + 1`'s bad challenges at most `roundB (j + 1)` (`card_t` …
  `card_rhoBlock`).
* **`badHit_instOf`**: the bad sets read the circuit only, not π2's setup commitment (`facts_iff_circuit`).
* **The choices and shapes** (`listBound`: two words a commitment; `shapesBound`: `W`'s and `Q`'s shapes, their
  level-`0` lists `listMax0_wShape0`, `listMax0_qShape0_values`, `listMax0_qShape0_block` kernel-checked from the
  certificates), and **`chainSum_le`**: at most `2^29 + 2^14` bad challenges a call.
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2 Pi2.Piop
open Pi1.Sound.Chain
open Security.Recursion (Setup instanceAt)

/-! ## The challenges off the rates -/

theorem chOf_tail (l : List Bytes) (k : ℕ) : chOf l.tail k = chOf l (k + 1) := by
  cases l <;> simp [chOf]

theorem gammaOf_iter (l : List Bytes) : Pi1.challengeAt ((List.tail^[0] l).headD []) 1 = gammaOf l := by
  cases l <;> rfl

/-- A rate's challenge `0` is the challenge of its state. -/
theorem challengeAt_zero (r : Bytes) : Pi1.challengeAt r 0 = chalOf r := by
  unfold Spec.Chain.challengeAt chalOf Spec.Chain.challengeOf
  rw [List.drop_take, List.take_take]
  rfl

/-- Round `0`'s challenges off the rates: `α, γ`. -/
theorem roundChals_zero (l : List Bytes) : roundChals 0 (l.getD 0 []) = [chOf l 0, gammaOf l] := by
  simp [roundChals, chalCount, List.range_succ, challengeAt_zero, chOf, gammaOf]

/-- Round `j + 1`'s challenge off the rates. -/
theorem roundChals_succ (l : List Bytes) (j : ℕ) : roundChals (j + 1) (l.getD (j + 1) []) = [chOf l (j + 1)] := by
  simp [roundChals, chalCount, challengeAt_zero, chOf]

theorem chOf_iter (k : ℕ) (l : List Bytes) : chalOf ((List.tail^[k] l).headD []) = chOf l k := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, chOf_tail]

/-! ## The folds' views -/

/-- **D8t's view of the stream and the rates.** -/
theorem viewValues_eq (statement : List E) (s : Bytes) (sts : List Bytes) :
    viewValues statement (results s 0 valuesBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) (chOf sts 0) (gammaOf sts)
        (chOf sts 1), foldValuesOf s, sigmaTOf s, chOf sts 2⟩ := by
  have e : viewValues statement (results s 0 valuesBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248)
        (chalOf ((List.tail^[0] sts).headD [])) (Pi1.challengeAt ((List.tail^[0] sts).headD []) 1)
        (chalOf ((List.tail^[1] sts).headD [])), foldValuesOf s, sigmaTOf s,
        chalOf ((List.tail^[2] sts).headD [])⟩ := rfl
  rw [e]
  simp only [chOf_iter, gammaOf_iter]

/-- **S32's view of the stream and the rates.** -/
theorem viewBlock_eq (statement : List E) (s : Bytes) (sts : List Bytes) :
    viewBlock statement (results s 0 blockBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) (chOf sts 0) (gammaOf sts)
        (chOf sts 1), coeffsOf s, chOf sts 2, halfRowOf s, chOf sts 3⟩ := by
  have e : viewBlock statement (results s 0 blockBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248)
        (chalOf ((List.tail^[0] sts).headD [])) (Pi1.challengeAt ((List.tail^[0] sts).headD []) 1)
        (chalOf ((List.tail^[1] sts).headD [])), coeffsOf s,
        chalOf ((List.tail^[2] sts).headD []), halfRowOf s,
        chalOf ((List.tail^[3] sts).headD [])⟩ := rfl
  rw [e]
  simp only [chOf_iter, gammaOf_iter]

/-- **A challenge in its bad set is a round's**: round `j`'s challenges read off its rate. -/
theorem badHit_roundBad {fold : Fold} {inst : Instance} {statement : List E} {s : Bytes} {sts : List Bytes}
    {W : WWords inst} {Q : QWords inst} (h : badHit fold badSets inst statement s sts W Q) :
    ∃ j < roundCount fold,
      roundBad fold badSets inst statement s sts (some W) (some Q) j (roundChals j (sts.getD j [])) := by
  have r0 := roundChals_zero sts
  have r1 := roundChals_succ sts 0
  have r2 := roundChals_succ sts 1
  have r3 := roundChals_succ sts 2
  cases fold with
  | values =>
    simp only [badHit, viewValues_eq] at h
    rcases h with h | h | h | h
    · exact ⟨0, by decide, by rw [r0]; unfold roundBad; exact ⟨W, rfl, Or.inl h⟩⟩
    · exact ⟨0, by decide, by rw [r0]; unfold roundBad; exact ⟨W, rfl, Or.inr h⟩⟩
    · exact ⟨1, by decide, by rw [r1]; unfold roundBad; exact ⟨W, rfl, Q, rfl, h⟩⟩
    · exact ⟨2, by decide, by rw [r2]; unfold roundBad; exact ⟨W, rfl, Q, rfl, rfl, h⟩⟩
  | block =>
    simp only [badHit, viewBlock_eq] at h
    rcases h with h | h | h | h | h
    · exact ⟨0, by decide, by rw [r0]; unfold roundBad; exact ⟨W, rfl, Or.inl h⟩⟩
    · exact ⟨0, by decide, by rw [r0]; unfold roundBad; exact ⟨W, rfl, Or.inr h⟩⟩
    · exact ⟨1, by decide, by rw [r1]; unfold roundBad; exact ⟨W, rfl, Q, rfl, h⟩⟩
    · exact ⟨2, by decide, by rw [r2]; unfold roundBad; exact ⟨W, rfl, Q, rfl, Or.inl ⟨rfl, h⟩⟩⟩
    · exact ⟨3, by decide, by rw [r3]; unfold roundBad; exact ⟨W, rfl, Q, rfl, Or.inr ⟨rfl, h⟩⟩⟩

/-! ## Slices of a prefix -/

theorem slice_take {s : Bytes} {a b e : ℕ} (h : b ≤ e) : slice (s.take e) a b = slice s a b := by
  unfold slice
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- Adjacent slices concatenate to their union. -/
theorem slice_append {s : Bytes} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice s a b ++ slice s b c = slice s a c := by
  unfold slice
  have e : c - a = (b - a) + (c - b) := by omega
  rw [e, List.take_add, List.drop_drop]
  congr 3
  omega

theorem slice_zero (s : Bytes) (e : ℕ) : slice s 0 e = s.take e := by
  simp [slice]

theorem scalarsOf_take (statement : List E) {s : Bytes} {e : ℕ} (h : 120 ≤ e) :
    scalarsOf statement (s.take e) = scalarsOf statement s := by
  unfold scalarsOf
  rw [slice_take (by omega), slice_take (by omega), slice_take h]

theorem foldValuesOf_take {s : Bytes} {e : ℕ} (h : 464 ≤ e) : foldValuesOf (s.take e) = foldValuesOf s := by
  unfold foldValuesOf
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [slice_take (by omega)]

theorem sigmaTOf_take {s : Bytes} {e : ℕ} (h : 464 ≤ e) : sigmaTOf (s.take e) = sigmaTOf s := by
  unfold sigmaTOf
  rw [slice_take h]

theorem coeffsOf_take {s : Bytes} {e : ℕ} (h : 344 ≤ e) : coeffsOf (s.take e) = coeffsOf s := by
  unfold coeffsOf
  refine List.map_congr_left fun k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [slice_take (by omega)]

theorem halfRowOf_take {s : Bytes} {e : ℕ} (h : 728 ≤ e) : halfRowOf (s.take e) = halfRowOf s := by
  unfold halfRowOf
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [slice_take (by omega)]

theorem chOf_take {sts : List Bytes} {j k : ℕ} (hk : k < j) : chOf (sts.take j) k = chOf sts k := by
  unfold chOf
  simp [List.getD_eq_getElem?_getD, hk]

theorem gammaOf_take {sts : List Bytes} {j : ℕ} (hj : 0 < j) : gammaOf (sts.take j) = gammaOf sts := by
  unfold gammaOf
  simp [List.getD_eq_getElem?_getD, hj]

/-! ## The segments -/

/-- **The end of round `j`'s segment** in the stream. -/
def segEnd (fold : Fold) (j : ℕ) : ℕ := (((blocksOf fold).take (j + 1)).map List.sum).sum

/-- Round `k`'s segment's length. -/
def segLen (fold : Fold) (k : ℕ) : ℕ := ((blocksOf fold).getD k []).sum

theorem roundCount_eq (fold : Fold) : roundCount fold = (blocksOf fold).length := by
  cases fold <;> rfl

theorem le_streamLen (fold : Fold) : ((blocksOf fold).map List.sum).sum ≤ streamLen fold :=
  Nat.le_add_right _ _

theorem segs_length' {s : Bytes} : ∀ (bl : List (List ℕ)) (p : ℕ), p + (bl.map List.sum).sum ≤ s.length →
    (segs s p p bl).length = bl.length
  | [], _, _ => rfl
  | ns :: bl, p, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [segs, show p + ns.sum ≤ s.length by omega, ↓reduceIte, List.length_cons]
    rw [segs_length' bl (p + ns.sum) (by omega)]

theorem segs_getD_length' {s : Bytes} : ∀ (bl : List (List ℕ)) (p k : ℕ), p + (bl.map List.sum).sum ≤ s.length →
    ((segs s p p bl).getD k []).length = (bl.getD k []).sum
  | [], _, _, _ => rfl
  | ns :: bl, p, k, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [segs, show p + ns.sum ≤ s.length by omega, ↓reduceIte]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [length_slice (by omega) (by omega)]
      omega
    | succ k =>
      simp only [List.getD_cons_succ]
      exact segs_getD_length' bl (p + ns.sum) k (by omega)

theorem flatten_segs {s : Bytes} : ∀ (bl : List (List ℕ)) (p j : ℕ), p + (bl.map List.sum).sum ≤ s.length →
    ((segs s p p bl).take j).flatten = slice s p (p + ((bl.take j).map List.sum).sum)
  | [], p, j, _ => by simp [segs, slice]
  | ns :: bl, p, j, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [segs, show p + ns.sum ≤ s.length by omega, ↓reduceIte]
    cases j with
    | zero => simp [slice]
    | succ j =>
      simp only [List.take_succ_cons, List.flatten_cons, List.map_cons, List.sum_cons]
      rw [flatten_segs bl (p + ns.sum) j (by omega), slice_append (by omega) (by omega)]
      congr 1
      omega

/-- The stream's segments are the fold's blocks'. -/
theorem segs_length_eq {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).length = roundCount fold := by
  rw [segs_length' _ 0 (by have := le_streamLen fold; omega), roundCount_eq]

/-- Round `k`'s segment's length. -/
theorem segs_getD_length {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) (k : ℕ) :
    ((segs s 0 0 (blocksOf fold)).getD k []).length = segLen fold k :=
  segs_getD_length' _ 0 k (by have := le_streamLen fold; omega)

/-- **The chain's messages read the stream up to round `j`'s segment's end.** -/
theorem streamOf_take {fold : Fold} {s : Bytes} {msgs : List Bytes} {j : ℕ} (hl : s.length = streamLen fold)
    (hm : msgs.length = roundCount fold)
    (hseg : ∀ k (hk : k < msgs.length), msgs[k].drop Spec.Pi1.stateBytes = (segs s 0 0 (blocksOf fold)).getD k []) :
    streamOf (msgs.take (j + 1)) = s.take (segEnd fold j) := by
  have hlen := segs_length_eq hl
  have e : (msgs.take (j + 1)).map (·.drop Spec.Pi1.stateBytes) = (segs s 0 0 (blocksOf fold)).take (j + 1) := by
    refine List.ext_getElem (by simp [hm, hlen]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_take]
    have hi : i < msgs.length := by simp at h1; omega
    rw [hseg i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold streamOf
  rw [e, flatten_segs _ 0 _ (by have := le_streamLen fold; omega), Nat.zero_add, slice_zero]
  rfl

/-! ## Locality -/

/-- **Round `j`'s bad set reads the stream up to its segment's end, the rates before it.** -/
theorem roundBad_take {fold : Fold} {bad : BadSets} {inst : Instance} {statement : List E} {s : Bytes}
    {sts : List Bytes} {W : Option (WWords inst)} {Q : Option (QWords inst)} {cs : List E} :
    ∀ {j e : ℕ}, j < roundCount fold → segEnd fold j ≤ e →
      (roundBad fold bad inst statement (s.take e) (sts.take j) W Q j cs ↔
        roundBad fold bad inst statement s sts W Q j cs)
  | 0, e, _, he => by
    have h : 184 ≤ e := by cases fold <;> exact he
    simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e)]
  | 1, e, _, he => by
    have h : 248 ≤ e := by cases fold <;> exact he
    simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e),
      chOf_take (sts := sts) (by omega : 0 < 1), gammaOf_take (sts := sts) (by omega : 0 < 1)]
  | i + 2, e, hj, he => by
    have h0 := chOf_take (sts := sts) (by omega : 0 < i + 2)
    have h1 := chOf_take (sts := sts) (by omega : 1 < i + 2)
    have hg := gammaOf_take (sts := sts) (by omega : 0 < i + 2)
    cases fold with
    | values =>
      have hi : i = 0 := by simp only [roundCount] at hj; omega
      subst hi
      have h : 464 ≤ e := he
      simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, hg,
        foldValuesOf_take h, sigmaTOf_take h]
    | block =>
      have hi : i < 2 := by simp only [roundCount] at hj; omega
      interval_cases i
      · have h : 344 ≤ e := he
        simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, hg,
          coeffsOf_take h, Nat.zero_ne_one, false_and, or_false]
      · have h : 728 ≤ e := he
        have h2 := chOf_take (sts := sts) (by omega : 2 < 3)
        simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, h2, hg,
          coeffsOf_take (s := s) (by omega : 344 ≤ e), halfRowOf_take h]

/-! ## Counting a round's bad challenges -/

open Classical in
-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **Round `0`'s bad pairs `α, γ` are at most `2^27 |E|`**: `α` bad at any `γ` (`2^26 |E|`), or `γ` bad at its `α`
(`|E| 2^26`). -/
theorem card_roundBad_zero_le (fold : Fold) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) :
    (Finset.univ.filter fun p : E × E ↦ roundBad fold badSets inst statement s sts W Q 0 [p.1, p.2]).card ≤
      2 ^ 27 * 2 ^ 192 := by
  open PcsUse.Chain in
  rcases W with _ | W0
  · rw [card_filter_false fun c h ↦ by obtain ⟨W', hW, -⟩ := (by unfold roundBad at h; exact h); cases hW]
    exact Nat.zero_le _
  set sc := scalarsOf statement s
  have hA : (Finset.univ.filter fun p : E × E ↦ badSets.alpha inst sc W0 p.1).card ≤ 2 ^ 26 * 2 ^ 192 := by
    rw [show (Finset.univ.filter fun p : E × E ↦ badSets.alpha inst sc W0 p.1) =
        Finset.univ.filter (badSets.alpha inst sc W0) ×ˢ Finset.univ by ext p; simp,
      Finset.card_product, Finset.card_univ, E.card]
    exact Nat.mul_le_mul_right _ (card_alpha inst sc W0)
  have hG : (Finset.univ.filter fun p : E × E ↦ badSets.gamma inst sc W0 p.1 p.2).card ≤ 2 ^ 192 * 2 ^ 26 := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    calc _ = ∑ α : E, (Finset.univ.filter (badSets.gamma inst sc W0 α)).card := by
          simp only [Finset.card_filter]
      _ ≤ ∑ _α : E, 2 ^ 26 := Finset.sum_le_sum fun α _ ↦ card_gamma inst sc W0 α
      _ = 2 ^ 192 * 2 ^ 26 := by rw [Finset.sum_const, Finset.card_univ, E.card, smul_eq_mul]
  calc _ ≤ (Finset.univ.filter fun p : E × E ↦ badSets.alpha inst sc W0 p.1 ∨
        badSets.gamma inst sc W0 p.1 p.2).card :=
        card_filter_mono fun p h ↦ by
          simp only [roundBad, List.getD_cons_zero, List.getD_cons_succ] at h
          obtain ⟨W', hW, h⟩ := h
          cases hW
          exact h
    _ ≤ (Finset.univ.filter fun p : E × E ↦ badSets.alpha inst sc W0 p.1).card +
        (Finset.univ.filter fun p : E × E ↦ badSets.gamma inst sc W0 p.1 p.2).card := by
        rw [Finset.filter_or]
        exact Finset.card_union_le _ _
    _ ≤ 2 ^ 26 * 2 ^ 192 + 2 ^ 192 * 2 ^ 26 := Nat.add_le_add hA hG
    _ = 2 ^ 27 * 2 ^ 192 := by ring

open Classical in
/-- **Round `j + 1`'s bad challenges are at most `roundB (j + 1)`.** -/
theorem card_roundBad_succ_le (fold : Fold) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) {j : ℕ} (hj : j + 1 < roundCount fold) :
    (Finset.univ.filter fun c ↦ roundBad fold badSets inst statement s sts W Q (j + 1) [c]).card ≤
      roundB (j + 1) := by
  open PcsUse.Chain in
  rcases W with _ | W0
  · rw [card_filter_false fun c h ↦ by obtain ⟨W', hW, -⟩ := (by unfold roundBad at h; exact h); cases hW]
    exact Nat.zero_le _
  rcases Q with _ | Q0
  · rw [card_filter_false fun c h ↦ by
      rcases j with _ | i <;>
      · simp only [roundBad] at h
        obtain ⟨W', -, Q', hQ, -⟩ := h
        cases hQ]
    exact Nat.zero_le _
  rcases j with _ | i
  · refine (card_filter_mono fun c h ↦ ?_).trans
      (card_t inst (scalarsOf statement s) W0 (chOf sts 0) (gammaOf sts) Q0)
    simp only [roundBad, List.getD_cons_zero] at h
    obtain ⟨W', hW, Q', hQ, h⟩ := h
    cases hW
    cases hQ
    exact h
  show _ ≤ 2 ^ 10
  cases fold with
  | values =>
    refine (card_filter_mono fun c h ↦ ?_).trans (card_rho inst (scalarsOf statement s) W0 (chOf sts 0)
      (gammaOf sts) Q0 (chOf sts 1) (foldValuesOf s) (sigmaTOf s))
    simp only [roundBad, List.getD_cons_zero] at h
    obtain ⟨W', hW, Q', hQ, -, h⟩ := h
    cases hW
    cases hQ
    exact h
  | block =>
    rcases i with _ | _ | i
    · refine (card_filter_mono fun c h ↦ ?_).trans (card_x inst (scalarsOf statement s) W0 (chOf sts 0)
        (gammaOf sts) Q0 (chOf sts 1) (coeffsOf s))
      simp only [roundBad, List.getD_cons_zero] at h
      obtain ⟨W', hW, Q', hQ, ⟨-, h⟩ | ⟨h, -⟩⟩ := h
      · cases hW
        cases hQ
        exact h
      · cases h
    · refine (card_filter_mono fun c h ↦ ?_).trans (card_rhoBlock inst (scalarsOf statement s) W0 (chOf sts 0)
        (gammaOf sts) Q0 (chOf sts 1) (coeffsOf s) (chOf sts 2) (halfRowOf s))
      simp only [roundBad, List.getD_cons_zero] at h
      obtain ⟨W', hW, Q', hQ, ⟨h, -⟩ | ⟨-, h⟩⟩ := h
      · cases h
      · cases hW
        cases hQ
        exact h
    · rw [card_filter_false fun c h ↦ by
        simp only [roundBad] at h
        obtain ⟨W', -, Q', -, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> omega]
      exact Nat.zero_le _

/-! ## The bad sets read the circuit only -/

/-- An instance of a circuit alone. -/
def circuitInst (c : Circuit) : Instance := ⟨c, default, default, default⟩

/-- **`Facts` reads the circuit only.** -/
theorem facts_iff_circuit (inst : Instance) : Facts inst ↔ Facts (circuitInst inst.circuit) :=
  ⟨fun h ↦ ⟨h.shape, h.sigma, h.tags, h.tauLt, h.logN_ge, h.logN_le, h.logRow, h.pubJ_le, h.maxGamma_le,
      h.groupsInRow⟩,
    fun h ↦ ⟨h.shape, h.sigma, h.tags, h.tauLt, h.logN_ge, h.logN_le, h.logRow, h.pubJ_le, h.maxGamma_le,
      h.groupsInRow⟩⟩

theorem facts_instOf {d : Spec.Recursion.Deployment} {st : Setup} (h : Facts (instanceAt d st)) :
    Facts (instOf d st.pi1) :=
  (facts_iff_circuit (instOf d st.pi1)).2 ((facts_iff_circuit (instanceAt d st)).1 h)

/-- **The bad sets do not read π2's setup commitment.** -/
theorem badHit_instOf {fold : Fold} {d : Spec.Recursion.Deployment} {st : Setup} {statement : List E} {s : Bytes}
    {sts : List Bytes} {W : WWords (instanceAt d st)} {Q : QWords (instanceAt d st)}
    (h : badHit fold badSets (instanceAt d st) statement s sts W Q) :
    badHit fold badSets (instOf d st.pi1) statement s sts W Q := by
  cases fold with
  | values =>
    simp only [badHit, viewValues_eq, badSets] at h ⊢
    rcases h with ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩
    · exact Or.inl ⟨facts_instOf hf, h⟩
    · exact Or.inr (Or.inl ⟨facts_instOf hf, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨facts_instOf hf, h⟩))
  | block =>
    simp only [badHit, viewBlock_eq, badSets] at h ⊢
    rcases h with ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩ | ⟨hf, h⟩
    · exact Or.inl ⟨facts_instOf hf, h⟩
    · exact Or.inr (Or.inl ⟨facts_instOf hf, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨facts_instOf hf, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨facts_instOf hf, h⟩)))

/-! ## The lists -/

/-- A shape's level-`0` list is its first certificate's (`LeanPcs.code_facts`). -/
theorem listMax0_eq (shape : Spec.LeanPcs.Shape)
    (h : (LeanPcs.pcsCertOf shape.n shape.logInvRate 0).κ + (LeanPcs.pcsCertOf shape.n shape.logInvRate 0).R ≤ 64 ∧
      1 ≤ (LeanPcs.pcsCertOf shape.n shape.logInvRate 0).R) :
    LeanPcs.listMax0 shape = LeanPcs.listOf (LeanPcs.pcsCertOf shape.n shape.logInvRate 0) :=
  (LeanPcs.code_facts (ℓ := LeanPcs.pcsFoldOf shape.n shape.logInvRate 0) h).2.2.2.2.2

theorem wShape0_valid (fold : Fold) : (wShape0 fold).Valid := by
  cases fold <;> decide

theorem qShape0_valid (fold : Fold) : (qShape0 fold).Valid := by
  cases fold <;> decide

/-- **`W`'s level-`0` list**: `171` (`n = 24` and `23`). -/
theorem listMax0_wShape0 (fold : Fold) : LeanPcs.listMax0 (wShape0 fold) = 171 := by
  cases fold <;> (rw [listMax0_eq _ (by decide +kernel)]; decide +kernel)

/-- **`Q`'s level-`0` list with the fold values**: `58` (`n = 28`). -/
theorem listMax0_qShape0_values : LeanPcs.listMax0 (qShape0 .values) = 58 := by
  rw [listMax0_eq _ (by decide +kernel)]; decide +kernel

/-- **`Q`'s level-`0` list with the block fold**: `86` (`n = 27`). -/
theorem listMax0_qShape0_block : LeanPcs.listMax0 (qShape0 .block) = 86 := by
  rw [listMax0_eq _ (by decide +kernel)]; decide +kernel

/-- **The chain's choices**: two where a commitment is named. -/
theorem listBound (fold : Fold) : ListBound (chainSpec fold) listB := by
  refine ⟨fun k ↦ ?_, fun k chunk sh cm h ↦ ?_⟩
  · unfold listB
    split_ifs <;> omega
  · simp only [chainSpec, commitOfSeg] at h
    unfold listB
    split_ifs at h ⊢ <;> omega

/-- **The chain's shapes**: `W`'s and `Q`'s, valid, of at most `171` candidates and `28` variables. -/
theorem shapesBound (fold : Fold) : ShapesBound (chainSpec fold) 171 28 := by
  refine ⟨fun k _ chunk sh cm h ↦ ?_, fun sh hsh ↦ ?_⟩
  · simp only [chainSpec, commitOfSeg] at h
    split_ifs at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [chainSpec]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [chainSpec]
  · simp only [chainSpec, List.mem_cons, List.not_mem_nil, or_false] at hsh
    rcases hsh with rfl | rfl
    · exact ⟨wShape0_valid fold, (listMax0_wShape0 fold).le, by cases fold <;> decide⟩
    · refine ⟨qShape0_valid fold, ?_, by cases fold <;> decide⟩
      cases fold
      · rw [listMax0_qShape0_values]; omega
      · rw [listMax0_qShape0_block]; omega

/-- **At most `2^29 + 2^14` bad challenges a call**, over the choices (`2^29 + 2^12 + 4` with the fold values,
`2^29 + 2^13 + 4` with the block fold: `α, γ`'s `2 · 2^27`, `t`'s `4 (2^26 + 1)`, then `4 · 2^10` a round). -/
theorem chainSum_le (fold : Fold) : chainSum listB roundB (roundCount fold) ≤ 2 ^ 29 + 2 ^ 14 := by
  cases fold <;> decide +kernel

end Pi2.Sound

end
