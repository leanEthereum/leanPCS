module

public import Pi2.Sound.ChainDefs

/-!
# π2's chain, round by round

* **`badHit_roundBad`**: a challenge of the verifier's chain in its bad set (`badHit`) is round `j`'s, for some
  `j < roundCount fold`, in `roundBad`'s terms: the fold's view of the stream and the states (`viewValues_eq`,
  `viewBlock_eq`) is the public scalars, the challenges `chOf`, the fold values or `P`'s coefficients and the half
  row.
* **Locality** (`roundBad_take`): round `j`'s bad set reads the stream up to round `j`'s segment's end (`segEnd`) and
  the states of the rounds before it; the chain's messages' segments are the stream's (`streamOf_take`,
  `segs_length_eq`, `segs_getD_length`).
* **`card_roundBad_le`**: round `j`'s bad challenges are at most `roundB j` (`card_alpha` … `card_rhoBlock`).
* **`badHit_instOf`**: the bad sets read the circuit only, not π2's setup commitment (`facts_iff_circuit`).
* **The lists** (`listMax0_wShape0`, `listMax0_qShape0`, kernel-checked from the certificates), the chain's lists'
  bound (`listBound`), and **`chainSum_le`**: at most `2^43` bad challenges a call, counted over the lists.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Pi1.Sound.Chain Pi1.Sound.Rate
open Security.Recursion (Setup instanceAt)

/-! ## The challenges off the states -/

theorem chOf_tail (l : List Bytes) (k : ℕ) : chOf l.tail k = chOf l (k + 1) := by
  cases l <;> simp [chOf]

theorem chOf_iter (k : ℕ) (l : List Bytes) : Pi1.challengeOf ((List.tail^[k] l).headD []) = chOf l k := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, chOf_tail]

/-! ## The folds' views -/

/-- **D8t's view of the stream and the states.** -/
theorem viewValues_eq (statement : List E) (s : Bytes) (sts : List Bytes) :
    viewValues statement (results s 0 valuesBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) (chOf sts 0) (chOf sts 1)
        (chOf sts 2), foldValuesOf s, sigmaTOf s, chOf sts 3⟩ := by
  have e : viewValues statement (results s 0 valuesBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248)
        (Pi1.challengeOf ((List.tail^[0] sts).headD [])) (Pi1.challengeOf ((List.tail^[1] sts).headD []))
        (Pi1.challengeOf ((List.tail^[2] sts).headD [])), foldValuesOf s, sigmaTOf s,
        Pi1.challengeOf ((List.tail^[3] sts).headD [])⟩ := rfl
  rw [e]
  simp only [chOf_iter]

/-- **S32's view of the stream and the states.** -/
theorem viewBlock_eq (statement : List E) (s : Bytes) (sts : List Bytes) :
    viewBlock statement (results s 0 blockBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) (chOf sts 0) (chOf sts 1)
        (chOf sts 2), coeffsOf s, chOf sts 3, halfRowOf s, chOf sts 4⟩ := by
  have e : viewBlock statement (results s 0 blockBlocks sts) =
      some ⟨headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136) (slice s 136 160)
        (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248)
        (Pi1.challengeOf ((List.tail^[0] sts).headD [])) (Pi1.challengeOf ((List.tail^[1] sts).headD []))
        (Pi1.challengeOf ((List.tail^[2] sts).headD [])), coeffsOf s,
        Pi1.challengeOf ((List.tail^[3] sts).headD []), halfRowOf s,
        Pi1.challengeOf ((List.tail^[4] sts).headD [])⟩ := rfl
  rw [e]
  simp only [chOf_iter]

/-- **A challenge in its bad set is a round's.** -/
theorem badHit_roundBad {fold : Fold} {inst : Instance} {statement : List E} {s : Bytes} {sts : List Bytes}
    {W : WWords inst} {Q : QWords inst} (h : badHit fold badSets inst statement s sts W Q) :
    ∃ j < roundCount fold, roundBad fold badSets inst statement s sts (some W) (some Q) j (chOf sts j) := by
  cases fold with
  | values =>
    simp only [badHit, viewValues_eq] at h
    rcases h with h | h | h | h
    · exact ⟨0, by decide, by unfold roundBad; exact ⟨W, rfl, h⟩⟩
    · exact ⟨1, by decide, by unfold roundBad; exact ⟨W, rfl, h⟩⟩
    · exact ⟨2, by decide, by unfold roundBad; exact ⟨W, rfl, Q, rfl, h⟩⟩
    · exact ⟨3, by decide, by unfold roundBad; exact ⟨W, rfl, Q, rfl, rfl, h⟩⟩
  | block =>
    simp only [badHit, viewBlock_eq] at h
    rcases h with h | h | h | h | h
    · exact ⟨0, by decide, by unfold roundBad; exact ⟨W, rfl, h⟩⟩
    · exact ⟨1, by decide, by unfold roundBad; exact ⟨W, rfl, h⟩⟩
    · exact ⟨2, by decide, by unfold roundBad; exact ⟨W, rfl, Q, rfl, h⟩⟩
    · exact ⟨3, by decide, by unfold roundBad; exact ⟨W, rfl, Q, rfl, Or.inl ⟨rfl, h⟩⟩⟩
    · exact ⟨4, by decide, by unfold roundBad; exact ⟨W, rfl, Q, rfl, Or.inr ⟨rfl, h⟩⟩⟩

/-! ## Slices of a prefix -/

theorem slice_take {s : Bytes} {a b e : ℕ} (h : b ≤ e) : slice (s.take e) a b = slice s a b := by
  unfold slice
  rw [List.drop_take, List.take_take]
  congr 1
  omega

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
    (hseg : ∀ k (hk : k < msgs.length), msgs[k].drop 32 = (segs s 0 0 (blocksOf fold)).getD k []) :
    streamOf (msgs.take (j + 1)) = s.take (segEnd fold j) := by
  have hlen := segs_length_eq hl
  have e : (msgs.take (j + 1)).map (·.drop 32) = (segs s 0 0 (blocksOf fold)).take (j + 1) := by
    refine List.ext_getElem (by simp [hm, hlen]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_take]
    have hi : i < msgs.length := by simp at h1; omega
    rw [hseg i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold streamOf
  rw [e, flatten_segs _ 0 _ (by have := le_streamLen fold; omega), Nat.zero_add, slice_zero]
  rfl

/-! ## Locality -/

theorem segEnd_values : ∀ j < 4, segEnd .values j = [184, 184, 248, 464].getD j 0 := by decide

theorem segEnd_block : ∀ j < 5, segEnd .block j = [184, 184, 248, 344, 728].getD j 0 := by decide

/-- **Round `j`'s bad set reads the stream up to its segment's end, the states before it.** -/
theorem roundBad_take {fold : Fold} {bad : BadSets} {inst : Instance} {statement : List E} {s : Bytes}
    {sts : List Bytes} {W : Option (WWords inst)} {Q : Option (QWords inst)} {c : E} :
    ∀ {j e : ℕ}, j < roundCount fold → segEnd fold j ≤ e →
      (roundBad fold bad inst statement (s.take e) (sts.take j) W Q j c ↔
        roundBad fold bad inst statement s sts W Q j c)
  | 0, e, _, he => by
    have h : 184 ≤ e := by cases fold <;> exact he
    simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e)]
  | 1, e, _, he => by
    have h : 184 ≤ e := by cases fold <;> exact he
    simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e),
      chOf_take (sts := sts) (by omega : 0 < 1)]
  | 2, e, _, he => by
    have h : 248 ≤ e := by cases fold <;> exact he
    simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e),
      chOf_take (sts := sts) (by omega : 0 < 2), chOf_take (sts := sts) (by omega : 1 < 2)]
  | i + 3, e, hj, he => by
    have h0 := chOf_take (sts := sts) (by omega : 0 < i + 3)
    have h1 := chOf_take (sts := sts) (by omega : 1 < i + 3)
    have h2 := chOf_take (sts := sts) (by omega : 2 < i + 3)
    cases fold with
    | values =>
      have hi : i = 0 := by simp only [roundCount] at hj; omega
      subst hi
      have h : 464 ≤ e := he
      simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, h2,
        foldValuesOf_take h, sigmaTOf_take h]
    | block =>
      have hi : i < 2 := by simp only [roundCount] at hj; omega
      interval_cases i
      · have h : 344 ≤ e := he
        simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, h2,
          coeffsOf_take h, Nat.zero_ne_one, false_and, or_false]
      · have h : 728 ≤ e := he
        have h3 := chOf_take (sts := sts) (by omega : 3 < 4)
        simp only [roundBad, scalarsOf_take statement (s := s) (by omega : 120 ≤ e), h0, h1, h2, h3,
          coeffsOf_take (s := s) (by omega : 344 ≤ e), halfRowOf_take h]

/-! ## Counting a round's bad challenges -/

open Classical in
/-- **Round `j`'s bad challenges are at most `roundB j`.** -/
theorem card_roundBad_le (fold : Fold) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) {j : ℕ} (hj : j < roundCount fold) :
    (Finset.univ.filter (roundBad fold badSets inst statement s sts W Q j)).card ≤ roundB j := by
  rcases W with _ | W0
  · rw [Finset.filter_false_of_mem fun c _ h ↦ by
      unfold roundBad at h
      obtain ⟨W', hW, -⟩ := h
      cases hW]
    exact Nat.zero_le _
  match j, hj with
  | 0, _ =>
    refine (Finset.card_le_card fun c hc ↦ ?_).trans (card_alpha inst (scalarsOf statement s) W0)
    have h := (Finset.mem_filter.mp hc).2
    simp only [roundBad] at h
    obtain ⟨W', hW, h⟩ := h
    cases hW
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  | 1, _ =>
    refine (Finset.card_le_card fun c hc ↦ ?_).trans
      (card_gamma inst (scalarsOf statement s) W0 (chOf sts 0))
    have h := (Finset.mem_filter.mp hc).2
    simp only [roundBad] at h
    obtain ⟨W', hW, h⟩ := h
    cases hW
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  | j + 2, _ =>
    rcases Q with _ | Q0
    · rw [Finset.filter_false_of_mem fun c _ h ↦ by
        rcases j with _ | i
        · simp only [roundBad] at h
          obtain ⟨W', -, Q', hQ, -⟩ := h
          cases hQ
        · simp only [roundBad] at h
          obtain ⟨W', -, Q', hQ, -⟩ := h
          cases hQ]
      exact Nat.zero_le _
    rcases j with _ | i
    · refine (Finset.card_le_card fun c hc ↦ ?_).trans
        (card_t inst (scalarsOf statement s) W0 (chOf sts 0) (chOf sts 1) Q0)
      have h := (Finset.mem_filter.mp hc).2
      simp only [roundBad] at h
      obtain ⟨W', hW, Q', hQ, h⟩ := h
      cases hW
      cases hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · show _ ≤ 2 ^ 10
      cases fold with
      | values =>
        refine (Finset.card_le_card fun c hc ↦ ?_).trans
          (card_rho inst (scalarsOf statement s) W0 (chOf sts 0) (chOf sts 1) Q0 (chOf sts 2) (foldValuesOf s)
            (sigmaTOf s))
        have h := (Finset.mem_filter.mp hc).2
        simp only [roundBad] at h
        obtain ⟨W', hW, Q', hQ, -, h⟩ := h
        cases hW
        cases hQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      | block =>
        rcases i with _ | _ | i
        · refine (Finset.card_le_card fun c hc ↦ ?_).trans
            (card_x inst (scalarsOf statement s) W0 (chOf sts 0) (chOf sts 1) Q0 (chOf sts 2) (coeffsOf s))
          have h := (Finset.mem_filter.mp hc).2
          simp only [roundBad] at h
          obtain ⟨W', hW, Q', hQ, h⟩ := h
          cases hW
          cases hQ
          rcases h with ⟨-, h⟩ | ⟨h, -⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · cases h
        · refine (Finset.card_le_card fun c hc ↦ ?_).trans
            (card_rhoBlock inst (scalarsOf statement s) W0 (chOf sts 0) (chOf sts 1) Q0 (chOf sts 2) (coeffsOf s)
              (chOf sts 3) (halfRowOf s))
          have h := (Finset.mem_filter.mp hc).2
          simp only [roundBad] at h
          obtain ⟨W', hW, Q', hQ, h⟩ := h
          cases hW
          cases hQ
          rcases h with ⟨h, -⟩ | ⟨-, h⟩
          · cases h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · rw [Finset.filter_false_of_mem fun c _ h ↦ by
            simp only [roundBad] at h
            obtain ⟨W', -, Q', -, h⟩ := h
            rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega]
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
theorem listMax0_eq (shape : LeanPcs.Shape)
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

theorem listB_values : listB .values = fun k ↦ if k = 0 then 342 else if k = 2 then 116 else 1 := by
  funext k
  simp only [listB, listMax0_wShape0, listMax0_qShape0_values]

theorem listB_block : listB .block = fun k ↦ if k = 0 then 342 else if k = 2 then 172 else 1 := by
  funext k
  simp only [listB, listMax0_wShape0, listMax0_qShape0_block]

/-- **The chain's lists**: its commitments at valid shapes, twice their level-`0` lists within `listB`. -/
theorem listBound (fold : Fold) : ListBound (chainSpec fold) (listB fold) := by
  refine ⟨fun k ↦ ?_, fun k chunk sh cm h ↦ ?_⟩
  · cases fold
    · rw [listB_values]; dsimp only; split_ifs <;> omega
    · rw [listB_block]; dsimp only; split_ifs <;> omega
  · simp only [chainSpec, commitOfSeg] at h
    split_ifs at h with h0 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      subst h0
      exact ⟨wShape0_valid fold, by simp [listB]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      subst h2
      exact ⟨qShape0_valid fold, by simp [listB]⟩

/-- **At most `2^43` bad challenges a call**, counted over the lists (D8t about `2^41.3`, S32 `2^41.9`). -/
theorem chainSum_le (fold : Fold) : chainSum (listB fold) roundB (roundCount fold) ≤ 2 ^ 43 := by
  cases fold
  · rw [listB_values]; decide +kernel
  · rw [listB_block]; decide +kernel

end Pi2.Sound

/-- info: 'Pi2.Sound.badHit_roundBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.badHit_roundBad

/-- info: 'Pi2.Sound.roundBad_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.roundBad_take

/-- info: 'Pi2.Sound.streamOf_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.streamOf_take

/-- info: 'Pi2.Sound.card_roundBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.card_roundBad_le

/-- info: 'Pi2.Sound.badHit_instOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.badHit_instOf

/-- info: 'Pi2.Sound.listBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.listBound

/-- info: 'Pi2.Sound.chainSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.chainSum_le

end
