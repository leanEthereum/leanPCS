module

public import Pi1.Proof.Honest
public import Pi1.Proof.WitnessShuffle

/-!
# The ordinals of the honest record table

`Setup.ordinals` gives each row `2^m + y` of the second half of the record table the first open row of the first half
with the same value, its level and its six words. When the circuit is satisfied, the two halves have the same values
with repeats (**`values_perm`**), so each row finds a row, and the ordinals are the tags of a permutation of the first
half that keeps the values (**`ordinals_match`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Record Shuffle readExt)

section Match

variable {β : Type} [BEq β] [Inhabited β]

/-- One step of the matching of `Setup.ordinals`, the first open row with the value of row `half + i`. -/
def matchStep (values : Array β) (half : ℕ) (state : Array (Option ℕ) × List ℕ) (i : ℕ) :
    Array (Option ℕ) × List ℕ :=
  match state.2.find? (values[·]! == values[half + i]!) with
  | some row => (state.1.push (some row), state.2.erase row)
  | none => (state.1.push none, state.2)

/-- One step of the fill of `Setup.ordinals`, a free row for each row without a match. -/
def fillStep (state : Array ℕ × List ℕ) (row : Option ℕ) : Array ℕ × List ℕ :=
  match row, state.2 with
  | some row, _ => (state.1.push row, state.2)
  | none, next :: free => (state.1.push next, free)
  | none, [] => (state.1.push 0, [])

/-- The rows of `Setup.ordinals` for the values `values` of the rows. -/
def matchedRows (values : Array β) (half : ℕ) : List ℕ :=
  let state := (List.range half).foldl (matchStep values half) (#[], List.range half)
  (state.1.foldl fillStep (#[], state.2)).1.toList

variable [LawfulBEq β]

/-- After `k` steps the matched rows are `rows`, and the open rows have the values of the rows `half + i` for
`k ≤ i < half`. -/
theorem matchStep_foldl (values : Array β) {half : ℕ}
    (hperm : ((List.range half).map (values[·]!)).Perm ((List.range half).map (values[half + ·]!))) {k : ℕ}
    (hk : k ≤ half) : ∃ rows : List ℕ,
      let state := (List.range k).foldl (matchStep values half) (#[], List.range half)
      state.1.toList = rows.map some ∧ rows.length = k ∧ (rows ++ state.2).Nodup ∧ (∀ r ∈ rows ++ state.2, r < half) ∧
        (∀ y (hy : y < rows.length), values[rows[y]]! = values[half + y]!) ∧
        (state.2.map (values[·]!)).Perm ((List.range' k (half - k)).map (values[half + ·]!)) := by
  induction k with
  | zero =>
    refine ⟨[], rfl, rfl, List.nodup_range, fun r hr ↦ List.mem_range.mp hr, nofun, ?_⟩
    simpa only [List.range_zero, List.foldl_nil, Nat.sub_zero, ← List.range_eq_range'] using hperm
  | succ k ih =>
    obtain ⟨rows, hlist, hlen, hnodup, hlt, hvalue, hrest⟩ := ih (by omega)
    clear ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (matchStep values half) (#[], List.range half) = state at *
    obtain ⟨matched, open_⟩ := state
    simp only at hlist hnodup hlt
    simp only [show half - k = half - (k + 1) + 1 by omega, List.range'_succ, List.map_cons] at hrest
    obtain ⟨row, hfind⟩ : ∃ row, open_.find? (values[·]! == values[half + k]!) = some row := by
      refine Option.ne_none_iff_exists'.mp fun hnone ↦ ?_
      obtain ⟨r, hr, hv⟩ := List.mem_map.mp (hrest.mem_iff.mpr List.mem_cons_self)
      exact List.find?_eq_none.mp hnone r hr (beq_iff_eq.mpr hv)
    have hrow : values[row]! = values[half + k]! := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    have herase := List.perm_cons_erase (List.mem_of_find?_eq_some hfind)
    have hsplit : (rows ++ open_).Perm (rows ++ [row] ++ open_.erase row) := by
      simpa only [List.append_assoc, List.singleton_append] using herase.append_left rows
    simp only [matchStep, hfind]
    refine ⟨rows ++ [row], by simp [hlist], by simp [hlen], hsplit.nodup_iff.mp hnodup,
      fun r hr ↦ hlt r (hsplit.mem_iff.mpr hr), fun y hy ↦ ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
      · rw [List.getElem_append_left hy, hvalue y hy]
      · rw [List.getElem_concat_length rfl, hrow, hlen]
    · have h := (herase.map (values[·]!)).symm.trans hrest
      rw [List.map_cons, hrow] at h
      exact h.cons_inv

theorem fillStep_foldl (rows : List ℕ) (acc : Array ℕ) :
    ((rows.map some).foldl fillStep (acc, [])).1.toList = acc.toList ++ rows := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rows ih => simp [fillStep, ih]

/-- **The greedy matching matches each row** when the two halves have the same values with repeats. -/
theorem matchedRows_spec (values : Array β) {half : ℕ}
    (hperm : ((List.range half).map (values[·]!)).Perm ((List.range half).map (values[half + ·]!))) :
    (matchedRows values half).length = half ∧ (matchedRows values half).Nodup ∧
      ∀ y (hy : y < (matchedRows values half).length), (matchedRows values half)[y] < half ∧
        values[(matchedRows values half)[y]]! = values[half + y]! := by
  obtain ⟨rows, hlist, hlen, hnodup, hlt, hvalue, hrest⟩ := matchStep_foldl values hperm le_rfl
  rw [Nat.sub_self, List.range'_zero, List.map_nil] at hrest
  have hrows : matchedRows values half = rows := by
    simp only [matchedRows, ← Array.foldl_toList, hlist, List.map_eq_nil_iff.mp hrest.eq_nil, fillStep_foldl]
    rfl
  rw [hrows]
  exact ⟨hlen, hnodup.sublist (List.sublist_append_left _ _),
    fun y hy ↦ ⟨hlt _ (List.mem_append_left _ (List.getElem_mem hy)), hvalue y hy⟩⟩

end Match

/-- Two lists of blocks of equal lengths zip block by block. -/
theorem zipWith_flatMap {α γ δ ε : Type} (f : α → γ → δ) (l : List ε) (g : ε → List α) (h : ε → List γ)
    (hlen : ∀ x ∈ l, (g x).length = (h x).length) :
    List.zipWith f (l.flatMap g) (l.flatMap h) = l.flatMap fun x ↦ List.zipWith f (g x) (h x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zipWith_append (hlen x List.mem_cons_self),
      ih fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)]

/-- The six words of a record row, zero on a padding row. -/
def recordWords (w : Array UInt64) : Option Record → List UInt64
  | some (a, b) => (a.toList ++ b.toList).map (w.getD · 0)
  | none => List.replicate 6 0

/-- The value that `Setup.ordinals` compares for record row `row`, its level and its six words. -/
def recordValue (c : Circuit) (w : Array UInt64) (row : ℕ) : ℕ × List UInt64 :=
  ((halfLevels c ++ halfLevels c).getD row 0, recordWords w ((recordsOf c).getD row none))

/-- A half of the record table, the records `side s` of each shuffle `s`, padded. -/
def recordHalf (c : Circuit) (side : Shuffle → List Record) : List (Option Record) :=
  (c.shuffles.toList.flatMap fun s ↦ (side s).map some).rightpad (2 ^ recordVars c) none

variable {c : Circuit}

theorem recordHalf_length {side : Shuffle → List Record}
    (hlen : ∀ s ∈ c.shuffles.toList, (side s).length = s.src.length) :
    (recordHalf c side).length = 2 ^ recordVars c := by
  have := records_total c
  simp only [recordHalf, List.length_rightpad, List.length_flatMap, List.length_map] at this ⊢
  rw [List.map_congr_left hlen]
  omega

theorem dst_length (heq : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true) :
    ∀ s ∈ c.shuffles.toList, s.dst.length = s.src.length := fun s hs ↦
  (by simpa using (Array.all_eq_true_iff_forall_mem.mp heq) s (by simpa using hs) : s.src.length = s.dst.length).symm

/-- **The two halves of the record table have the same values** with repeats. -/
theorem values_perm {w pub : Array UInt64} (hsat : c.Satisfied w pub)
    (heq : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true) :
    ((List.range (2 ^ recordVars c)).map (recordValue c w)).Perm
      ((List.range (2 ^ recordVars c)).map fun i ↦ recordValue c w (2 ^ recordVars c + i)) := by
  have hsd := dst_length heq
  let f (l : ℕ) (x : Option Record) : ℕ × List UInt64 := (l, recordWords w x)
  have hlev := halfLevels_length c
  have hsrc := recordHalf_length (c := c) (side := (·.src)) fun _ _ ↦ rfl
  have hdst := recordHalf_length (c := c) (side := (·.dst)) hsd
  have hvalue (i : ℕ) : recordValue c w i =
      f ((halfLevels c ++ halfLevels c).getD i 0) ((recordHalf c (·.src) ++ recordHalf c (·.dst)).getD i none) := rfl
  have hfirst : (List.range (2 ^ recordVars c)).map (recordValue c w) =
      List.zipWith f (halfLevels c) (recordHalf c (·.src)) :=
    List.ext_getElem (by simp [hlev, hsrc]) fun i h1 h2 ↦ by
      have hi : i < 2 ^ recordVars c := by simpa using h1
      rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, hvalue, List.getD_append _ _ _ _ (by omega),
        List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hsecond : (List.range (2 ^ recordVars c)).map (fun i ↦ recordValue c w (2 ^ recordVars c + i)) =
      List.zipWith f (halfLevels c) (recordHalf c (·.dst)) :=
    List.ext_getElem (by simp [hlev, hdst]) fun i h1 h2 ↦ by
      have hi : i < 2 ^ recordVars c := by simpa using h1
      rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, hvalue,
        List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlev, hsrc,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hA : halfLevels c = (c.shuffles.toList.zipIdx.flatMap fun p ↦ List.replicate p.1.src.length p.2).rightpad
      (2 ^ recordVars c) c.shuffles.toList.length := rfl
  have hside (side : Shuffle → List Record) (hlen : ∀ s ∈ c.shuffles.toList, (side s).length = s.src.length) :
      List.zipWith f (halfLevels c) (recordHalf c side) = (c.shuffles.toList.zipIdx.flatMap fun p ↦
        List.zipWith f (List.replicate p.1.src.length p.2) ((side p.1).map some)) ++
        List.replicate (2 ^ recordVars c - (c.shuffles.toList.zipIdx.flatMap fun p ↦
          List.replicate p.1.src.length p.2).length) (f c.shuffles.toList.length none) := by
    have hB := List.flatMap_map Prod.fst (fun s ↦ (side s).map some) (c.shuffles.toList.zipIdx 0)
    rw [List.zipIdx_map_fst] at hB
    have hlenp : ∀ p ∈ c.shuffles.toList.zipIdx,
        (List.replicate p.1.src.length p.2).length = ((side p.1).map some).length := fun p hp ↦ by
      rw [List.length_replicate, List.length_map, hlen p.1 (List.fst_mem_of_mem_zipIdx hp)]
    have hAB : (c.shuffles.toList.zipIdx.flatMap fun p ↦ List.replicate p.1.src.length p.2).length =
        (c.shuffles.toList.zipIdx.flatMap fun p ↦ (side p.1).map some).length := by
      simp only [List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left hlenp)
    rw [hA, recordHalf, hB, List.rightpad, List.rightpad, List.zipWith_append hAB, zipWith_flatMap _ _ _ _ hlenp,
      List.zipWith_replicate, ← hAB, min_self]
  rw [hfirst, hsecond, hside _ fun _ _ ↦ rfl, hside _ hsd]
  refine List.Perm.append_right _ (List.Perm.flatMap_left _ fun p hp ↦ ?_)
  obtain ⟨s, k⟩ := p
  have hs := List.fst_mem_of_mem_zipIdx hp
  let ψ (e : E × E) : ℕ × List UInt64 :=
    (k, [e.1.c0.lane, e.1.c1.lane, e.1.c2.lane, e.2.c0.lane, e.2.c1.lane, e.2.c2.lane])
  have hblock (l : List Record) (hl : l.length = s.src.length) :
      List.zipWith f (List.replicate s.src.length k) (l.map some) =
        (l.map (Prod.map (readExt (w.getD · 0)) (readExt (w.getD · 0)))).map ψ :=
    List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ by
      simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map]
      generalize l[i]'(by simpa using h2) = r
      obtain ⟨a, b⟩ := r
      simp [f, ψ, recordWords, readExt, vector_toList]
  rw [hblock _ rfl, hblock _ (hsd s hs)]
  exact (hsat.2.2.2.2.1 s (Array.mem_toList_iff.mp hs)).map ψ

/-- `Setup.ordinals` at `setupOf` is the greedy matching of the record values. -/
theorem ordinals_setupOf (c : Circuit) (bytecode : List UInt64) (shape root : Spec.Bytes) (w : Array UInt64) :
    (setupOf c bytecode shape root).ordinals w =
      (matchedRows ((List.range (2 * ((recordsOf c).length / 2))).toArray.map (recordValue c w))
        ((recordsOf c).length / 2)).map fun row ↦ tag ((setupOf c bytecode shape root).layout.records.offset + row) :=
  rfl

/-- **The ordinals match the halves.** They are the tags of `2^m` distinct rows of the first half, and row `rows[y]` has
the value of row `2^m + y`. -/
theorem ordinals_match {bytecode : List UInt64} {shape root : Spec.Bytes} {w pub : Array UInt64}
    (hsat : c.Satisfied w pub) (heq : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true) :
    ∃ rows : List ℕ, (setupOf c bytecode shape root).ordinals w =
        rows.map (fun r ↦ tag ((setupOf c bytecode shape root).layout.records.offset + r)) ∧
      rows.length = 2 ^ recordVars c ∧ rows.Nodup ∧
      ∀ y (hy : y < rows.length), rows[y] < 2 ^ recordVars c ∧
        recordValue c w rows[y] = recordValue c w (2 ^ recordVars c + y) := by
  have hhalf : (recordsOf c).length / 2 = 2 ^ recordVars c := by
    have h : (recordsOf c).length = (recordHalf c (·.src) ++ recordHalf c (·.dst)).length := rfl
    rw [h, List.length_append, recordHalf_length (fun _ _ ↦ rfl), recordHalf_length (dst_length heq)]
    omega
  rw [ordinals_setupOf, hhalf]
  set values := (List.range (2 * 2 ^ recordVars c)).toArray.map (recordValue c w)
  have hget : ∀ r < 2 * 2 ^ recordVars c, values[r]! = recordValue c w r := fun r hr ↦ by
    simp [values, hr]
  have h1 : (List.range (2 ^ recordVars c)).map (values[·]!) = (List.range (2 ^ recordVars c)).map (recordValue c w) :=
    List.map_congr_left fun r hr ↦ hget r (by rw [List.mem_range] at hr; omega)
  have h2 : (List.range (2 ^ recordVars c)).map (values[2 ^ recordVars c + ·]!) =
      (List.range (2 ^ recordVars c)).map fun i ↦ recordValue c w (2 ^ recordVars c + i) :=
    List.map_congr_left fun i hi ↦ hget _ (by rw [List.mem_range] at hi; omega)
  obtain ⟨hlen, hnodup, hrows⟩ := matchedRows_spec values (h1 ▸ h2 ▸ values_perm hsat heq)
  refine ⟨_, rfl, hlen, hnodup, fun y hy ↦ ⟨(hrows y hy).1, ?_⟩⟩
  rw [← hget _ (by have := (hrows y hy).1; omega), (hrows y hy).2, hget _ (by omega)]

end Pi1.Proof.Honest

end
