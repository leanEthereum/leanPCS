module

public import VerifierCircuit.Proof.SizesUAnnouncedRecordsOneHot
public import VerifierCircuit.Proof.SizesURowCountRuns
public import VerifierCircuit.Proof.SwitchRecords
import Batteries.Control.Lemmas

/-! # Records of the row count for any hints

A selection over values that are zero or cells, from a one-hot whose entries have cells, returns the selected value or
new cells (`select_records`). The row count records its run from an allocated builder with any hints and any count
with cells (`rowCountU_records`). The guards of `assertEqIf` hold because the selections of the top bit and of the next
bit have different cells.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A product with a factor that has cells is zero or has cells. -/
theorem mul_zero_or_cells (a b : Val) (has : a.cells.isSome ∨ b.cells.isSome) :
    BuildReturns (a.mul b) (fun v => v = .constant 0 ∨ v.cells.isSome) := by
  obtain ⟨_ | x, k⟩ := a <;> obtain ⟨_ | y, l⟩ := b
  · simp at has
  · change BuildReturns (Val.scale y l k) _
    unfold Val.scale
    split
    · exact .pure (.inl rfl)
    split
    · exact .pure (.inr rfl)
    exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure (.inr rfl)
  · change BuildReturns (Val.scale x k l) _
    unfold Val.scale
    split
    · exact .pure (.inl rfl)
    split
    · exact .pure (.inr rfl)
    exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure (.inr rfl)
  · simp only [Val.mul]
    split
    · exact BuildReturns.skip _ fun _ => .pure (.inr rfl)
    split
    · exact BuildReturns.skip _ fun _ => .pure (.inr rfl)
    refine BuildReturns.skip _ fun _ => ?_
    split
    · exact BuildReturns.skip _ fun _ => .pure (.inr rfl)
    · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure (.inr rfl)

/-- A selection over values that are zero or cells, where the values that are not zero are different and the entries
of the one-hot have cells, returns the value at `j` or new cells. -/
theorem select_records {s : Builder} (hs : Allocated s) {o : OneHot} {values : List Val} {j : Nat}
    (ho : OneHotBound o s) (hv : ListBound values s) (len : values.length = o.entries.length)
    (hj : j < values.length) (cells : o.entries.length = 1 ∨ ∀ e ∈ o.entries, e.cells.isSome)
    (form : ∀ v ∈ values, v = .constant 0 ∨ ∃ y, v = .fromLimbs y)
    (apart : ∀ i k (hi : i < values.length) (hk : k < values.length), values[i] = values[k] →
      values[i] ≠ .constant 0 → i = k) :
    Replay s (o.select values) fun v t => ValBound v t ∧ (v = values[j] ∨ NewCells s.values.size v) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hj))
  unfold OneHot.select
  simp only [len, guard_true, pure_bind]
  split
  · rename_i same
    exact Replay.pure hs ⟨hv first List.mem_cons_self,
      .inl (of_decide_eq_true (List.all_eq_true.mp same _ (List.getElem_mem hj))).symm⟩
  rename_i differ
  have allCells : ∀ e ∈ o.entries, e.cells.isSome := by
    refine cells.resolve_left fun one => differ ?_
    have : rest = [] := List.eq_nil_of_length_eq_zero (by simp at len; omega)
    subst this
    simp
  have mem (p : Val × Val) (hp : p ∈ o.entries.zip (first :: rest)) :
      ∃ i, ∃ (h1 : i < o.entries.length) (h2 : i < (first :: rest).length), p = (o.entries[i], (first :: rest)[i]) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    exact ⟨i, by omega, by omega, List.getElem_zip⟩
  have pairwise : (o.entries.zip (first :: rest)).Pairwise fun p q => p.2 ≠ .constant 0 → p.2 ≠ q.2 := by
    rw [List.pairwise_iff_getElem]
    intro i k hi hk lt
    simp only [List.length_zip] at hi hk
    rw [List.getElem_zip, List.getElem_zip]
    exact fun nz e => Nat.ne_of_lt lt (apart i k (by omega) (by omega) e nz)
  refine (distinct_replay _ (fun _ _ => rfl) _ pairwise hs (fun p hp => ?_) (fun _ h => by simp at h)
    fun _ _ _ => by simp).bind fun d t ht st ⟨_, filt⟩ => ?_
  · obtain ⟨i, h1, h2, rfl⟩ := mem p hp
    exact ⟨ho _ (List.getElem_mem _), hv _ (List.getElem_mem _)⟩
  rw [List.filter_nil, List.nil_append] at filt
  rw [filt]
  refine (products_replay _ (fun _ _ => rfl) (n := s.values.size) (target := (first :: rest)[j]) _ (fun p hp => ?_)
    ?_ ht st.size (fun p hp => ?_) (constant_bound 0 t) (.inr (.inl ⟨rfl, fun nz => ?_⟩))).imp
    fun _ _ _ _ ⟨hb, r⟩ => ⟨hb, r.symm⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq, nz⟩ := List.mem_filter.mp hq
    obtain ⟨i, h1, h2, rfl⟩ := mem q hq
    simp only [Prod.swap, ne_eq, decide_eq_true_eq] at nz ⊢
    refine ⟨?_, fun c e => ?_⟩
    · obtain ⟨y, hy⟩ := (form _ (List.getElem_mem h2)).resolve_left nz
      exact ⟨y, hy, (hv _ (List.getElem_mem h2)) y (by rw [hy]; rfl) y[0] (by simp)⟩
    · have := allCells _ (List.getElem_mem h1)
      rw [e] at this
      simp [Val.constant] at this
  · refine List.pairwise_map.mpr ((pairwise.filter _).imp_of_mem fun ha _ r => ?_)
    exact r (by simpa using (List.mem_filter.mp ha).2)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, h1, h2, rfl⟩ := mem q (List.mem_filter.mp hq).1
    exact ⟨(hv _ (List.getElem_mem h2)).lift st, (ho _ (List.getElem_mem h1)).lift st⟩
  · refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.getElem_mem (l := o.entries.zip (first :: rest)) (by simp [len] at hj ⊢; omega), ?_⟩, rfl⟩, ?_⟩
    · simpa [List.getElem_zip] using nz
    · simp [List.getElem_zip]

/-- A selection over the heights `low..=high` of values that are zero or cells, where the values that are not zero are
different, returns the value at the height `h` or new cells. -/
theorem selectHeights_records {s : Builder} (hs : Allocated s) {height : OneHot} (hh : OneHotBound height s)
    {f : Nat → Val} (hf : ∀ k ≤ height.high, ValBound (f k) s) {h : Nat} (lo : height.low ≤ h)
    (hi : h < height.low + height.entries.length)
    (cells : height.entries.length = 1 ∨ ∀ e ∈ height.entries, e.cells.isSome)
    (form : ∀ k ≤ height.high, f k = .constant 0 ∨ ∃ y, f k = .fromLimbs y)
    (apart : ∀ a ≤ height.high, ∀ b ≤ height.high, height.low ≤ a → height.low ≤ b → f a = f b →
      f a ≠ .constant 0 → a = b) :
    Replay s (height.select ((List.range' height.low (height.high + 1 - height.low)).map f))
      fun v t => ValBound v t ∧ (v = f h ∨ NewCells s.values.size v) := by
  have top : height.high + 1 - height.low = height.entries.length := by
    simp only [OneHot.high]
    omega
  refine (select_records hs hh (j := h - height.low) (fun x hx => ?_) (by simp [top]) (by simp [top]; omega)
    cells (fun x hx => ?_) fun i k hi hk e nz => ?_).imp fun v _ _ _ ⟨hb, r⟩ => ⟨hb, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact hf k (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact form k (by omega)
  · simp only [List.length_map, List.length_range'] at hi hk
    simp only [List.getElem_map, List.getElem_range'] at e nz
    have := apart _ (by omega) _ (by omega) (by omega) (by omega) e (by simpa using nz)
    omega
  · simpa [Nat.add_sub_cancel' lo] using r

private theorem records_value {α : Type} {s : Builder} {v : Val} {f : E → Build α} {P : α → Builder → Prop}
    (h : ∀ x, Records s (f x) P) : Records s (v.value >>= f) P :=
  h _

/-- The row count records its run from an allocated builder with any hints, at a count with cells and a height whose
entries have cells. -/
theorem rowCountU_records {s : Builder} (hs : Allocated s) {count : Val} (hc : ValBound count s)
    (countCells : count.cells.isSome) {height : OneHot} (hh : OneHotBound height s) (nonempty : height.entries ≠ [])
    (cells : height.entries.length = 1 ∨ ∀ e ∈ height.entries, e.cells.isSome) (floor : Nat)
    (fits : height.high < 64) :
    Records s (Universal.rowCount count height floor)
      (fun out t => ListBound out t ∧ out.length = height.high + 1) := by
  have filled : 0 < height.entries.length := List.length_pos_of_ne_nil nonempty
  have hH : height.low ≤ height.high := by simp only [OneHot.high]; omega
  unfold Universal.rowCount
  dsimp only
  refine records_value fun v => ?_
  refine ((booleans_records hs ((List.range (height.high + 1)).map v.c0.lane.toNat.testBit)).withRun
    fun _ _ run => run).bind fun bits s₂ hs₂ ss₂ ⟨⟨ids, e, len, idsBound⟩, run⟩ => ?_
  subst e
  have nodup := booleans_nodup run
  simp only [List.length_map, List.length_range] at len
  have bitsBound : ListBound (ids.map Val.ofWord) s₂ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ofWord_bound hs₂ (idsBound i hi)
  have bitWord (k : Nat) (hk : k ≤ height.high) : (ids.map Val.ofWord)[k]! = .ofWord (ids[k]'(by omega)) := by
    rw [getElem!_pos _ k (by simp; omega), List.getElem_map]
  have bitBound (k : Nat) (hk : k ≤ height.high) : ValBound ((ids.map Val.ofWord)[k]!) s₂ :=
    bitsBound _ (by rw [getElem!_pos _ k (by simp; omega)]; exact List.getElem_mem _)
  have bitApart (a b : Nat) (ha : a ≤ height.high) (hb : b ≤ height.high)
      (e : (ids.map Val.ofWord)[a]! = (ids.map Val.ofWord)[b]!) : a = b := by
    rw [bitWord a ha, bitWord b hb] at e
    exact (List.Nodup.getElem_inj_iff nodup).mp (ofWord_inj e)
  refine (mask_gates hs₂ (hh.grow (by omega))).records.bind fun mask s₃ hs₃ ss₃ maskBound => ?_
  refine (Records.loop _ PUnit.unit _ (fun _ _ q => s₃.values.size ≤ q.values.size) hs₃ (Nat.le_refl _)
    fun pre x rest _ q split hq sq _ => ?_).bind fun _ s₄ hs₄ ss₄ grow₄ => ?_
  · obtain ⟨bit, below⟩ := x
    have mem : (bit, below) ∈ ((ids.map Val.ofWord).drop 1).zip mask := by rw [split]; simp
    have bitB : ValBound bit q :=
      valBound_grow (bitsBound _ (List.mem_of_mem_drop (List.of_mem_zip mem).1)) (by omega)
    have belowB : ValBound below q := valBound_grow (maskBound _ (List.of_mem_zip mem).2) sq
    have bitCells : bit.cells.isSome := by
      obtain ⟨i, -, e⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.of_mem_zip mem).1)
      rw [← e]
      rfl
    dsimp only
    refine (add_replay hq _ _ (constant_bound 1 q) belowB).records.bind fun sel q₁ hq₁ sq₁ selB => ?_
    refine (assertEqIf_records hq₁ selB (valBound_grow bitB sq₁) (constant_bound 0 q₁) fun e => ?_).bind
      fun _ q₂ hq₂ sq₂ _ => Records.pure hq₂ ⟨_, rfl, sq.trans (sq₁.trans sq₂)⟩
    rw [e] at bitCells
    simp [Val.constant] at bitCells
  have nextAt : height.low < height.low + height.entries.length := by omega
  refine (selectHeights_records hs₄ (hh.grow (by omega)) (fun k hk => valBound_grow (bitBound k hk) (by omega))
    (h := height.low) le_rfl nextAt cells (fun k hk => .inr ⟨_, bitWord k hk⟩)
    fun a ha b hb _ _ e _ => bitApart a b ha hb e).records.bind fun top s₅ hs₅ ss₅ ⟨topB, topForm⟩ => ?_
  have topSome : top.cells.isSome := by
    rcases topForm with e | ⟨X, hX, -⟩
    · rw [e, bitWord _ hH]
      rfl
    · simp [hX]
  refine (pack_replay hs₅ ((ids.map Val.ofWord).take height.high) 0 (by simp; omega)
    fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)).records.bind
    fun packed s₆ hs₆ ss₆ packedB => ?_
  refine (selectHeights_replay hs₆ (hh.grow (by omega)) filled fun k _ => ?_).records.bind
    fun lowX s₇ hs₇ ss₇ lowXB => ?_
  · split <;> exact constant_bound _ _
  refine (mul_replay hs₇ _ _ (valBound_grow topB (by omega)) lowXB).records.bind fun prod₁ s₈ hs₈ ss₈ prod₁B => ?_
  refine (add_replay hs₈ _ _ (valBound_grow packedB (by omega)) prod₁B).records.bind fun low s₉ hs₉ ss₉ lowB => ?_
  refine (selectHeights_replay hs₉ (hh.grow (by omega)) filled fun k _ => constant_bound _ _).records.bind
    fun xh s₁₀ hs₁₀ ss₁₀ xhB => ?_
  refine (mul_replay hs₁₀ _ _ (valBound_grow topB (by omega)) xhB).records.bind fun prod₂ s₁₁ hs₁₁ ss₁₁ prod₂B => ?_
  refine (add_replay hs₁₁ _ _ (valBound_grow lowB (by omega)) prod₂B).records.bind fun total s₁₂ hs₁₂ ss₁₂ totalB => ?_
  refine (assertEq_records hs₁₂ (valBound_grow hc (by omega)) totalB (.inr (.inl countCells))).bind
    fun _ s₁₃ hs₁₃ ss₁₃ _ => ?_
  refine ((mul_replay hs₁₃ _ _ (valBound_grow topB (by omega)) (valBound_grow lowB (by omega))).records.returns
    (mul_zero_or_cells top low (.inl topSome))).bind fun prod₃ s₁₄ hs₁₄ ss₁₄ ⟨prod₃B, prod₃Form⟩ => ?_
  refine (assertEq_records hs₁₄ prod₃B (constant_bound 0 _) ?_).bind fun _ s₁₅ hs₁₅ ss₁₅ _ => ?_
  · rcases prod₃Form with e | c
    · exact .inl (by rw [e])
    · exact .inr (.inl c)
  refine (selectHeights_replay hs₁₅ (hh.grow (by omega)) filled fun k _ => constant_bound _ _).records.bind
    fun above s₁₆ hs₁₆ ss₁₆ aboveB => ?_
  have ending (t : Builder) (ht : Allocated t) (st : s₂.values.size ≤ t.values.size) :
      Records t (Pure.pure (ids.map Val.ofWord)) (fun out t => ListBound out t ∧ out.length = height.high + 1) :=
    Records.pure ht ⟨fun x hx => valBound_grow (bitsBound x hx) st, by simp [len]⟩
  split
  · refine (selectHeights_records hs₁₆ (hh.grow (by omega)) (fun k hk => ?_) (h := height.low) le_rfl nextAt cells
      (fun k hk => ?_) fun a ha b hb _ _ e nz => ?_).records.bind fun next s₁₇ hs₁₇ ss₁₇ ⟨nextB, nextForm⟩ => ?_
    · split
      · exact valBound_grow (bitBound (k - 1) (by omega)) (by omega)
      · exact constant_bound _ _
    · split
      · exact .inr ⟨_, bitWord (k - 1) (by omega)⟩
      · exact .inl rfl
    · by_cases pa : a > floor
      · by_cases pb : b > floor
        · rw [ite_eq_left pa, ite_eq_left pb] at e
          have := bitApart (a - 1) (b - 1) (by omega) (by omega) e
          omega
        · rw [ite_eq_left pa, ite_eq_right pb, bitWord _ (by omega)] at e
          simp [Val.ofWord, Val.fromLimbs, Val.constant] at e
      · exact absurd (ite_eq_right pa) nz
    refine (pack_replay hs₁₇ ((ids.map Val.ofWord).take (height.high - 1)) 0 (by simp; omega)
      fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)).records.bind
      fun p₂ s₁₈ hs₁₈ ss₁₈ p₂B => ?_
    refine (selectHeights_replay hs₁₈ (hh.grow (by omega)) filled fun k _ => ?_).records.bind
      fun t₃ s₁₉ hs₁₉ ss₁₉ t₃B => ?_
    · split <;> exact constant_bound _ _
    refine (mul_replay hs₁₉ _ _ (valBound_grow topB (by omega)) t₃B).records.bind fun t₄ s₂₀ hs₂₀ ss₂₀ t₄B => ?_
    refine (add_replay hs₂₀ _ _ (valBound_grow p₂B (by omega)) t₄B).records.bind
      fun below₁ s₂₁ hs₂₁ ss₂₁ below₁B => ?_
    refine (selectHeights_replay hs₂₁ (hh.grow (by omega)) filled fun k _ => ?_).records.bind
      fun t₅ s₂₂ hs₂₂ ss₂₂ t₅B => ?_
    · split <;> exact constant_bound _ _
    refine (mul_replay hs₂₂ _ _ (valBound_grow nextB (by omega)) t₅B).records.bind fun t₆ s₂₃ hs₂₃ ss₂₃ t₆B => ?_
    refine (add_replay hs₂₃ _ _ (valBound_grow below₁B (by omega)) t₆B).records.bind
      fun below s₂₄ hs₂₄ ss₂₄ belowB => ?_
    have apart := rowCount_top_next_apart nodup (by omega) idsBound (by omega : s₂.values.size ≤ s₄.values.size)
      (by omega : s₅.values.size ≤ s₁₆.values.size) topForm (fun _ => topB.first) nextForm
    refine (add_isSome_replay hs₂₄ (valBound_grow topB (by omega)) (valBound_grow nextB (by omega)) (.inl topSome)
      apart).records.bind fun t₇ s₂₅ hs₂₅ ss₂₅ ⟨t₇B, t₇Some⟩ => ?_
    refine (assertEqIf_records hs₂₅ (valBound_grow aboveB (by omega)) t₇B (constant_bound 1 _) fun e => ?_).bind
      fun _ s₂₆ hs₂₆ ss₂₆ _ => ?_
    · rw [e] at t₇Some
      simp [Val.constant] at t₇Some
    refine records_value fun x => ?_
    refine ((val_free_replay hs₂₆ x⁻¹).records.withRun fun _ _ run => free_new run).bind
      fun inv s₂₈ hs₂₈ ss₂₈ ⟨⟨invB, _⟩, y, e, hy⟩ => ?_
    subst e
    refine (mul_newCells hs₂₈ (valBound_grow belowB (by omega)) (invB y rfl)).records.bind
      fun t₈ s₂₉ hs₂₉ ss₂₉ ⟨t₈B, t₈Form⟩ => ?_
    have nextShape := zero_or_cells (by rw [bitWord _ (by omega)]; rfl) nextForm
    refine (assertEqIf_records hs₂₉ (valBound_grow aboveB (by omega)) t₈B (valBound_grow nextB (by omega))
      fun same => ?_).bind fun _ s₃₀ hs₃₀ ss₃₀ _ => ending s₃₀ hs₃₀ (by omega)
    rcases t₈Form with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨X, hX, nX⟩
    · rcases nextShape with rfl | some
      · rfl
      · simp [Val.constant, ← same] at some
    · exfalso
      have hY : y[0] < s₁₇.values.size := nextB.first (x := y) same.symm
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hY (le_trans (by omega : s₁₇.values.size ≤ s₂₆.values.size) hy))
    · exfalso
      rw [hX] at same
      have hY : X[0] < s₁₇.values.size := nextB.first (x := X) same.symm
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hY (le_trans (by omega : s₁₇.values.size ≤ s₂₈.values.size) nX))
  · exact ending s₁₆ hs₁₆ (by omega)

end VerifierCircuit.Proof
