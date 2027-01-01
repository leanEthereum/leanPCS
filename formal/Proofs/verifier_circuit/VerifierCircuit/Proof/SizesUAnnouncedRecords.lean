module

public import VerifierCircuit.Proof.SizesUAnnouncedRecordsRow
public import VerifierCircuit.Proof.SizesUAnnouncedRecordsStack
public import VerifierCircuit.Proof.SizesUAnnouncedReplay
public import VerifierCircuit.Proof.WhirLevelULadderOfReplay
public import VerifierCircuit.Proof.WhirRunsLevel
public import VerifierCircuit.Proof.BusSidesUCount
import Batteries.Control.Lemmas

/-! # Records of the announced sizes for any hints

The size gadget `Universal.readAnnounced` records its run from an allocated builder and a ready transcript, for any
hints (`readAnnouncedU_records`). At the empty proof the class search rejects and the sizes are those of the least class
of the range, so the builder is not honest. Each guard of the gadget reads only the class, which is the least class or
a class that the search admits, and the structure of the values, never a hint.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors)
open Spec.VerifierCircuit.Universal (Range)

/-- A class that the size gadget can take: the least class of the range or a class that the search admits. -/
def ClassOf (r : Range) (code : List K) (c : Shape) : Prop :=
  c = r.low ∨ r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity

private theorem records_mapM_forall₂ {α β : Type} (f : β → Build α) (B : β → α → Builder → Prop)
    (grow : ∀ {x y s t}, B x y s → Allocated s → Allocated t → s.values.size ≤ t.values.size → B x y t) :
    ∀ (xs : List β) {s : Builder}, Allocated s →
      (∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Records t (f x) (B x)) →
      Records s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys)
  | [], _, hs, _ => Records.pure hs .nil
  | x :: xs, s, hs, step => by
    rw [List.mapM_cons]
    refine (step x (by simp) s hs le_rfl).bind fun y t ht st hy => ?_
    refine (records_mapM_forall₂ f B grow xs ht fun x' hx' u hu tu =>
      step x' (by simp [hx']) u hu (st.trans tu)).bind fun ys u hu tu rest => Records.pure hu ?_
    exact .cons (grow hy ht hu tu) rest

private theorem find_records {s : Builder} (hs : Allocated s) (r : Range) (vs : List Val) (code : List K) :
    Records s (r.find vs code) (fun x _ => ∀ c, x = some c →
      r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity) := by
  have values : ∀ (xs : List Val) {s : Builder}, Allocated s → Records s (xs.mapM Val.value) (fun _ _ => True) := by
    intro xs
    induction xs with
    | nil => exact fun hs => Records.pure hs trivial
    | cons x xs ih =>
      intro s hs
      rw [List.mapM_cons]
      exact Records.bind (f := x.value) (P := fun _ _ => True) ⟨_, s, rfl, hs, le_rfl, trivial⟩ fun _ b hb _ _ =>
        (ih hb).bind fun _ c hc _ _ => Records.pure hc trivial
  unfold Range.find
  refine (values vs hs).bind fun values b hb _ _ => ?_
  split <;> refine Records.pure hb fun c h => ?_
  · simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨⟨has, fits⟩, e⟩ := h
    rw [Option.some.inj e] at has fits
    cases hl : c.layout code with
    | none => simp [hl] at fits
    | some lc => exact ⟨has, lc, rfl, by simpa [hl] using fits⟩
  · cases h

theorem chooseClass_records {s : Builder} (hs : Allocated s) {t : Transcript} (ht : Ready t s) (r : Range)
    (vs : List Val) (code : List K) :
    RecordingStage s t (chooseClass r vs code) (fun c _ => ClassOf r code c) := by
  obtain ⟨x, b, run, hb, sb, ok⟩ := find_records hs r vs code
  have first : ((liftM (r.find vs code) : Walk _).run t).run s = some ((x, t), b) := by
    change ((r.find vs code) >>= fun x => pure (x, t)).run s = _
    rw [StateT.run_bind, run]
    rfl
  unfold chooseClass
  cases x with
  | some c =>
    refine ⟨c, t, b, ?_, hb, sb, ht.grow sb, .inr (ok c rfl)⟩
    rw [StateT.run_bind, StateT.run_bind, first]
    rfl
  | none =>
    refine ⟨r.low, { t with cursor := { t.cursor with exhausted := true } }, b, ?_, hb, sb, ht.grow sb, .inl rfl⟩
    rw [StateT.run_bind, StateT.run_bind, first]
    rfl

private theorem announcedSize_records {s : Builder} (hs : Allocated s) {low high value : Nat} (lowV : low ≤ value)
    (valueHigh : value ≤ high) {announced : Val} (ha : ValBound announced s) (cells : announced.cells.isSome) :
    Records s (announcedSize low high value announced) (fun o t => o.low = low ∧ o.value = value ∧
      o.entries.length = high - low + 1 ∧ OneHotBound o t ∧ Pins.Front.OneHot.Separate t o) := by
  unfold announcedSize
  refine (oneHot_new_records hs lowV valueHigh).bind fun o t ht st ⟨hl, hv, hn, hb, sep⟩ => ?_
  let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
  have wordsBound : ListBound words t := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ _
  refine (oneHot_select_replay ht o words hb wordsBound (by simp [words, hn]; omega)
    (by simp [words]; omega)).records.bind fun x u hu tu hx => ?_
  refine (assertEq_records hu (valBound_grow ha (st.trans tu)) hx (.inr (.inl cells))).bind fun _ q hq uq _ =>
    Records.pure hq ⟨hl, hv, hn, hb.grow (tu.trans uq), sep.grow (by rw [ht.size, hq.size]; omega)⟩

/-- A one-hot that `OneHot.new` gives at a value in its interval. -/
def Sized (t : Builder) (low high value : Nat) (o : OneHot) : Prop :=
  o.low = low ∧ o.value = value ∧ o.entries.length = high - low + 1 ∧ OneHotBound o t ∧
    Pins.Front.OneHot.Separate t o

theorem Sized.grow {t u : Builder} {low high value : Nat} {o : OneHot} (h : Sized t low high value o)
    (ht : Allocated t) (hu : Allocated u) (g : t.values.size ≤ u.values.size) : Sized u low high value o :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.grow g, h.2.2.2.2.grow (by rw [ht.size, hu.size]; exact g)⟩

private theorem Sized.fits {t : Builder} {low high value : Nat} {o : OneHot} (h : Sized t low high value o)
    (lowV : low ≤ value) (valueHigh : value ≤ high) : SizeFits t o ∧ o.high = high := by
  obtain ⟨hl, hv, hn, -, sep⟩ := h
  have high' : o.high = high := by simp only [OneHot.high]; omega
  exact ⟨⟨List.ne_nil_of_length_pos (by omega), by omega, by omega, sep⟩, high'⟩

/-- The Build part of the size gadget records at a class that it can take, from scalars with cells. -/
private theorem sizesOf_records {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {s : Builder} (hs : Allocated s) {c : Shape} (hc : ClassOf r code c) {announced : List Val}
    (ha : ListBound announced s) (len : announced.length = 2 + tables.length)
    (cells : ∀ v ∈ announced, v.cells.isSome) :
    Records s (sizesOf l r announced c) (fun x t => CountsBound x.1 t ∧ LadderOfBound x.1.ladder t ∧
      ∀ row ∈ x.2, ListBound row t) := by
  obtain ⟨has, lc, fixed, fits⟩ : r.has c = true ∧ ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
    rcases hc with rfl | found
    · obtain ⟨has, low, -⟩ := range_layout_facts hr
      exact ⟨has, low⟩
    · exact found
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨_, highLength, _, memoryLow, memoryHigh, _, rateFloor, rateLow, rateHigh, rateTop, window⟩ :=
    class_window hr has cLength
  obtain ⟨stackWindow, pushLength, -⟩ := range_layout_window hr
  obtain ⟨-, stackFits⟩ := class_stack hr has fixed fits
  obtain ⟨mem, counts, rate, rfl, nc⟩ := size_fields _ len
  obtain ⟨atMemory, atRate, atCounts⟩ := announced_parts mem rate counts nc
  have memB : ValBound mem s := ha mem (by simp)
  have rateB : ValBound rate s := ha rate (by simp)
  unfold sizesOf
  rw [atMemory, atRate, atCounts]
  refine (announcedSize_records hs memoryLow memoryHigh memB (cells mem (by simp))).bind
    fun memory s₁ hs₁ ss₁ memoryS => ?_
  refine (announcedSize_records hs₁ rateLow rateHigh (valBound_grow rateB ss₁) (cells rate (by simp))).bind
    fun rateHot s₂ hs₂ ss₂ rateS => ?_
  refine (records_mapM_forall₂ _ (fun t o u => Sized u r.low.tableLogHeights[t]! r.high.tableLogHeights[t]!
      c.tableLogHeights[t]! o) (fun h hs ht g => h.grow hs ht g) _ hs₂
    fun t ht u hu _ => oneHot_new_records hu (window t (List.mem_range.mp ht)).2.1
      (window t (List.mem_range.mp ht)).2.2.1).bind fun heights s₃ hs₃ ss₃ hh => ?_
  obtain ⟨heightsLength, heightAt⟩ : heights.length = tables.length ∧ ∀ i (hi : i < heights.length),
      Sized s₃ r.low.tableLogHeights[i]! r.high.tableLogHeights[i]! c.tableLogHeights[i]! heights[i] := by
    obtain ⟨len', each⟩ := List.forall₂_iff_get.mp hh
    simp only [List.length_range] at len'
    refine ⟨len'.symm, fun i hi => ?_⟩
    have := each i (by simp; omega) hi
    simpa only [List.get_eq_getElem, List.getElem_range] using this
  have heightFacts : ∀ o ∈ heights, OneHotBound o s₃ ∧ SizeFits s₃ o ∧ o.high ≤ 30 := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have w := window i (by omega)
    obtain ⟨fit, high⟩ := (heightAt i hi).fits w.2.1 w.2.2.1
    exact ⟨(heightAt i hi).2.2.2.1, fit, high ▸ w.2.2.2⟩
  have heightValues : heights.map (·.value) = c.tableLogHeights :=
    List.ext_getElem (by rw [List.length_map, heightsLength, cLength]) fun i h₁ h₂ => by
      rw [List.getElem_map, (heightAt i (by simpa using h₁)).2.1, getElem!_pos c.tableLogHeights i h₂]
  have grown : s.values.size ≤ s₃.values.size := ss₁.trans (ss₂.trans ss₃)
  refine (records_mapM_forall₂ _ (fun _ row u => ListBound row u) (fun h _ _ g => listBound_grow h g) _ hs₃
    fun x hx u hu su => ?_).bind fun rows s₄ hs₄ ss₄ hrows => ?_
  · obtain ⟨count, height, floor⟩ := x
    obtain ⟨hc, hz⟩ := List.of_mem_zip hx
    obtain ⟨hheight, -⟩ := List.of_mem_zip hz
    obtain ⟨hb, ⟨nonempty, -, -, sep⟩, small⟩ := heightFacts height hheight
    have cellsOf : height.entries.length = 1 ∨ ∀ e ∈ height.entries, e.cells.isSome := by
      refine sep.imp_right fun ⟨celled, _⟩ e he => ?_
      obtain ⟨x, hx, -⟩ := celled e he
      simp [hx]
    exact (rowCountU_records hu (valBound_grow (ha count (by simp [hc])) (grown.trans su))
      (cells count (by simp [hc])) (hb.grow su) nonempty cellsOf floor (by omega)).imp fun _ _ _ _ h => h.1
  simp only [counts_form, bind_assoc, pure_bind]
  have memoryAt : Sized s₄ r.low.logMemory r.high.logMemory c.logMemory memory :=
    Sized.grow memoryS hs₁ hs₄ (ss₂.trans (ss₃.trans ss₄))
  have rateAt : Sized s₄ r.low.logInvRate r.high.logInvRate c.logInvRate rateHot :=
    Sized.grow rateS hs₂ hs₄ (ss₃.trans ss₄)
  obtain ⟨memoryFits, -⟩ := memoryAt.fits memoryLow memoryHigh
  obtain ⟨⟨rateFull, -, -, -⟩, rateHigh'⟩ := rateAt.fits rateLow rateHigh
  refine (stacking_records hs₄ stackWindow pushLength (range_layout_pull hr) memoryAt.2.2.2.1
    (fun o ho => (heightFacts o ho).1.grow ss₄) (by omega) memoryFits
    (fun o ho => (heightFacts o ho).2.1.grow hs₃ hs₄ ss₄) (by rw [memoryAt.2.1, heightValues]; exact stackFits)).bind
    fun st s₅ hs₅ ss₅ ⟨stBound, stackLow, stackHigh, stackFull⟩ => ?_
  refine (ladderOf_replay hs₅ stBound.1 (rateAt.2.2.2.1.grow ss₅) stBound.2.1 ⟨stackFull, rateFull⟩
    fun k kLow kHigh ρ ρLow ρHigh => ladder_admissible ⟨by omega, by omega, ?_, ?_⟩).records.bind
    fun ladder s₆ hs₆ ss₆ ladderBound => Records.pure hs₆ ⟨⟨memoryAt.2.2.2.1.grow (ss₅.trans ss₆),
      fun o ho => (heightFacts o ho).1.grow (ss₄.trans (ss₅.trans ss₆)), rateAt.2.2.2.1.grow (ss₅.trans ss₆),
      stBound.grow ss₆⟩, ladderBound, fun row hrow => ?_⟩
  · have := rateAt.1
    omega
  · omega
  · obtain ⟨x, -, hx⟩ := forall₂_mem hrows hrow
    exact listBound_grow hx (ss₅.trans ss₆)

/-- The size gadget of the universal circuit records from an allocated builder and a ready transcript, for any hints.
The counts and the ladder are bounded, and so are the bits of the row counts. -/
theorem readAnnouncedU_records {code : List K} {r : Range} {l : Layout} (hr : r.layout code = some l) {s : Builder}
    {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    RecordingStage s t (Universal.readAnnounced l r) (fun (counts, rows) b =>
      CountsBound counts b ∧ LadderOfBound counts.ladder b ∧ ∀ row ∈ rows, ListBound row b) := by
  rw [readAnnouncedU_form, layout_bytecode hr]
  refine (((nextScalars_stage hs ht (2 + tables.length)).recording.withRun fun _ _ _ run =>
      (nextScalars_length _).run run).withRun fun _ _ _ run =>
      (WalkReturns.mapList _ fun _ _ => nextScalar_wire).run run).bind
    fun announced u b hb sb hu ⟨⟨ha, len⟩, cells⟩ => ?_
  refine (chooseClass_records hb hu r announced code).bind fun c u' b' hb' sb' hu' hc => ?_
  exact Records.stage hu' (sizesOf_records hr hb' hc (fun x hx => valBound_grow (ha x hx) sb') len
    fun v hv => (cells v hv).1)

end VerifierCircuit.Proof
