module

public import VerifierCircuit.Proof.WhirOpeningUPool
public import VerifierCircuit.Proof.WhirLevelUFacts
public import VerifierCircuit.Proof.FinishWhirUGrind
public import VerifierCircuit.Proof.BusTableURecords
public import VerifierCircuit.Proof.RingSwitchUWeightReplay
public import VerifierCircuit.Proof.ComposePinsUWalk
public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishPoolAddresses
public import VerifierCircuit.Proof.ComposePinsWhirURows
public import VerifierCircuit.Proof.AsmUWalkRecordsSteps
public import VerifierCircuit.Proof.AsmUCheckedBasis
public import VerifierCircuit.Proof.WhirLevelURecordsOpen
public import VerifierCircuit.Proof.SizesUAnnouncedClaimsStack
public import VerifierCircuit.Proof.SizesUAnnouncedPlace


/-! # The records of the universal circuit and the sizes of a capacity

The range and the layout of an admitted capacity and their size facts, and the recording of the walk of the range for
any input and proof hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input)

/-- The open facts that the records of the universal circuit take. -/
structure PendingRecords : Prop where
  /-- The cells of the selectors of the units have compact addresses. -/
  unitAddresses : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ x ∈ o.transcript.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, j < o.builder.parent.size ∧ Addressable o.builder j
  /-- The height entries after entry 0 of each level of the ladder that are two-use product outputs have
  compact addresses. -/
  heightProducts : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ slot ∈ f.result.opening.ladder.levels, ∀ x ∈ slot.height.entries.drop 1, ∀ c ∈ x.cells, ∀ j ∈ c.toList,
      twoUseProduct o.builder j → Addressable o.builder j
  /-- The entries after entry 0 of the row one-hot of each opening of the closed pool have compact addresses. -/
  rowAddresses : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ x ∈ o.pool.openings, ∀ v ∈ x.rowWords.entries.drop 1, ∀ c ∈ v.cells, ∀ j ∈ c.toList,
      j < o.builder.parent.size ∧ Addressable o.builder j

/-- The facts of the opening of each run of the walk that the records of WHIR on the pool take. -/
def OpeningRecordable (opening : Universal.Opening) (b : Builder) : Prop :=
  ValBound opening.target b ∧ Bounded opening.root b ∧ LadderCells opening.ladder b ∧
    LadderShape opening.ladder ∧ opening.ladder.levels ≠ [] ∧
    (0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ LeanVM.Parameters.Whir.initialFold ∧
      opening.ladder.lanes.value ≤ 2 ^ LeanVM.Parameters.Whir.initialFold) ∧
    (∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0) ∧
    (∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x) ∧
    (opening.ladder.stack.low ≤ opening.ladder.stack.value ∧
      opening.ladder.stack.value ≤ opening.ladder.stack.high) ∧
    (opening.ladder.rate.low ≤ opening.ladder.rate.value ∧ opening.ladder.rate.value ≤ opening.ladder.rate.high) ∧
    ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → Replay q (opening.basis pt) ValBound

/-- The walk of the range of a capacity records from each allocated state with a ready transcript, for any hints,
and ends with no pending sponge value and an opening that WHIR on the pool can record. -/
theorem walkU_recordingStage {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
    {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {ws : Digest} (hw : Bounded ws s) :
    RecordingRun s t (Universal.walk l r ws) (fun res u b =>
      u.sponge.pending = [] ∧ OpeningRecordable res.opening b) := by
  have runs := keccakRunsU_of_layout hr
  have floor : 0 < r.low.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! :=
    lt_of_lt_of_le (by decide) ((range_window hr).2.2.2.2 LeanVM.Protocol.Verifier.opKeccak (by decide)).1
  unfold Universal.walk
  refine RecordingRun.bind (readAnnouncedU_records hr hs ht) ?_
  rintro ⟨counts, rows⟩ u₁ b₁ run₁ hb₁ z₁ hu₁ ⟨hcounts, -, hrows⟩
  have facts := (readAnnouncedU_runFacts hc hr).run run₁
  have rfacts := readAnnouncedU_facts hc hr run₁ zero
  have keccakFits := (readAnnouncedU_keccakFits hc hr).run run₁
  have sizes := (readAnnouncedU_claimSizes hc hr).run run₁
  have heightsOf := (readAnnouncedU_heights l r).run run₁
  obtain ⟨cells, shape, nonempty, lanes, active, inK, stackHint, rateHint⟩ :=
    readAnnouncedU_recordable hr hs ht run₁ rfacts.lanesPositive
      (readAnnouncedU_levelsActive hr hs ht run₁ ((readAnnouncedU_constantStack l r).run run₁)) rfacts.inK
      ((readAnnouncedU_stackHint l r).run run₁)
  obtain ⟨newFits, entries, pushFramework, countFramework⟩ := readAnnouncedU_placeFacts hc hr hs ht run₁
  dsimp only at facts keccakFits sizes heightsOf ⊢
  have stackHigh : counts.ladder.stack.high = counts.stacking.stack.high := by rw [facts.ladder.1]
  refine RecordingRun.lift (placements_records hb₁ counts.stacking l hcounts.2.2.2 newFits)
    fun placements b₂ hb₂ z₂ ⟨hP, placeShape⟩ => ?_
  obtain ⟨selectorsFit, basisFits⟩ := placements_fit placeShape entries pushFramework countFramework
  refine RecordingRun.bind (frontDigest_stage hb₂ (hu₁.grow z₂)).recording fun root u₃ b₃ _ hb₃ z₃ hu₃ hroot => ?_
  refine RecordingRun.bind (readOodU_point hb₃ hu₃ counts.stacking.stack
    (hcounts.2.2.2.1.grow (by omega)) facts.stackLow facts.stackEntries) ?_
  rintro ⟨oodWeight, oodValue⟩ u₄ b₄ - hb₄ z₄ hu₄ ⟨z, hood, hz, zLength, hov⟩
  dsimp only at hood hov
  subst hood
  refine RecordingRun.bind (verifyBusBalanceU_records hb₄ hu₄ l counts placements rows
    (selectorRecords _) ⟨hP.grow (by omega), selectorsFit⟩ (hcounts.2.2.2.2.2.1.grow (by omega))
    facts.depthEntries (hcounts.1.grow (by omega)) (fun o m => (hcounts.2.1 o m).grow (by omega)) facts.heights
    (fun row m => listBound_grow (hrows row m) (by omega)) facts.rowLengths) ?_
  rintro bus u₅ b₅ run₅ hb₅ z₅ hu₅ ⟨hbus, forms, totals⟩
  have busCount := (verifyBusBalanceU_count l counts placements rows _).run run₅
  have busPoints := (verifyBusBalanceU_claimPoints l counts placements rows _ sizes.1).run run₅
  refine RecordingRun.sample hb₅ hu₅ fun xc u₆ b₆ hb₆ z₆ hu₆ empty₆ hxc => ?_
  refine RecordingRun.lift ((powers_replay hb₆ xc hxc _).withReturns (powers_returns _ _)).records
    fun xi b₇ hb₇ z₇ ⟨hxi, xiLength⟩ => ?_
  simp only [List.splitAt_eq]
  have hcp (n : Nat) : ListBound (xi.take n) b₇ := fun v m => hxi v (List.mem_of_mem_take m)
  have hfp (n : Nat) : ListBound (xi.drop n) b₇ := fun v m => hxi v (List.mem_of_mem_drop m)
  have fpLength : (xi.drop (LeanVM.Protocol.Verifier.tables.map (·.nConstraints)).sum).length = 3 := by
    simp [xiLength]
  refine RecordingRun.lift (dot_replay hb₇ _ _ (hfp _) (listBound_grow hbus.totals (by omega))
    (by rw [fpLength, totals])).records fun target b₈ hb₈ z₈ htarget => ?_
  have positive := heightsOf.positive (t := LeanVM.Protocol.Verifier.opKeccak) (by decide) floor
  refine RecordingRun.bind (tableSumcheckU_records hb₈ (hu₆.grow (by omega)) empty₆ counts bus.forms _ bus.point
    target facts.count positive (fun o m x hx => valBound_grow (hcounts.2.1 o m x hx) (by omega))
    (hbus.forms.grow (by omega)) (listBound_grow hbus.point (by omega))
    (listBound_grow (hfp _) z₈) htarget (by rw [fpLength]; exact forms)) ?_
  rintro ev u₉ b₉ run₉ hb₉ z₉ hu₉ hev
  have widths := (tableSumcheckU_widths counts bus.forms _ bus.point target facts.count).run run₉
  have keccakPoint := (runs.points counts bus.forms _ _ bus.point target).run run₉
  have tablePoints := (tableSumcheckU_pointLengths counts bus.forms _ bus.point target).run run₉
  refine RecordingRun.sample hb₉ hu₉ fun c u₁₀ b₁₀ hb₁₀ z₁₀ hu₁₀ _ hcv => ?_
  have words (k : Nat) (hk : k < 4) : ValBound (ws.map Val.ofWord)[k] b₁₀ := by
    rw [Vector.getElem_map]
    exact valBound_ofWord (Nat.lt_of_lt_of_le (hw _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hk))) (by omega))
  let before := bus.claims ++ tableColumns ev
  let pt := c :: List.replicate ((l.placement LeanVM.Protocol.Verifier.memory0).variableCount - 1) (Val.constant 0)
  have beforeBound : ColumnsBound before b₁₀ := fun x m => (List.mem_append.mp m).elim
    (fun m => ⟨listBound_grow (hbus.claims x m).1 (by omega), valBound_grow (hbus.claims x m).2 (by omega)⟩)
    (fun m => (tableColumns_bound ev (hev.grow (by omega)) x m))
  refine RecordingRun.bind (RecordingStage.loop _ before _ (fun pre claims q => ColumnsBound claims q ∧
      claims.length = before.length + pre.length ∧ ∀ x ∈ claims, x ∈ before ∨ x.point = pt) hb₁₀ hu₁₀
    ⟨beforeBound, rfl, fun x m => .inl m⟩ ?_) ?_
  · rintro pre ⟨⟨a, a'⟩, col⟩ rest claims q u hxs hq zq hu ⟨hclaims, claimsLength, claimsFrom⟩
    have pair := List.fst_mem_of_mem_zipIdx (hxs ▸ List.mem_append_right pre List.mem_cons_self)
    have ha : ValBound a q ∧ ValBound a' q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨valBound_grow (words 0 (by decide)) zq, valBound_grow (words 2 (by decide)) zq⟩
      · exact ⟨valBound_grow (words 1 (by decide)) zq, valBound_grow (words 3 (by decide)) zq⟩
      · exact ⟨constant_bound _ _, constant_bound _ _⟩
    refine RecordingStage.lift hu (multilinearEval_replay hq [a, a'] [c] ?_ ?_ rfl)
      fun v d hd qd hud hv => (Stage.pure hd hud ⟨_, rfl, ?_, ?_, ?_⟩).recording
    · intro y my
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      exacts [ha.1, ha.2]
    · intro y my
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      exact my ▸ valBound_grow hcv (by omega)
    · intro x mx
      rcases List.mem_append.mp mx with mx | mx
      · exact ⟨listBound_grow (hclaims x mx).1 qd, valBound_grow (hclaims x mx).2 qd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mx
        subst mx
        refine ⟨fun y my => ?_, hv⟩
        simp only [List.mem_cons, List.mem_replicate] at my
        rcases my with rfl | ⟨-, rfl⟩
        · exact valBound_grow hcv (by omega)
        · exact constant_bound _ _
    · simp [claimsLength, Nat.add_assoc]
    · intro x mx
      rcases List.mem_append.mp mx with mx | mx
      · exact claimsFrom x mx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mx
        exact .inr (by rw [mx])
  rintro claims u₁₁ b₁₁ - hb₁₁ z₁₁ hu₁₁ ⟨hclaims, claimsLength, claimsFrom⟩
  have evLength : ev.length = LeanVM.Protocol.Verifier.tableWidths.length := by simpa using congrArg List.length widths
  have keccakIndex : LeanVM.Protocol.Verifier.opKeccak < ev.length := by rw [evLength]; decide
  have vsLength : (ev[LeanVM.Protocol.Verifier.opKeccak]!).2.length = LeanVM.Protocol.Verifier.keccakColumns.length :=
      by
    have h := congrArg (·[LeanVM.Protocol.Verifier.opKeccak]?) widths
    simp only [LeanVM.Protocol.Verifier.tableWidths, List.getElem?_map, List.getElem?_eq_getElem keccakIndex,
      List.getElem?_eq_getElem (show LeanVM.Protocol.Verifier.opKeccak < LeanVM.Protocol.Verifier.tables.length by
                                 decide),
      Option.map_some, Option.some.injEq] at h
    rw [getElem!_pos ev _ keccakIndex, h]
    rfl
  obtain ⟨hpt, hvs⟩ := RowsBound.index (hev.grow (by omega) : RowsBound ev b₁₁) LeanVM.Protocol.Verifier.opKeccak
  refine RecordingRun.bind (keccakClaims_stage hb₁₁ hu₁₁ _ _
    (fun v m => hvs v (List.mem_of_mem_drop (List.mem_of_mem_take m)))
    (fun v m => hvs v (List.mem_of_mem_drop (List.mem_of_mem_take m)))
    (keccakWords vsLength).1 (keccakWords vsLength).2).recording ?_
  rintro ⟨⟨out, ov⟩, ins, iv⟩ u₁₂ b₁₂ - hb₁₂ z₁₂ hu₁₂ ⟨hko, hkov, hki, hkiv, nko, nki⟩
  obtain ⟨height, hheight, heightHigh, heightEntries⟩ := facts.keccak
  have heightBound : ∀ x ∈ height.entries, ValBound x b₁₂ := fun x m =>
    valBound_grow (hcounts.2.1 height (List.mem_of_getElem? hheight) x m) (by omega)
  have long : height.high ≤ counts.ladder.stack.high := by
    have := keccakFits height (by rw [hheight]; rfl)
    rw [stackHigh]; omega
  split
  rotate_left
  · rename_i none
    rw [hheight] at none
    exact absurd rfl (none height)
  rename_i height' hheight'
  rw [hheight] at hheight'
  cases hheight'
  refine RecordingRun.bind (verifyKeccakU_records switchedRecords hb₁₂ hu₁₂ height _ _ out ov ins iv heightBound
    heightEntries (listBound_grow hpt (by omega)) hko hkov hki hkiv
    ((keccakPoint height (by rw [hheight]; rfl) heightEntries).trans heightHigh) nko (by rw [nki]) runs.four
    heightHigh) ?_
  rintro ⟨kpt, slices⟩ u₁₃ b₁₃ - hb₁₃ z₁₃ hu₁₃ ⟨hkpt, hslices, kptLength, -⟩
  dsimp only at kptLength
  refine RecordingRun.bind (ringSwitchU_weightStage (n := counts.ladder.stack.high) hb₁₃ hu₁₃ kpt slices height
    hkpt hslices (fun x m => valBound_grow (heightBound x m) (by omega)) (List.ne_nil_of_length_pos heightEntries)
    (by omega) long).recording ?_
  rintro ⟨target', weight⟩ u₁₄ b₁₄ - hb₁₄ z₁₄ hu₁₄ ⟨htarget', ring⟩
  refine exposeWalkAll_records hb₁₄ hu₁₄ bus.bytecodePoint (listBound_grow hbus.bytecodePoint (by omega))
    fun bytecodePoint b₁₅ hb₁₅ z₁₅ => ?_
  refine exposeWalk_records hb₁₅ bus.bytecodeValue (valBound_grow hbus.bytecodeValue (by omega))
    fun bytecodeValue b₁₆ hb₁₆ z₁₆ _ => ?_
  refine RecordingRun.guard (walkU_claims_count busCount widths (by simp [claimsLength, before])) ?_
  refine RecordingRun.sample hb₁₆ ((hu₁₄.grow z₁₅).grow z₁₆) fun sc u₁₇ b₁₇ hb₁₇ z₁₇ hu₁₇ empty₁₇ hsc => ?_
  let kept := claims.filter (fun x => placements.commits x.column)
  have keptBound : ∀ x ∈ kept, ListBound x.point b₁₇ ∧ ValBound x.value b₁₇ := fun x m =>
    ⟨listBound_grow (hclaims x (List.mem_filter.mp m).1).1 (by omega),
      valBound_grow (hclaims x (List.mem_filter.mp m).1).2 (by omega)⟩
  have hvalues : ListBound ([target'] ++ kept.map (·.value) ++ [oodValue]) b₁₇ := fun v m => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at m
    rcases m with (rfl | ⟨x, mx, rfl⟩) | rfl
    · exact valBound_grow htarget' (by omega)
    · exact (keptBound x mx).2
    · exact valBound_grow hov (by omega)
  refine RecordingRun.lift ((powers_replay hb₁₇ sc hsc _).withReturns (powers_returns _ _)).records
    fun scales b₁₈ hb₁₈ z₁₈ ⟨hscales, scalesLength⟩ => ?_
  refine RecordingRun.lift (dot_replay hb₁₈ _ _ hscales (listBound_grow hvalues z₁₈) scalesLength).records
    fun target b₁₉ hb₁₉ z₁₉ htarget₁₉ => ?_
  refine ⟨_, u₁₇, b₁₉, rfl, hb₁₉, le_rfl, hu₁₇.grow (by omega), empty₁₇, htarget₁₉, hroot.grow (by omega),
    cells.grow (by omega), shape, nonempty, lanes, active, inK, stackHint, rateHint, ?_⟩
  have short : ∀ x ∈ kept, x.point.length ≤ counts.ladder.stack.high := by
    obtain ⟨-, memory, bytecode, heights, one, memoryPoint⟩ := sizes
    intro x mx
    rw [stackHigh]
    rcases claimsFrom x (List.mem_filter.mp mx).1 with m | point
    · rcases List.mem_append.mp m with m | m
      · rcases busPoints x m with h | h <;> omega
      · obtain ⟨⟨base, pt', vs⟩, mz, mx'⟩ := List.mem_flatMap.mp m
        obtain ⟨⟨v, k⟩, -, rfl⟩ := List.mem_map.mp mx'
        obtain ⟨o, ho, h⟩ := tablePoints _ (List.of_mem_zip mz).2
        exact h.trans (heights o ho)
    · rw [point]
      simp only [pt, List.length_cons, List.length_replicate]
      omega
  intro q x hq zq hx len
  exact stackBasis_replay (s := b₁₉) (n := counts.ladder.stack.high) (hP.grow (by omega))
    (by rw [stackHigh]; exact basisFits) (fun q x hq zq hx len => ring q x hq (by omega) hx len)
    (listBound_grow hscales z₁₉) (by simp [scalesLength, kept]) (fun x m => listBound_grow (keptBound x m).1 (by omega))
    (fun x m => (List.mem_filter.mp m).2) short (listBound_grow hz (by omega)) (zLength.trans stackHigh.symm)
    q x hq zq hx len

/-- The public words and the transcript seed keep the pins separate, so the seed caches the constant zero. -/
private theorem seed_pinState {i : Input} {u : Bytes} {iv : Digest256} {ws : Digest} {b a : Builder}
    {t : Transcript} (pub : (publicWords i).run {} = some (ws, b))
    (seed : (Transcript.new u iv ws).run b = some (t, a)) :
    Pins.PinState a :=
  let p1 := (publicWords_pins i pub Pins.initial_pinState).state
  (Pins.Transcript.new_quiet _ _ _ seed p1.size).state p1

/-- The walk of the range of a capacity records for any input and proof hints. -/
theorem walkU_records {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) (i :
                                                                                                                    Input)
    (u : Bytes) : ∃ f, recordedFrontU l r code i u f := by
  obtain ⟨ws,b,t,a,pub,seed,sync,inputs,-⟩ := honest_front_start code i u
  obtain ⟨res,v,c,run,-⟩ :=
    walkU_recordingStage hc hr sync.allocated sync.ready (seed_pinState pub seed).zero inputs
  refine ⟨⟨res,v,c⟩,?_⟩
  change ((publicWords i).run {}).bind _ = _
  exact Option.bind_eq_some_iff.mpr ⟨_,pub,Option.bind_eq_some_iff.mpr ⟨_,seed,run⟩⟩

/-- A front recording of the range of a capacity ends allocated, with a ready transcript, no pending sponge value, the
constant zero and an opening that WHIR on the pool can record. -/
theorem recordedFrontU_state {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i :
                                                                                                                    Input}
    {u : Bytes} {f : FrontTraceU} (front : recordedFrontU l r code i u f) :
    Allocated f.builder ∧ Ready f.transcript f.builder ∧ f.transcript.sponge.pending = [] ∧
      f.builder.constants[(0 : UInt64)]? = some 0 ∧ OpeningRecordable f.result.opening f.builder := by
  have zero := (Pins.Front.recordedFrontU_pins hr front).1.zero
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pub,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seed,walk⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ws',b',t',a',pub',seed',sync,inputs,-⟩ := honest_front_start code i u
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pub'.symm.trans pub))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (seed'.symm.trans seed))
  obtain ⟨res,v,c,run',hc',-,hv,empty,recordable⟩ :=
    walkU_recordingStage hc hr sync.allocated sync.ready (seed_pinState pub seed).zero inputs
  have same := walk.symm.trans run'
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨hres,hv'⟩,hc''⟩ := same
  rw [hres, hv', hc'']
  exact ⟨hc',hv,empty,hc'' ▸ zero,recordable⟩

/-- The basis of each run of the walk of the range of a capacity runs at each later bounded point of the length of the
stack. -/
theorem walkU_basis_replay {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
    {s b : Builder} {t u : Transcript} {input : Digest} {res : Universal.WalkResult} (hs : Allocated s)
    (ht : Ready t s) (zero : s.constants[(0 : UInt64)]? = some 0) (hw : Bounded input s)
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q → pt.length = res.opening.ladder.stack.high →
      Replay q (res.opening.basis pt) ValBound := by
  obtain ⟨res', u', b', run', -, -, -, -, recordable⟩ := walkU_recordingStage hc hr hs ht zero hw
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans run'))
  exact recordable.2.2.2.2.2.2.2.2.2.2

end VerifierCircuit.Proof
