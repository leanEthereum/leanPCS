module

public import VerifierCircuit.Proof.SizesUAnnouncedHintsWalk
import VerifierCircuit.Proof.FinishUReadyChecked

/-! # The facts of a front recording of a range for WHIR

Each front recording of the range of a capacity has the facts that the honest WHIR on the pool takes besides the
readings at its entry (`recordedFrontU_facts`). Each run of the walk keeps the reads flag and the units inside the
front words, and ends with no pending sponge value. The ladder of each front recording reads as a class of its configs
at the hints (`recordedFrontU_hintsRead`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)
open Security.Pi1 (Input)

/-- The facts of a front recording that the honest WHIR on the pool takes besides the readings at its entry (the twin
of `FrontFacts`, in the form of `LevelsAndLastForward`). The values of the one-hots that the reader of the paths reads
are those that the hints read. The units of the walk end inside its front words. -/
structure FrontFactsU (f : FrontTraceU) : Prop where
  allocated : Allocated f.builder
  ready : Ready f.transcript f.builder
  empty : f.transcript.sponge.pending = []
  reads : f.transcript.reads = true
  zero : f.builder.constants[(0 : UInt64)]? = some 0
  target : ValBound f.result.opening.target f.builder
  root : Bounded f.result.opening.root f.builder
  cells : LadderCells f.result.opening.ladder f.builder
  shape : LadderShape f.result.opening.ladder
  active : ∀ slot ∈ f.result.opening.ladder.levels, slot.active ≠ .constant 0
  inK : ∀ slot ∈ f.result.opening.ladder.levels, LeafClaims.InK slot.active ∧
    ∀ x ∈ slot.height.entries, LeafClaims.InK x
  heights : ∀ slot ∈ f.result.opening.ladder.levels, slot.height.value ≤ 64
  lanesFit : ∀ top, f.result.opening.ladder.top = some top → f.result.opening.ladder.lanes.high ≤ 2 ^ top.folds[0]!
  lanesPositive : 0 < f.result.opening.ladder.lanes.high
  basis : ∀ q pt, Allocated q → f.builder.values.size ≤ q.values.size → ListBound pt q →
    pt.length = f.result.opening.ladder.stack.high → q.constants[(0 : UInt64)]? = some 0 →
    Replay q (f.result.opening.basis pt) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0)
  lanesValue : ∀ lanes, OneHotReads (hints f.builder) f.result.opening.ladder.lanes lanes →
    f.result.opening.ladder.lanes.value = lanes
  heightValues : ∀ c, LadderReads (hints f.builder) f.result.opening.ladder c → ∀ i slot,
    f.result.opening.ladder.levels[i]? = some slot → i < c.folds.length → slot.height.value = classHeight c i
  unitsWithin : ∀ x ∈ f.transcript.units.toList, x.2.1 ≤ f.transcript.front.size

/-- A one-hot reads at most one value. -/
private theorem OneHotReads.unique {w : Word → UInt64} {o : OneHot} {v v' : Nat} (h : OneHotReads w o v)
    (h' : OneHotReads w o v') : v = v' := by
  obtain ⟨low, high, entries⟩ := h
  obtain ⟨low', -, entries'⟩ := h'
  have entry := congrArg (·[v - o.low]?) (entries.symm.trans entries')
  simp only [indicator, List.getElem?_map, List.getElem?_range (show v - o.low < o.entries.length by omega)] at entry
  by_contra ne
  simp [show v - o.low ≠ v' - o.low by omega] at entry

/-- The reads flag is `reads` and each unit ends inside the front words. -/
private def ReadsWithin (reads : Bool) (t : Transcript) : Prop :=
  t.reads = reads ∧ ∀ x ∈ t.units.toList, x.2.1 ≤ t.front.size

/-- The walks that keep the reads flag and the units inside the front words. -/
@[instance_reducible] private def readsActions : PortActions Walk where
  keeps f := ∀ reads, WalkPost (fun _ => ReadsWithin reads) (fun _ => ReadsWithin reads) f
  pure _ _ := by constructor; rintro _ _ _ _ _ h ⟨⟩; exact h
  bind hf hg reads := WalkPost.bind (hf reads) fun a => hg a reads

private theorem readsWithin_keeps {α : Type} {f : Walk α} (h : KeepsUnits f) (reads : Bool) :
    WalkPost (fun _ => ReadsWithin reads) (fun _ => ReadsWithin reads) f := by
  constructor
  intro s b t u a ⟨hr, hu⟩ run
  obtain ⟨units, same, front⟩ := h.run run
  have size : t.front.size ≤ u.front.size := by simpa using front.length_le
  exact ⟨same.trans hr, fun x hx => (hu x (units ▸ hx)).trans size⟩

private theorem readsWithin_push {t : Transcript} {reads : Bool} (h : ReadsWithin reads t) (a : Nat) (sel : Val) :
    ReadsWithin reads { t with units := t.units.push (a, t.front.size, sel) } := by
  refine ⟨h.1, fun x hx => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.2 x hx
  · exact le_rfl

/-- A switched step keeps the reads flag, since `readIf` puts it back, and its unit ends at the front words. -/
private theorem readsWithin_switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : ∀ reads, WalkPost (fun _ => ReadsWithin reads) (fun _ => ReadsWithin reads) step) (reads : Bool) :
    WalkPost (fun _ => ReadsWithin reads) (fun _ => ReadsWithin reads) (Transcript.switched sel keep step) := by
  constructor
  intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact (h reads).run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run one zero run
  rw [readIf_run] at hr
  obtain ⟨⟨⟨y', v'⟩, c'⟩, hstep, e⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  have within : ReadsWithin reads v' := by
    split at hstep
    · exact (h reads).run hq hstep
    · obtain ⟨⟨⟨z, w⟩, c''⟩, hz, e⟩ := Option.map_eq_some_iff.mp hstep
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact ⟨hq.1, ((h false).run (t := { tr with cursor := { proof := [] }, reads := false }) ⟨rfl, hq.2⟩ hz).2⟩
  exact readsWithin_push within _ sel

private instance readsRules : TranscriptRulesU growthInvariant readsActions where
  liftBuild _ := fun _ => WalkPost.liftBuild fun h _ => h
  scalar := readsWithin_keeps KeepsUnits.nextScalar
  digest := readsWithin_keeps KeepsUnits.nextDigest
  sample := readsWithin_keeps KeepsUnits.sample
  grind n := readsWithin_keeps (KeepsUnits.grindCheck n)
  fail := fun _ => ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  guardWalk p _ := fun _ => post_guard _ p
  switched sel keep := fun _ h _ => readsWithin_switched sel keep h
  nextScalarOr padding := readsWithin_keeps (KeepsUnits.nextScalarOr padding)
  reject := fun _ => ⟨fun hq run => by cases run; exact hq⟩

/-- Each run of the walk of a range keeps the reads flag and the units inside the front words. -/
private theorem walkU_readsWithin {l : Layout} {r : Universal.Range} {input : Digest} {s b : Builder}
    {t u : Transcript} {res : Universal.WalkResult}
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) (h : ReadsWithin true t) :
    ReadsWithin true u :=
  ((walkU_effect (act := readsActions) l r input : ∀ reads, WalkPost (fun _ => ReadsWithin reads)
    (fun _ => ReadsWithin reads) _) true).run h run

/-- The exposure of the limbs of a value keeps the sponge. -/
private theorem exposeSponge (v : Val) (P : Spec.VerifierCircuit.Sponge → Prop) : SpongeRuns (do
    let limbs ← (liftM v.limbs : Walk Ext)
    for w in limbs do (liftM (Word.expose w) : Walk Unit)
    return limbs) P P := by
  refine (SpongeRuns.lift _ _).bind fun e => ?_
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do liftM (Word.expose i); pure (.yield ())
  change SpongeRuns (do let _ ← forIn e.toArray PUnit.unit step; pure e) P P
  rw [← Array.forIn_toList]
  exact (SpongeRuns.forIn (fun _ _ => (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _) _ _).bind
    fun _ => SpongeRuns.pure _ _

/-- The ring switch ends with a sample, so its sponge retains no challenge. -/
private theorem ringSwitch_ground (pt xs : List Val) (height : OneHot) :
    SpongeRuns (Universal.ringSwitch pt xs height) (fun _ => True) (·.ground = none) := by
  unfold Universal.ringSwitch Transcript.samples
  rw [show (16 : Nat) = 15 + 1 from rfl, List.range_succ_eq_map, List.mapM_cons]
  refine ((sample_grounds.bind fun _ => (SpongeRuns.mapM (fun _ =>
    sample_grounds.imp (fun _ _ => trivial) fun _ h => h) _).bind fun _ => SpongeRuns.pure _ _)).bind fun _ => ?_
  repeat first | exact SpongeRuns.pure _ _ | refine (SpongeRuns.lift _ _).bind fun _ => ?_

/-- Each run of the walk of a range ends with a sample and build steps, so with no pending sponge value and no retained
challenge. -/
private theorem walkU_clear (l : Layout) (r : Universal.Range) (input : Digest) :
    SpongeRuns (Universal.walk l r input) (fun _ => True) Clear := by
  unfold Universal.walk
  repeat first
    | with_reducible refine SpongeRuns.bind (ringSwitch_ground _ _ _) fun _ => ?_
    | refine SpongeRuns.bind (SpongeRuns.any _ fun _ => True) fun _ => ?_
    | split
  case h_2 => exact ⟨fun run _ => by simp [Option.failure_eq_none] at run⟩
  repeat first
    | exact SpongeRuns.pure _ _
    | with_reducible refine SpongeRuns.bind sample_pending fun _ => ?_
    | with_reducible refine SpongeRuns.bind (SpongeRuns.lift _ _) fun _ => ?_
    | with_reducible refine SpongeRuns.bind (SpongeRuns.guard _ _) fun _ => ?_
    | with_reducible refine SpongeRuns.bind (exposeSponge _ _) fun _ => ?_
    | refine SpongeRuns.bind (SpongeRuns.mapM (fun _ => exposeSponge _ _) _) fun _ => ?_

section
attribute [local instance] growthInvariant

/-- The seed of a front recording caches the constant zero, and the walk keeps it and the allocation. -/
private theorem front_growth {l : Layout} {r : Universal.Range} {i : Input} {ws : Digest} {a₀ a b : Builder}
    {u : Bytes} {iv : Digest256} {t v : Transcript} {res : Universal.WalkResult}
    (pub : (publicWords i).run {} = some (ws, a₀)) (seed : (Transcript.new u iv ws).run a₀ = some (t, a))
    (walk : ((Universal.walk l r ws).run t).run a = some ((res, v), b)) :
    a.constants[(0 : UInt64)]? = some 0 ∧ b.constants[(0 : UInt64)]? = some 0 ∧ Allocated b := by
  have seedGrowth : RecordingGrowth {} a := growthInvariant.trans ((show KeepsPorts _ from public_growth i).eq pub)
    ((show KeepsPorts _ from seed_growth u iv ws).eq seed)
  have seedZero := seedGrowth.pin 0 0 rfl
  exact ⟨seedZero, ((walkU_growth l r ws t).eq walk).pin 0 0 seedZero,
    walkU_allocated walk (seedGrowth.forest initial_forest)⟩

end

/-- Each front recording of the range of a capacity has the facts that the honest WHIR takes. -/
theorem recordedFrontU_facts {code : List K} {cap : Nat} {r : Universal.Range}
    {l : Layout} (hc : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input}
    {u : Bytes} {f : FrontTraceU} (front : recordedFrontU l r code i u f) : FrontFactsU f := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws, a₀⟩, pubRun, run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t, a⟩, seedRun, walkRun⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨alloc, ready, bounded, -, -⟩ := initial_prefix pubRun seedRun rfl
  have seedReads : ReadsWithin true t := by
    change ((Sponge.new _ ws).run a₀).bind _ = _ at seedRun
    obtain ⟨⟨sp, d⟩, -, finish⟩ := Option.bind_eq_some_iff.mp seedRun
    cases finish
    exact ⟨rfl, fun x hx => by simp at hx⟩
  obtain ⟨seedZero, zero, frontAlloc⟩ := front_growth pubRun seedRun walkRun
  have seedReady := recorded_seed_ready pubRun seedRun
  obtain ⟨-, -, sponge, root, cells, target, -⟩ :=
    (walkU_ready l r a t bounded (keccakRunsU_of_layout hr)).run seedReady.1 seedReady.2 walkRun
  obtain ⟨empty, ground⟩ := (walkU_clear l r ws).run walkRun trivial
  obtain ⟨counts, rows, t₁, a₁, sizesRun, ladderEq⟩ := walk_ladder walkRun
  obtain ⟨-, -, -, -, ⟨-, shape⟩, -⟩ := readAnnouncedU_stock ladderOf_ladderChecked hr alloc ready sizesRun
  rw [← ladderEq] at shape
  have facts := readAnnouncedU_facts hc hr sizesRun seedZero
  obtain ⟨lanesReads, heightReads⟩ := walkU_hintValues hc hr alloc ready seedZero bounded walkRun
  have kept := walkU_readsWithin walkRun seedReads
  refine ⟨frontAlloc, ⟨sponge, ground⟩, empty, kept.1, zero, target, root, cells, shape, ?_, ?_,
    fun slot mem => ?_, fun top htop => ?_, ?_, fun q pt hq size hpt len zeroQ => ?_,
    fun lanes h => lanesReads.unique h, fun c reads i slot hslot hi => ?_, kept.2⟩
  · rw [ladderEq]
    exact readAnnouncedU_levelsActive hr alloc ready sizesRun ((readAnnouncedU_constantStack l r).run sizesRun)
  · rw [ladderEq]; exact facts.inK
  · have := (heightReads slot mem).2.1
    have := shape.heights slot mem
    omega
  · rw [shape.top_fold htop, ladderEq]; exact facts.lanesHigh
  · rw [ladderEq]; exact facts.lanesPositive
  · obtain ⟨v, d, basisRun, hd, e, hv⟩ :=
      walkU_basis_replay hc hr alloc ready seedZero bounded walkRun q pt hq size hpt len
    exact ⟨v, d, basisRun, hd, e, hv,
      KeepsPorts.eq (inv := zeroCached) (walkU_basis_ports (inv := zeroCached) walkRun pt) basisRun zeroQ⟩
  · exact (heightReads slot (List.mem_of_getElem? hslot)).unique ((reads.levels i slot hslot).height hi)

/-- The ladder of each front recording of the range of a capacity reads as a class of its configs at the hints. -/
theorem recordedFrontU_hintsRead {code : List K} {cap : Nat} {r : Universal.Range} {l : Layout}
    (hc : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} (front : recordedFrontU l r code i u f) : ∃ c, HintsRead f.result.opening.ladder f.builder c := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws, a₀⟩, pubRun, run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t, a⟩, seedRun, walkRun⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨alloc, ready, bounded, -, -⟩ := initial_prefix pubRun seedRun rfl
  exact walkU_hintsRead hc hr alloc ready (front_growth pubRun seedRun walkRun).1 bounded walkRun

end VerifierCircuit.Proof
