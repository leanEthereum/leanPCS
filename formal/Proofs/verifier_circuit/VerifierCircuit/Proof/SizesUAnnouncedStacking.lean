module

public import VerifierCircuit.Proof.SizesUAnnouncedFacts
import VerifierCircuit.Proof.SizesUStacking
import VerifierCircuit.Proof.SizesUBlocksBus
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption

/-! # The structural facts of the stacking of each run of the size gadget

Each run of `Stacking.new` has the structural facts of `StackingFacts` when the stack of the least one-hots fits
`2^l.stackLog` and each kappa of the largest one-hots is at most `l.stackLog`, from each builder
(`stacking_facts_run`). Each run of `Universal.readAnnounced` at the range of a capacity has these facts
(`readAnnouncedU_stackingFacts`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables)

attribute [local instance] lexOrd

/-- The blocks of a run of `Order.layOut` have as kappas a prefix of its kappas. -/
private theorem layOut_prefix (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) : r.1.map (·.kappa) <+: kappas := by
  have zipped : ∀ (ks : List Source) (ps : List Val) (is : List Nat),
      (((ks.zip ps).zip is).map fun ((kappa, power), index) => (⟨kappa, power, index⟩ : Block)).map (·.kappa) <+:
        ks := by
    intro ks
    induction ks with
    | nil => intro _ _; simp
    | cons k ks ih =>
      intro ps is
      cases ps <;> cases is
      all_goals simp only [List.zip_nil_left, List.zip_nil_right, List.zip_cons_cons, List.map_nil, List.map_cons,
        List.nil_prefix, List.cons_prefix_cons, true_and]
      exact ih _ _
  unfold Order.layOut at run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  generalize LeanVM.Protocol.Verifier.stackOffsets _ = offsets at run
  obtain ⟨indices, _⟩ := offsets
  dsimp only at run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  cases run
  exact zipped _ _ _

/-- A run of `next` over the columns hands each column with a source the next block, whose kappa is that source, when
the kappas of the blocks are a prefix of the sources. -/
private theorem next_kappas_prefix (sources : List (Option Source)) :
    ∀ (blocks : List Block) (columns : List (Option Block)) rest,
      (sources.mapM fun (source : Option Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block)).run blocks = some (columns, rest) →
      blocks.map (·.kappa) <+: sources.reduceOption →
      List.Forall₂ (fun source column => column.map (·.kappa) = source) sources columns := by
  induction sources with
  | nil =>
    intro blocks columns rest run _
    cases run
    exact .nil
  | cons source sources ih =>
    intro blocks columns rest run prefix_
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    cases source with
    | none =>
      cases first
      exact .cons rfl (ih _ _ _ others (by simpa [List.reduceOption] using prefix_))
    | some k =>
      cases blocks with
      | nil => simp [Option.mapM, StateT.run_failure, Option.failure_eq_none] at first
      | cons b bs =>
        cases first
        have e : (some k :: sources).reduceOption = k :: sources.reduceOption := rfl
        rw [e, List.map_cons, List.cons_prefix_cons] at prefix_
        exact .cons (by simp [prefix_.1]) (ih _ _ _ others prefix_.2)

/-- Each run of `Stacking.new` has the structural facts, when the stack of the least one-hots fits `2^l.stackLog` and
each kappa of the largest one-hots is at most `l.stackLog`. `l` is the layout of the range, with a stack log in the
window and the push blocks of the tables. -/
theorem stacking_facts_run {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (lowFits : stackTotal l.logBytecode memory.low (heights.map (·.low)) ≤ 2 ^ l.stackLog)
    (highWithin : ∀ source ∈ (columnKappaSources l.logBytecode).reduceOption,
      kappaValue memory.high (heights.map (·.high)) source ≤ l.stackLog)
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st, t)) :
    StackingFacts st l.logBytecode := by
  unfold Stacking.new at run
  dsimp only at run
  simp only [guard] at run
  split at run
  swap
  · simp [StateT.run_failure] at run
  simp only [StateT.run_bind, StateT.run_pure] at run
  obtain ⟨_, e, run⟩ := Option.bind_eq_some_iff.mp run
  cases e
  obtain ⟨⟨order, t1⟩, hOrder, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨⟨stackedBlocks, stackTotal', pushBlocks, busTotal, countBlocks⟩, order'⟩, t2⟩, hLay, run⟩ :=
    Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨r1, o1⟩, u1⟩, h1, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, h2, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, h3, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lanes, t4⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨depth, depthBits⟩, t5⟩, hDepth, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨byColumn, t6⟩, hBy, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨columns, t9⟩, hColumns, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 h2 h3 hStack hDepth hBy hColumns ⊢
  have floor : LeanVM.Parameters.Whir.minLogStack = 16 := rfl
  have top : LeanVM.Parameters.Whir.maxLogStack = 32 := rfl
  -- The order, the three layouts and the stack and depth one-hots.
  have shape := order_new_shape hOrder
  obtain ⟨sizes1, found1, low1, high1⟩ := layOut_totals _ h1
  obtain ⟨sizes2, found2, low2, -⟩ := layOut_totals _ h2
  have k1 := layOut_kappas _ h1
  have prefix1 := layOut_prefix _ h1
  have stackHigh := logSize_high hStack
  have depthHigh := logSize_high hDepth
  dsimp only at stackHigh depthHigh
  have kappas : o3.kappas = order.kappas := (layOut_kappas _ h3).trans ((layOut_kappas _ h2).trans k1)
  have bounds := fun source kappa (found : order.kappas[source]? = some kappa) =>
    kappaShape_bounds (shape source kappa found)
  -- The least totals of the stack and of the push side.
  have lowTotal : ∀ (sources : List Source) (sizes : List OneHot),
      List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) sources sizes →
      (sizes.map fun o => 2 ^ o.low).sum =
        (sources.map fun k => 2 ^ kappaValue memory.low (heights.map (·.low)) k).sum := fun sources sizes found =>
    congrArg List.sum (map_of_forall₂ (found.imp fun {k o} h => by
      obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [(bounds k kappa hk).1]))
  have stackLow : r1.2.low = stackTotal l.logBytecode memory.low (heights.map (·.low)) := by
    rw [low1, lowTotal _ _ found1, stackTotal]
  have pushLow : r2.2.low = pushTotal l.logBytecode memory.low (heights.map (·.low)) := by
    rw [low2, lowTotal _ _ (k1 ▸ found2), pushTotal, List.splitAt_eq, push]
  have pushSmall := pushTotal_lt l.logBytecode memory.low (heights.map (·.low))
  have pushLarge : 2 ^ 1 ≤ pushTotal l.logBytecode memory.low (heights.map (·.low)) := by
    rw [pushTotal_value]
    have := Nat.two_pow_pos memory.low
    have := Nat.two_pow_pos l.logBytecode
    omega
  have capped := (log2Ceil_le (min r1.2.high (2 ^ l.stackLog)) l.stackLog).mpr (Nat.min_le_right _ _)
  have cappedPush := (log2Ceil_le (min r2.2.high (2 ^ l.stackLog)) l.stackLog).mpr (Nat.min_le_right _ _)
  have stackLowLog := (log2Ceil_le _ _).mpr (stackLow ▸ lowFits)
  have pushLowLog := (log2Ceil_le _ _).mpr ((pushLow ▸ pushSmall).le.trans lowFits)
  have pushLowOne := le_log2Ceil (pushLow ▸ pushLarge)
  -- The columns of the stack and the blocks of each bus side.
  have kept := columns_kept (fun x hx => by
    obtain ⟨b, c⟩ := x
    cases b with
    | some b => rfl
    | none =>
      dsimp only at hx ⊢
      rw [hx]
      rfl) _ hColumns
  obtain ⟨⟨blocks, rest⟩, hrun, e⟩ := Option.map_eq_some_iff.mp (liftM_run hBy)
  cases e
  have next := next_kappas_prefix _ _ _ _ hrun prefix1
  refine ⟨?_, ?_, ?_, fun source kappa found => ?_, fun c b hc slot => ?_⟩
  · dsimp only
    constructor <;> omega
  · dsimp only
    constructor <;> omega
  · have sources : (columnKappaSources l.logBytecode).length ≤ 2 ^ 8 := by
      simp only [columnKappaSources, List.length_map, List.length_zipIdx, List.length_append, List.length_cons,
        List.length_nil, List.length_flatMap, List.length_replicate]
      decide +kernel
    have sides : (blockKappaSources l.logBytecode).length ≤ 2 ^ 8 := by
      simp only [blockKappaSources, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
        List.length_replicate, busBlock_totals]
      omega
    have pushed := (layOut_prefix _ h2).length_le
    have counted := (layOut_prefix _ h3).length_le
    have columns := kept.length_eq
    have byColumn := next.length_eq
    simp only [List.length_map, List.splitAt_eq, List.length_take, List.length_drop, List.length_zipIdx]
      at pushed counted columns byColumn
    refine ⟨?_, show r2.1.length ≤ 2 ^ 8 by omega, show r3.1.length ≤ 2 ^ 8 by omega⟩
    dsimp only
    omega
  · -- Each kappa is at most the largest stack log.
    dsimp only at found ⊢
    rw [kappas] at found
    have member : source ∈ (columnKappaSources l.logBytecode).reduceOption ++ blockKappaSources l.logBytecode :=
      List.contains_iff_mem.mp (Std.TreeSet.mem_ofList.mp (order_new_keys hOrder found))
    have high := (bounds source kappa found).2
    rcases (List.mem_append.mp member).elim (fun h => .inr (.inr h)) (blockSources_stacked _ source) with
      zero | one | stacked
    · subst zero
      simp only [kappaValue, ↓reduceIte, Nat.add_zero] at high
      omega
    · subst one
      simp only [kappaValue, ↓reduceIte] at high
      omega
    have within := high.trans (highWithin source stacked)
    obtain ⟨o, mem, ho⟩ := forall₂_mem found1.flip stacked
    obtain ⟨kappa', hk, rfl⟩ := Option.map_eq_some_iff.mp ho
    rw [found, Option.some.injEq] at hk
    subst hk
    have fits : 2 ^ kappa.oneHot.high ≤ min r1.2.high (2 ^ l.stackLog) :=
      le_min (high1 ▸ List.le_sum_of_mem (List.mem_map_of_mem mem)) (Nat.pow_le_pow_right (by decide) within)
    have := le_log2Ceil fits
    omega
  · -- The block of each column outside the slots has the source of its column.
    dsimp only at hc
    obtain ⟨hcLength, hcAt⟩ := List.getElem?_eq_some_iff.mp hc
    have keptAt := kept.get (by rw [kept.length_eq]; exact hcLength) hcLength
    simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at keptAt
    have byAt := (keptAt slot).symm.trans hcAt
    have hb : c < blocks.length := by
      have := kept.length_eq
      simp only [List.length_zipIdx] at this
      omega
    have nextAt := next.get (by rw [next.length_eq]; exact hb) hb
    simp only [List.get_eq_getElem] at nextAt byAt
    rw [List.getElem?_eq_getElem (by rw [next.length_eq]; exact hb), ← nextAt, byAt]
    rfl

/-- Each run of the size gadget at the range of a capacity has the structural facts of its stacking. -/
theorem readAnnouncedU_stackingFacts {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) :
    WalkReturns (Universal.readAnnounced l r) fun x => StackingFacts x.1.stacking l.logBytecode := by
  obtain ⟨window, push, lowFits, highWithin⟩ := capacity_stacking_inputs hc hr
  obtain ⟨lowLength, highLength, memoryOrder, -⟩ := range_window hr
  refine ⟨fun {s b t u x} whole => ?_⟩
  have lowsOf : HeightsOf r x.1.heights := (readAnnouncedU_heights l r).run whole
  have tops : TopsOf r x.1.heights := (readAnnouncedU_tops l r).run whole
  have run := whole
  rw [readAnnouncedU_form, StateT.run_bind] at run
  obtain ⟨⟨⟨announced, t₁⟩, s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨c, t₂⟩, s₂⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  rw [show (liftM (sizesOf l r announced c) : Walk _).run t₂ = (do let a ← sizesOf l r announced c; pure (a, t₂))
    from rfl] at run
  obtain ⟨a', _, run, e⟩ := run_bind run
  cases e
  unfold sizesOf at run
  obtain ⟨memory, _, hMemory, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨heights, _, -, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨counts, _, hCounts, run⟩ := run_bind run
  cases run
  rw [counts_form] at hCounts
  obtain ⟨stacking, _, hStacking, run⟩ := run_bind hCounts
  obtain ⟨_, _, -, run⟩ := run_bind run
  cases run
  dsimp only at lowsOf tops ⊢
  have count : heights.length = tables.length := by simpa using tops.length_eq.symm
  have lows : heights.map (·.low) = r.low.tableLogHeights := by
    apply List.ext_getElem (by simp [count, lowLength])
    intro i h₁ h₂
    have := lowsOf.get (by simpa [count] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this.1, getElem!_pos _ i h₂]
  have highs : heights.map (·.high) = r.high.tableLogHeights := by
    apply List.ext_getElem (by simp [count, highLength])
    intro i h₁ h₂
    have := tops.get (by simpa [count] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this.2, getElem!_pos _ i h₂]
  obtain ⟨memoryLow, memoryHigh⟩ : memory.low = r.low.logMemory ∧ memory.high = r.high.logMemory := by
    unfold announcedSize at hMemory
    obtain ⟨o, _, made, run⟩ := run_bind hMemory
    obtain ⟨_, _, -, run⟩ := run_bind run
    obtain ⟨_, _, -, run⟩ := run_bind run
    cases run
    obtain ⟨-, -, low, -, length⟩ := OneHot.new_bounds made
    exact ⟨low, by simp only [OneHot.high]; omega⟩
  rw [← memoryLow, ← lows] at lowFits
  rw [← memoryHigh, ← highs] at highWithin
  exact stacking_facts_run window push lowFits highWithin hStacking

end VerifierCircuit.Proof
