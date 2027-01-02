module

public import VerifierCircuit.Proof.SizesUAnnouncedStacking
public import VerifierCircuit.Proof.SizesUAnnouncedHonest
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption

/-! # The parts of each run of the stacking

Each run of `Stacking.new` from an allocated builder with bounded one-hots has the parts of `StackingParts`
(`stacking_parts`): the one-hot and the mask of each kappa, the stacked blocks and the push and count sides laid out
at the offsets of `stackOffsets` (`LaidOut`), the column of each block (`ColumnShape`), and the stack and depth
one-hots from the totals.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout keccakSlot opKeccak qkeccak stackOffsets)
open LeanVM.Parameters.Whir (minLogStack)

attribute [local instance] lexOrd

/-- Blocks that `Order.layOut` lays out from `sources` at the kappas `kappas`, with the total `total`. The blocks have
the sources in order. Their indices are the offsets of `stackOffsets` at the values of the one-hots of the sources.
The total holds the sums of `2^value`, `2^low` and `2^high` over these one-hots. -/
def LaidOut (kappas : Std.TreeMap Source Kappa) (sources : List Source) (blocks : List Block) (total : Total) :
    Prop :=
  blocks.map (·.kappa) = sources ∧ ∃ sizes : List OneHot,
    List.Forall₂ (fun k o => (·.oneHot) <$> kappas[k]? = some o) sources sizes ∧
    blocks.map (·.index) = (stackOffsets (sizes.map (·.value))).1 ∧
    total.value = (sizes.map fun o => 2 ^ o.value).sum ∧ total.low = (sizes.map fun o => 2 ^ o.low).sum ∧
    total.high = (sizes.map fun o => 2 ^ o.high).sum

/-- The column `y.2` of `Stacking.new` with the stacked block `y.1`. A column with a stacked block keeps it. A column
in a slot of `q_keccak` has a block of the `KECCAK` kappa at `slot 2^h` words after `qk`, where `h` is the value of the
`KECCAK` height. Another column has no block. -/
def ColumnShape (qk : Block) (height : OneHot) (y : Option Block × Nat) (column : Option Block) : Prop :=
  (∀ block, y.1 = some block → column = some block) ∧ (y.1 = none → keccakSlot y.2 = none → column = none) ∧
  ∀ slot, y.1 = none → keccakSlot y.2 = some slot → ∃ power,
    column = some ⟨(2 + opKeccak, 0), power, qk.index + slot * 2 ^ height.value⟩

/-- The parts of a stacking of `Stacking.new memory heights l`. -/
structure StackingParts (memory : OneHot) (heights : List OneHot) (l : Layout) (st : Stacking) : Prop where
  shape : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    KappaShape memory heights source kappa.oneHot
  masks : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    kappa.mask.length = kappa.oneHot.low + (kappa.oneHot.entries.length - 1)
  stacked : ∃ (blocks : List Block) (total : Total) (byColumn : List (Option Block)) (rest : List Block) (qk : Block)
    (height : OneHot), LaidOut st.kappas (columnKappaSources l.logBytecode).reduceOption blocks total ∧
    (nextBlocks (columnKappaSources l.logBytecode)).run blocks = some (byColumn, rest) ∧
    byColumn[qkeccak]?.join = some qk ∧ heights[opKeccak]? = some height ∧
    List.Forall₂ (ColumnShape qk height) byColumn.zipIdx st.columns ∧
    st.stack.high = max (max minLogStack (log2Ceil total.low))
      (max minLogStack (log2Ceil (min total.high (2 ^ l.stackLog)))) ∧
    st.stack.value = max minLogStack (log2Ceil total.value)
  push : ∃ total : Total, LaidOut st.kappas ((blockKappaSources l.logBytecode).take (4 + l.push.length)) st.sides[0]
    total ∧ st.depth.high = max (max 0 (log2Ceil total.low)) (max 0 (log2Ceil (min total.high (2 ^ l.stackLog)))) ∧
    st.depth.value = max 0 (log2Ceil total.value)
  count : ∃ total : Total, LaidOut st.kappas
    (((blockKappaSources l.logBytecode).drop (4 + l.push.length)).drop (4 + l.pull.length)) st.sides[1] total
  values : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
    kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source

/-- A run of `Order.layOut` gives the one-hots of its kappas, its blocks at the offsets of their values, and its
totals. -/
private theorem layOut_laid (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) :
    ∃ (sizes : List OneHot) (powers : List Val),
      List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
      r.1 = ((kappas.zip powers).zip (stackOffsets (sizes.map (·.value))).1).map
        (fun ((kappa, power), index) => ⟨kappa, power, index⟩) ∧
      r.2.value = (sizes.map fun o => 2 ^ o.value).sum ∧ r.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧
      r.2.high = (sizes.map fun o => 2 ^ o.high).sum := by
  unfold Order.layOut at run
  obtain ⟨_, _, _, e, run⟩ := order_run_bind run
  cases e
  obtain ⟨sizes, _, _, e, run⟩ := order_run_bind run
  have found : (kappas.mapM fun kappa => (·.oneHot) <$> order.kappas[kappa]?) = some sizes := by
    revert e
    cases (kappas.mapM fun kappa => (·.oneHot) <$> order.kappas[kappa]?) <;> intro e <;> cases e
    rfl
  generalize offsets : LeanVM.Protocol.Verifier.stackOffsets _ = pair at run
  obtain ⟨indices, _⟩ := pair
  dsimp only at run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  obtain ⟨_, _, _, -, run⟩ := order_run_bind run
  cases run
  exact ⟨sizes, _, mapM_forall₂ found, by rw [offsets], rfl, rfl, rfl⟩

/-- A run of `Order.layOut` whose blocks have its kappas as sources lays them out (`LaidOut`). -/
private theorem layOut_laidOut (kappas : List Source) {order order' : Order} {s t : Builder} {r : List Block × Total}
    (run : ((Order.layOut kappas).run order).run s = some ((r, order'), t)) (sources : r.1.map (·.kappa) = kappas) :
    LaidOut order.kappas kappas r.1 r.2 := by
  obtain ⟨sizes, powers, found, blocks, value, low, high⟩ := layOut_laid kappas run
  refine ⟨sources, sizes, found, ?_, value, low, high⟩
  have offsets : (stackOffsets (sizes.map (·.value))).1.length = kappas.length := by
    rw [(stackOffsets_dimensions _).1, List.length_map, found.length_eq]
  have long : kappas.length ≤ powers.length := by
    have := congrArg List.length sources
    rw [blocks] at this
    simp only [List.length_map, List.length_zip] at this
    omega
  rw [blocks, List.map_map]
  have e : ((fun (b : Block) => b.index) ∘ fun (x : (Source × Val) × Nat) => (⟨x.1.1, x.1.2, x.2⟩ : Block)) =
      Prod.snd := rfl
  rw [e, List.map_snd_zip (by simp only [List.length_zip]; omega)]

/-- Each kappa of a run of `Order.new` has the mask of its one-hot, and its one-hot holds the value of its source. -/
private theorem order_new_kappas {memory : OneHot} {heights : List OneHot} {sources : Std.TreeSet Source}
    {s t : Builder} {order : Order} (run : (Order.new memory heights sources).run s = some (order, t)) :
    ∀ (source : Source) (kappa : Kappa), order.kappas[source]? = some kappa →
      kappa.mask.length = kappa.oneHot.low + (kappa.oneHot.entries.length - 1) ∧
        kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source := by
  unfold Order.new at run
  obtain ⟨kappas, u, hk, run⟩ := run_bind run
  cases run
  have each := mapM_run_forall₂ (P := fun x y => y.1 = x ∧
      (y.2.mask.length = y.2.oneHot.low + (y.2.oneHot.entries.length - 1) ∧
        y.2.oneHot.value = kappaValue memory.value (heights.map (·.value)) x))
    (fun x s t y run => by
      obtain ⟨oneHot, u1, first, run⟩ := run_bind run
      obtain ⟨mask, u2, hmask, run⟩ := run_bind run
      obtain ⟨_, _, -, run⟩ := run_bind run
      cases run
      refine ⟨rfl, (mask_length oneHot).run hmask, ?_⟩
      obtain ⟨source, offset⟩ := x
      dsimp only at first ⊢
      by_cases zero : source = 0
      · simp only [zero, ↓reduceIte] at first
        simp [kappaValue, zero, (OneHot.new_bounds first).2.2.2.1]
      · simp only [zero, ↓reduceIte] at first
        by_cases one : source = 1
        · simp only [one, ↓reduceIte] at first
          obtain ⟨size, u3, e, first⟩ := run_bind first
          cases e
          cases first
          simp [kappaValue, one]
        · simp only [one, ↓reduceIte] at first
          obtain ⟨size, u3, e, first⟩ := run_bind first
          cases first
          simp [kappaValue, zero, one, List.getD_eq_getElem?_getD, List.getElem?_map, liftM_run e]) _ hk
  intro source kappa found
  have keys : kappas.map Prod.fst = sources.toList := by
    rw [map_of_forall₂ (f := id) (each.imp fun {_ _} h => h.1), List.map_id]
  have pairwise : kappas.Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
    have distinct := Std.TreeSet.distinct_toList (t := sources)
    rw [← keys] at distinct
    exact List.pairwise_map.mp distinct
  by_cases mem : source ∈ kappas.map Prod.fst
  · obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.mp mem
    dsimp only at found
    rw [Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise hm] at found
    cases found
    obtain ⟨x, -, key, e⟩ := forall₂_mem each hm
    dsimp only at key
    subst key
    exact e
  · dsimp only at found
    rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at found
    cases found

/-- The columns of a run of `Stacking.new` have the shapes of `ColumnShape`. -/
private theorem columns_shape (qk : Block) (height : OneHot) :
    ∀ (xs : List (Option Block × Nat)) {s t : Builder} {columns : List (Option Block)},
      (xs.mapM fun (y : Option Block × Nat) => match y.1 with
        | some block => pure (some block)
        | none => (keccakSlot y.2).mapM fun slot => do
          let shifts := (List.range' height.low (height.high + 1 - height.low)).map fun h =>
            Val.constant (LeanVM.Protocol.Verifier.gpow (slot * 2 ^ h))
          let power ← qk.power.mul (← height.select shifts)
          return ({ kappa := (2 + opKeccak, 0), power, index := qk.index + slot * 2 ^ height.value } : Block)
        : Build (List (Option Block))).run s = some (columns, t) →
      List.Forall₂ (ColumnShape qk height) xs columns :=
  mapM_run_forall₂ fun ⟨block, column⟩ s t y run => by
    cases block with
    | some b =>
      cases run
      exact ⟨fun _ e => (by cases e; rfl), fun e => (by cases e), fun _ e => (by cases e)⟩
    | none =>
      dsimp only at run
      cases slot : keccakSlot column with
      | none =>
        rw [slot] at run
        cases run
        exact ⟨fun _ e => (by cases e), fun _ _ => rfl, fun _ _ e => (by rw [slot] at e; cases e)⟩
      | some k =>
        rw [slot] at run
        simp only [Option.mapM, StateT.run_map] at run
        generalize hinner : StateT.run _ s = result at run
        cases result with
        | none => cases run
        | some x =>
        obtain ⟨b, u⟩ := x
        cases run
        have inner := hinner
        obtain ⟨sel, _, -, inner⟩ := run_bind inner
        obtain ⟨power, _, -, inner⟩ := run_bind inner
        cases inner
        refine ⟨fun _ e => (by cases e), fun _ e => (by rw [slot] at e; cases e), fun k' _ e => ?_⟩
        rw [slot] at e
        cases e
        exact ⟨power, rfl⟩

/-- Each run of `Stacking.new` from an allocated builder with bounded one-hots has the parts of `StackingParts`. -/
theorem stacking_parts {s t : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot} {l : Layout}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) {st : Stacking}
    (run : (Stacking.new memory heights l).run s = some (st, t)) : StackingParts memory heights l st := by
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
  obtain ⟨⟨qk, t7⟩, hQk, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨height, t8⟩, hHeight, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨columns, t9⟩, hColumns, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 h2 h3 hStack hDepth hBy hQk hHeight hColumns ⊢
  -- The order and the bounds that the three layouts start from.
  obtain ⟨a1, -, ⟨ob1, -⟩, -⟩ := (order_new_checked hs hm hh _).check hOrder
  obtain ⟨a2, -, ⟨k1, ob2, ks1, -⟩, -⟩ := (layOut_offsets a1 _ ob1).check h1
  obtain ⟨a3, -, ⟨k2, ob3, ks2, -⟩, -⟩ := (layOut_offsets a2 _ ob2).check h2
  obtain ⟨-, -, ⟨k3, -, ks3, -⟩, -⟩ := (layOut_offsets a3 _ ob3).check h3
  have kappas : o3.kappas = order.kappas := k3.trans (k2.trans k1)
  have laid1 := layOut_laidOut _ h1 ks1
  have laid2 := layOut_laidOut _ h2 ks2
  have laid3 := layOut_laidOut _ h3 ks3
  rw [k1] at laid2
  rw [k2, k1] at laid3
  have shape := order_new_shape hOrder
  have masks := order_new_kappas hOrder
  obtain ⟨⟨blocks, rest⟩, hrun, e⟩ := Option.map_eq_some_iff.mp (liftM_run hBy)
  cases e
  refine ⟨fun source kappa found => shape source kappa (kappas ▸ found),
    fun source kappa found => (masks source kappa (kappas ▸ found)).1, ?_, ?_, ?_,
    fun source kappa found => (masks source kappa (kappas ▸ found)).2⟩
  · refine ⟨_, _, _, rest, qk, height, kappas ▸ laid1, hrun, liftM_run hQk, liftM_run hHeight,
      columns_shape qk height _ hColumns, ?_, ?_⟩
    · exact logSize_high hStack
    · exact (logSize_value _ _).run hStack
  · have laid := kappas ▸ laid2
    simp only [List.splitAt_eq] at laid
    refine ⟨r2.2, laid, ?_, ?_⟩
    · exact logSize_high hDepth
    · exact (logSize_value _ _).run hDepth
  · have laid := kappas ▸ laid3
    simp only [List.splitAt_eq] at laid
    exact ⟨r3.2, laid⟩

end VerifierCircuit.Proof
