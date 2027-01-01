module

public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.SizesUAnnouncedBlocks
public import VerifierCircuit.Proof.SwitchOneHotBridge
public import VerifierCircuit.Proof.BusPaddingBridge
public import VerifierCircuit.Proof.StackUBusReplay
public import VerifierCircuit.Proof.BusTableUWalk
public import VerifierCircuit.Proof.BusTableUClaims
public import VerifierCircuit.Proof.BusTablePadded
public import VerifierCircuit.Proof.BusTableUWidths
public import VerifierCircuit.Proof.StackUPublic
public import VerifierCircuit.Proof.StackUClaimsCount
public import VerifierCircuit.Proof.ComposePinsFrontRead
import VerifierCircuit.Proof.WhirFrontBasisDimensions
import VerifierCircuit.Proof.BusGridSize

/-! # The extract direction of the bus, the table sumcheck and the public claims of the walk of a range

The first part of the walk after the out-of-domain sample: the bus balance, the challenges and the table sumcheck, and
the three public memory claims. At a satisfying assignment that reads a class of the range, it runs as the stock bus
balance, table phase and public phase of the stock layout of the class.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)

/-- The bus balance, the table sumcheck and their claims of the walk of a range, word for word as `Universal.walk`
has them. -/
def frontClaimsU (l : Layout) (counts : Universal.Counts) (placements : Universal.Placements)
    (rows : List (List Val)) (input : Digest) : Walk (BusResult × List TableEvaluations × List ColumnClaim) := do
  let bus ← Universal.verifyBusBalance l counts placements rows input
  let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
  let ev ← Universal.tableSumcheck tables counts bus.forms fp bus.point (← dot fp bus.totals)
  return (bus, ev, bus.claims ++ tableColumns ev)

/-- The stock bus balance and table phase of a layout, with the claims before the stack. -/
def stockFrontClaims (lc : Layout) (input : Digest256) :
    VerifierProgram (LeanVM.Protocol.Verifier.BusResult × List (List E × List E) × List
                      LeanVM.Protocol.Verifier.ColumnClaim) := do
  let bus ← LeanVM.Protocol.Verifier.verifyBusBalance lc input
  let ev ← LeanVM.Protocol.Verifier.tablePhase lc bus
  return (bus, ev, bus.claims ++ LeanVM.Protocol.Verifier.tableColumnClaims ev)

/-- Each stock claim has a point of its column's log-size in `l`. -/
private def StockFit (l : Layout) (ds : List LeanVM.Protocol.Verifier.ColumnClaim) : Prop :=
  ∀ d ∈ ds, d.point.length = (LeanVM.Protocol.Verifier.columnKappas l.logMemory l.logBytecode l.tableLogHeights).getD
      d.column 0

/-- Claims at the columns `cols` share the point `pt`. -/
private theorem mem_columnClaims {cols : List Nat} {pt vals : List E} {d : LeanVM.Protocol.Verifier.ColumnClaim} (hd :
                                                                                                                   d ∈
                                                                                                                       List.zipWith (fun c v => (⟨c, pt, v⟩ : LeanVM.Protocol.Verifier.ColumnClaim)) cols vals) :
    d.column ∈ cols ∧ d.point = pt := by
  induction cols generalizing vals with
  | nil => simp at hd
  | cons c cs ih =>
    cases vals with
    | nil => simp at hd
    | cons v vs =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨List.mem_cons_self .., rfl⟩
      · exact (ih hd).imp_left (List.mem_cons_of_mem _)

/-- Each row count fits the height `max (log2Ceil n) f` of its table. -/
private theorem rows_fit {ns fs : List Nat} (len : ns.length = fs.length) :
    List.Forall₂ (fun n k => n ≤ 2 ^ k) ns (ns.zipWith (fun n f => max (log2Ceil n) f) fs) := by
  induction ns generalizing fs with
  | nil => exact .nil
  | cons n ns ih =>
    cases fs with
    | nil => simp at len
    | cons f fs => exact .cons ((log2Ceil_le _ _).mp (le_max_left _ _)) (ih (by simpa using len))

/-- A layout of the code with the row counts `ns` has the bus facts that `busBodyU_checked` takes against the layout
of the range. -/
private theorem bus_class {r : Universal.Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {m : Nat} {ns : List Nat} {lc : Layout} (built : LeanVM.Protocol.Verifier.buildLayout code m ns = some lc) :
    lc.tableLogHeights.length = tables.length ∧ ns.length = tables.length ∧
      (lc.push, lc.pull, lc.count) = LeanVM.Protocol.Verifier.busBlocks lc.tableLogHeights ns ∧
      (l.push.map blockShape = lc.push.map blockShape ∧ l.pull.map blockShape = lc.pull.map blockShape ∧
        l.count.map blockShape = lc.count.map blockShape) ∧
      l.logBytecode = lc.logBytecode ∧ List.Forall₂ (fun n k => n ≤ 2 ^ k) ns lc.tableLogHeights := by
  obtain ⟨-, -, -, -, high, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨n₁, log₁, -, -, -, -, -, len₁, heights₁, -, -, byte₁, blocks₁⟩ := buildLayout_parts highBuilt
  obtain ⟨n₂, log₂, -, -, -, -, -, len₂, heights₂, -, -, byte₂, blocks₂⟩ := buildLayout_parts built
  have floors : LeanVM.Protocol.Verifier.tableLogFloors.length = tables.length := rfl
  have hh₁ : high.tableLogHeights.length = tables.length := by simp [heights₁, len₁, floors]
  have hh₂ : lc.tableLogHeights.length = tables.length := by simp [heights₂, len₂, floors]
  have shape := busBlocks_shape _ _ _ _ hh₁ len₁ hh₂ len₂
  rw [← blocks₁, ← blocks₂] at shape
  have same : n₁ = n₂ := Option.some.inj (log₁.symm.trans log₂)
  refine ⟨hh₂, len₂, blocks₂, shape, ?_, heights₂ ▸ rows_fit (len₂.trans floors.symm)⟩
  change high.logBytecode = lc.logBytecode
  rw [byte₁, byte₂, same]

/-- A built layout places `memory0` at the memory log-size, which is at least one. -/
private theorem built_memory {code : List K} {m : Nat} {rows : List Nat} {lc : Layout}
    (built : LeanVM.Protocol.Verifier.buildLayout code m rows = some lc) :
    (lc.placement LeanVM.Protocol.Verifier.memory0).variableCount = m ∧ 1 ≤ m := by
  obtain ⟨-, -, -, -, low, -, -, -, -, -, -, -, -⟩ := buildLayout_parts built
  let kappas := LeanVM.Protocol.Verifier.columnKappas m lc.logBytecode lc.tableLogHeights
  obtain ⟨p, hp⟩ := placed_some kappas (c := 0) (by simp [kappas, LeanVM.Protocol.Verifier.columnKappas]) (by decide)
    (by decide)
  rw [← stock_placements built] at hp
  rw [placement_eq (c := LeanVM.Protocol.Verifier.memory0) hp, (placed_size kappas ((stock_placements built) ▸ hp)).2.1]
  exact ⟨rfl, low⟩

/-- Each side keeps the widths of the rows of its grid. -/
private theorem accumulateWith_size (fs : FormGrid) (side : Nat) (blocks : List LeanVM.Protocol.Verifier.BusBlock)
    (sels ts knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) :
    BuildReturns (accumulateWith fs side blocks sels ts knownForms ws shift pads tree)
      (fun r => r.1.toList.map Array.size = fs.toList.map Array.size) := by
  unfold accumulateWith
  refine BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => ?_
  refine (⟨(terms_size blocks ts ws pads shift side fs).run⟩ : BuildReturns _ _).bind fun ⟨g, p⟩ size => ?_
  repeat first | exact BuildReturns.pure size | refine BuildReturns.skip _ fun _ => ?_

/-- The bus balance of a range returns a grid with a row for each table. -/
private theorem busU_forms (l : Layout) (counts : Universal.Counts) (placements : Universal.Placements)
    (rows : List (List Val)) (input : Digest) :
    WalkReturns (Universal.verifyBusBalance l counts placements rows input)
      (fun bus => bus.forms.size = tables.length) := by
  have side (fs side blocks knownForms ws shift point pads tree P) :
      BuildReturns (sideU fs side blocks knownForms ws shift point pads tree P)
        (fun r => r.1.1.toList.map Array.size = fs.toList.map Array.size) := by
    unfold sideU
    exact BuildReturns.skip _ fun _ => (accumulateWith_size ..).bind fun _ h => BuildReturns.pure h
  have sides (placements point pads ws beta trees push pull) :
      BuildReturns (sidesU l placements point pads ws beta trees push pull) (fun r => r.1.size = tables.length) := by
    unfold sidesU
    refine (side ..).bind fun ⟨⟨a, _⟩, _⟩ ha => (side ..).bind fun ⟨⟨b, _⟩, _⟩ hb =>
      (side ..).bind fun ⟨⟨c, _⟩, _⟩ hc => BuildReturns.pure ?_
    simpa [grid0] using congrArg List.length (hc.trans (hb.trans ha))
  rw [busU_split]
  refine WalkReturns.skip _ fun _ => BuildReturns.liftWalk ?_
  unfold busBodyU
  repeat first | exact (sides ..).bind fun _ h => BuildReturns.pure h | refine BuildReturns.skip _ fun _ => ?_

/-- The bus balance of a range keeps its bounds with no assignment. At each satisfying assignment that reads a class,
it runs as the stock bus balance of the class, whose claims have points of their columns' log-sizes. -/
private theorem busU_extract {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    {r : Universal.Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {counts : Universal.Counts} {placements : Universal.Placements} {rows : List (List Val)} {input : Digest}
    (hi : Bounded input s) (hc : CountsBound counts s) (hp : PlacementsBound placements s)
    (hrows : ∀ row ∈ rows, ListBound row s) {bus : BusResult}
    (run : ((Universal.verifyBusBalance l counts placements rows input).run t).run s = some ((bus, u), b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ BusBound bus b ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧
        ∀ (c : Shape) (lc : Layout) (ns : List Nat) (value : Universal.Source → Nat),
          c.layout code = some lc → ns.length = tables.length → rowHeights ns = c.tableLogHeights →
          CountsRead w counts c lc → PlacementsReads w value placements (withRows lc ns) →
          rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns →
          ∃ stockBus, BusMatchesU w bus stockBus ∧ StockFit (withRows lc ns) stockBus.claims ∧
            FrontRunU w t u (LeanVM.Protocol.Verifier.verifyBusBalance (withRows lc ns) (input.map w)) stockBus := by
  obtain ⟨-, -, -, -, high, highBuilt, -⟩ := range_layout_facts hr
  rw [busU_split] at run
  obtain ⟨⟨v, m⟩, z, d, frontRun, bodyRun⟩ := Pins.Front.walk_bind run
  obtain ⟨body, rfl⟩ := Pins.Front.lift_run bodyRun
  have front := fun {w : Word → UInt64} (base : BaseWords w) (lc : Layout) (byte : l.logBytecode = lc.logBytecode) =>
    (busFrontU_at base hs ht l lc counts hc.2.2.2.2.2.1 hc.1 byte).check frontRun
  obtain ⟨w₀, base₀⟩ : ∃ w, BaseWords w := ⟨fun i => if i = 1 then 1 else 0, rfl, rfl⟩
  obtain ⟨hd, sd, hz, ⟨hv, hm, plen⟩, -⟩ := front base₀ high (bus_class hr highBuilt).2.2.2.2.1
  have bodyAt {m' : Nat} {ns' : List Nat} {lc : Layout} (built : LeanVM.Protocol.Verifier.buildLayout code m' ns' =
                                                          some lc) :=
    let ⟨hh, hn, blocks, shape, byte, fits⟩ := bus_class hr built
    (busBodyU_checked hd (selectorReads lc built) l counts placements rows v m hv hm
      (fun row hit => listBound_grow (hrows row hit) sd) (fun o ho x hx => valBound_grow (hc.2.1 o ho x hx) sd)
      ((selectorReads lc built).grow hp sd) ns' hh hn blocks shape byte fits).check body
  obtain ⟨hb, db, hbus, highLaw⟩ := bodyAt highBuilt
  refine ⟨hb, sd.trans db, hz.grow db, hbus, fun w base holds => ?_⟩
  obtain ⟨holdsD, -⟩ := highLaw w base holds
  refine ⟨((front base high (bus_class hr highBuilt).2.2.2.2.1).2.2.2.2 holdsD).1,
    fun c lc ns value fixed len classes reads placed bits => ?_⟩
  have built := layout_of_row_classes fixed ns len classes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, memory, -, -⟩ := buildLayout_parts built
  obtain ⟨-, -, -, -, byte, -⟩ := bus_class hr built
  obtain ⟨-, -, -, classLaw⟩ := bodyAt built
  obtain ⟨-, readBody⟩ := classLaw w base holds
  obtain ⟨-, readFront⟩ := (front base (withRows lc ns) byte).2.2.2.2 holdsD
  have depthAt : OneHotAt w counts.stacking.depth (busDepth (withRows lc ns)) := by
    rw [← oneHotReads_iff_oneHotAt]
    simpa only [busDepth, withRows, busLayout_rows] using reads.2.2.2.2.2
  have memoryAt : OneHotAt w counts.memory (withRows lc ns).logMemory :=
    (oneHotReads_iff_oneHotAt ..).mp (memory ▸ reads.1)
  have heightsAt : List.Forall₂ (OneHotAt w) counts.heights (withRows lc ns).tableLogHeights :=
    (forall₂_oneHotReads_iff_oneHotAt ..).mp ((fixed_facts fixed).2.1 ▸ reads.2.1)
  have rowBits : rows.map (List.map (eval w)) =
      List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n)) counts.heights ns := by
    simpa only [padBits_eq_rowBits] using bits
  obtain ⟨⟨zeros, masked⟩, frontRead⟩ := readFront ⟨depthAt, memoryAt⟩
  have long : busDepth (withRows lc ns) ≤ v.point.length := plen ▸ depthAt.high
  refine ⟨_, readBody ⟨value, placed⟩ heightsAt rowBits long (by rw [plen]; exact zeros) masked, ?_, ?_⟩
  · obtain ⟨-, memoryLe, bytecodeLe⟩ := busDepth_bounds (withRows lc ns)
    have deep (k : Nat) (le : k ≤ busDepth (withRows lc ns)) :
        ((v.classValues w (busDepth (withRows lc ns))).point.take k).length = k := by
      simp [BusFront.classValues, long, le]
    intro d hd
    simp only [stockBusBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | rfl | rfl
    · obtain ⟨column, point⟩ := mem_columnClaims hd
      rw [point, deep _ memoryLe]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at column
      rcases column with h | h | h <;> rw [h] <;> rfl
    · exact deep _ memoryLe
    · exact deep _ bytecodeLe
  · rw [stockBus_split]
    exact frontRead.bind (FrontRunU.pure _ _ _)

/-- The stock table claims of rows that read as the heights `hs` have points of their columns' log-sizes. -/
private theorem tableClaims_fit {w : Word → UInt64} {os : List OneHot} {hs : List Nat} {ev : List TableEvaluations}
    (lm lb : Nat) (padded : PaddedRows w os hs ev) (heights : List.Forall₂ (OneHotAt w) os hs)
    (widths : ev.map (·.2.length) = LeanVM.Protocol.Verifier.tableWidths) :
    ∀ d ∈ LeanVM.Protocol.Verifier.tableColumnClaims (rowsAt w hs ev),
      d.point.length = (LeanVM.Protocol.Verifier.columnKappas lm lb hs).getD d.column 0 := by
  intro d hd
  obtain ⟨⟨base, pt, vs⟩, hit, inner⟩ := List.mem_flatMap.mp hd
  obtain ⟨⟨v, k⟩, hv, rfl⟩ := List.mem_map.mp inner
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hit
  have lw : ev.length = tables.length := by
    simpa [LeanVM.Protocol.Verifier.tableWidths] using congrArg List.length widths
  have lp := padded.length_eq
  have lh := heights.length_eq
  simp only [List.length_zip, List.length_zipWith, rowsAt, LeanVM.Protocol.Verifier.globalColumnBases, List.length_map,
    List.length_range] at hi lp
  obtain ⟨ht, he, hh, ho⟩ : i < tables.length ∧ i < ev.length ∧ i < hs.length ∧ i < os.length :=
    ⟨by omega, by omega, by omega, by omega⟩
  rw [List.getElem_zip] at eq
  obtain ⟨rfl, row⟩ := Prod.mk.inj eq
  simp only [rowsAt, List.getElem_zipWith, Prod.mk.injEq] at row
  obtain ⟨rfl, rfl⟩ := row
  have pad := (List.forall₂_iff_get.mp padded).2 i he (by simp; omega)
  have oh := (List.forall₂_iff_get.mp heights).2 i ho hh
  simp only [List.get_eq_getElem, List.getElem_zip] at pad oh
  have width : ev[i].2.length = tables[i].width := by
    simpa [LeanVM.Protocol.Verifier.tableWidths, he, ht] using congrArg (·[i]?) widths
  have small : k < tables[i].width := width ▸ by simpa using (List.mem_zipIdx hv).2.1
  change ((ev[i].1.map (eval w)).take hs[i]).length = _
  rw [List.getElem_eq_getD 0 (l := LeanVM.Protocol.Verifier.globalColumnBases), table_kappa lm lb hs ht small]
  simp [pad.1, oh.high, List.getD_eq_getElem?_getD, hh]

/-- A front run of a pure program gives the program's value. -/
private theorem FrontRun.pure_eq {β : Type} {w : Word → UInt64} {t u : Transcript} {x y : β}
    (h : FrontRun w t u (Pure.pure x) y) : x = y := by
  obtain ⟨cells, scalars, -, front⟩ := h
  exact (Prod.mk.inj (Option.some.inj (front [] [] {}))).1

/-- The bounds and the counts of a run of `frontClaimsU`, and at a satisfying assignment that reads a class `c` of the
range with the row counts `ns`, the stock program of the stock layout `withRows lc ns`. -/
theorem frontClaimsU_stock {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    {r : Universal.Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {counts : Universal.Counts} {placements : Universal.Placements} {rows : List (List Val)} {input : Digest}
    (hi : Bounded input s) (hc : CountsBound counts s) (hp : PlacementsBound placements s)
    (hrows : ∀ row ∈ rows, ListBound row s) (count : counts.heights.length = tables.length)
    {bus : BusResult} {ev : List TableEvaluations} {claims : List ColumnClaim}
    (run : ((frontClaimsU l counts placements rows input).run t).run s = some (((bus, ev, claims), u), b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ BusBound bus b ∧ RowsBound ev b ∧
      ColumnsBound claims b ∧ bus.claims.length = 5 ∧ ev.map (·.2.length) = LeanVM.Protocol.Verifier.tableWidths ∧
      claims.length = (bus.claims ++ tableColumns ev).length ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧
        ∀ (c : Shape) (lc : Layout) (ns : List Nat) (value : Universal.Source → Nat),
          r.has c = true → c.layout code = some lc → ns.length = tables.length → rowHeights ns = c.tableLogHeights →
          CountsRead w counts c lc → PlacementsReads w value placements (withRows lc ns) →
          rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns →
          ∃ (stockBus : LeanVM.Protocol.Verifier.BusResult) (stockClaims : List LeanVM.Protocol.Verifier.ColumnClaim),
            BusMatchesU w bus stockBus ∧ PaddedRows w counts.heights c.tableLogHeights ev ∧
            List.Forall₂ (ClaimReads w) claims stockClaims ∧
            (∀ d ∈ stockClaims, ∀ p, (withRows lc ns).placements[d.column]? = some (some p) →
              d.point.length = p.variableCount) ∧
            FrontRunU w t u (stockFrontClaims (withRows lc ns) (input.map w))
              (stockBus, rowsAt w c.tableLogHeights ev, stockClaims) := by
  obtain ⟨-, -, -, -, high, highBuilt, hl⟩ := range_layout_facts hr
  unfold frontClaimsU at run
  obtain ⟨bus₁, t1, s1, busRun, run⟩ := Pins.Front.walk_bind run
  obtain ⟨x, t2, s2, sampleRun, run⟩ := Pins.Front.walk_bind run
  obtain ⟨xi, t3, s3, powersRun, run⟩ := Pins.Front.walk_bind run
  rw [List.splitAt_eq] at run
  obtain ⟨target, t4, s4, dotRun, run⟩ := Pins.Front.walk_bind run
  obtain ⟨ev₁, t5, s5, tableRun, run⟩ := Pins.Front.walk_bind run
  obtain ⟨claims₁, t6, s6, publicRun, run⟩ := Pins.Front.walk_bind run
  cases run
  obtain ⟨-, rfl⟩ := Pins.Front.lift_run powersRun
  obtain ⟨-, rfl⟩ := Pins.Front.lift_run dotRun
  obtain ⟨a1, g1, r1, busBound, busLaw⟩ := busU_extract hs ht hr hi hc hp hrows busRun
  have forms := (busU_forms l counts placements rows input).run busRun
  -- The challenge, its powers and the target of the table sumcheck.
  obtain ⟨a2, g2, r2, hx, sampleLaw⟩ :=
    (CheckedWalk.ofStage (sample_stage a1 r1.1) fun w h => sample_stock w h.zero h.one).check sampleRun
  obtain ⟨a3, g3, r3, hxi, powersLaw⟩ :=
    (CheckedWalk.liftValue r2 (powers_replay a2 x hx _) fun w h => powers_reads w h x _).check powersRun
  have hcp : ListBound (xi.take (tables.map (·.nConstraints)).sum) s3 := fun a ha => hxi a (List.mem_of_mem_take ha)
  have hfp : ListBound (xi.drop (tables.map (·.nConstraints)).sum) s3 := fun a ha => hxi a (List.mem_of_mem_drop ha)
  have g13 := g2.trans g3
  obtain ⟨a4, g4, r4, hv, dotLaw⟩ := ((dot_partial a3 _ bus.totals hfp (listBound_grow busBound.totals g13)).checked
    r3 fun w h => dot_reads w h _ _).check dotRun
  -- The table sumcheck, with its bounds at an assignment of the base words.
  have g14 := g13.trans g4
  have table (w : Word → UInt64) (base : BaseWords w) (heights : List Nat) (gs : StockGrid)
      (matchGrid : GridMatches w bus.forms gs) :=
    (tableSumcheckU_at a4 r4 w base counts bus.forms _ bus.point target heights gs matchGrid count forms
      (fun o ho x hx => valBound_grow (hc.2.1 o ho x hx) (g1.trans g14)) (busBound.forms.grow g14)
      (listBound_grow busBound.point g14) (listBound_grow hcp g4) (listBound_grow hfp g4) hv).check tableRun
  obtain ⟨w₀, base₀⟩ : ∃ w, BaseWords w := ⟨fun i => if i = 1 then 1 else 0, rfl, rfl⟩
  obtain ⟨a5, g5, r5, hev, -⟩ := table w₀ base₀ [] _ (grid_model w₀ bus.forms).choose_spec
  have widths := (tableSumcheckU_widths counts bus.forms _ bus.point target count).run tableRun
  have g15 := g14.trans g5
  have before : ColumnsBound (bus.claims ++ tableColumns ev) s5 := fun d hd => (List.mem_append.mp hd).elim
    (fun h => ⟨listBound_grow (busBound.claims d h).1 g15, valBound_grow (busBound.claims d h).2 g15⟩)
    (tableColumns_bound ev hev d)
  obtain ⟨a6, g6, r6, hclaims, publicLaw⟩ :=
    (publicColumns_checked a5 r5 l input _ (fun i hit => (hi i hit).trans_le (g1.trans g15)) before).check publicRun
  refine ⟨a6, g1.trans (g15.trans g6), r6, busBound.grow (g15.trans g6), hev.grow g6, hclaims,
    (verifyBusBalanceU_count l counts placements rows input).run busRun, widths,
    (publicColumns_count l input _).run publicRun, fun w base holds => ?_⟩
  -- At a satisfying assignment, each step reads back to the start.
  obtain ⟨holds5, -⟩ := publicLaw w base holds
  obtain ⟨holds4, -⟩ := (table w base [] _ (grid_model w bus.forms).choose_spec).2.2.2.2 holds5
  obtain ⟨holds3, dotFront⟩ := dotLaw w base holds4
  obtain ⟨holds2, powersFront⟩ := powersLaw w base holds3
  obtain ⟨holds1, sampleFront⟩ := sampleLaw w base holds2
  obtain ⟨holds0, busRead⟩ := busLaw w base holds1
  refine ⟨holds0, fun c lc ns value has fixed len classes reads placed bits => ?_⟩
  obtain ⟨stockBus, matchBus, busFit, busFront⟩ := busRead c lc ns value fixed len classes reads placed bits
  have heightsAt : List.Forall₂ (OneHotAt w) counts.heights c.tableLogHeights :=
    (forall₂_oneHotReads_iff_oneHotAt ..).mp reads.2.1
  obtain ⟨padded, tableFront⟩ :=
    ((table w base c.tableLogHeights stockBus.forms matchBus.forms).2.2.2.2 holds5).2 heightsAt
  have heightsEq : (withRows lc ns).tableLogHeights = c.tableLogHeights := (fixed_facts fixed).2.1
  -- The stock table phase reads the class point, which the bus point continues by zeros.
  rw [← FrontRun.pure_eq dotFront, List.map_take, List.map_drop, ← FrontRun.pure_eq powersFront,
    matchBus.totals, matchBus.point.2, tableSumcheck_padded] at tableFront
  have tablePhase : FrontRunU w t1 t5 (LeanVM.Protocol.Verifier.tablePhase (withRows lc ns) stockBus)
      (rowsAt w c.tableLogHeights ev) := by
    simp only [LeanVM.Protocol.Verifier.tablePhase]
    refine (sampleFront.toU (KeepsUnits.sample.run sampleRun).1).bind ?_
    rw [heightsEq]
    exact tableFront
  -- The public claims at the memory placement of the class, which has fewer variables than that of the range.
  have built := layout_of_row_classes fixed ns len classes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, classLog, -, -⟩ := buildLayout_parts built
  obtain ⟨classMemory, one⟩ := built_memory built
  obtain ⟨highMemory, -⟩ := built_memory highBuilt
  have window : c.logMemory ≤ r.high.logMemory := (class_window hr has (fixed_rows_valid fixed).2.1).2.2.2.2.1
  have size : (l.placement LeanVM.Protocol.Verifier.memory0).variableCount = ((withRows lc ns).placement
                                                                               LeanVM.Protocol.Verifier.memory0).variableCount + (r.high.logMemory - c.logMemory) := by
    rw [hl]
    change (high.placement LeanVM.Protocol.Verifier.memory0).variableCount = _
    rw [highMemory, classMemory]
    omega
  let stock := stockBus.claims ++ LeanVM.Protocol.Verifier.tableColumnClaims (rowsAt w c.tableLogHeights ev)
  have rel : List.Forall₂ (ClaimReads w) (bus.claims ++ tableColumns ev) stock :=
    List.rel_append matchBus.claims (tableClaims_reads padded)
  obtain ⟨-, all, publicFront, claimsRead⟩ := (publicColumnsU_stock w base l (withRows lc ns) _ size
    (by rw [classMemory]; exact one) input _ stock rel t5).read publicRun holds.1
  obtain ⟨pub, rfl, pubFront⟩ := FrontRunU.unmap (fun _ _ h => List.append_cancel_left h) publicFront
  -- The points of the stock claims have the log-sizes of their columns.
  have tableFit : StockFit (withRows lc ns) (LeanVM.Protocol.Verifier.tableColumnClaims (rowsAt w c.tableLogHeights
                                                                                          ev)) := by
    intro d hd
    rw [tableClaims_fit _ _ padded heightsAt widths d hd, heightsEq]
  have publicFit : StockFit (withRows lc ns) pub := by
    obtain ⟨cells, units, scalars, -, -, -, front⟩ := pubFront
    exact publicInputPhase_fit (front [] [] {}) (classMemory.trans classLog.symm) (by rw [classLog]; exact one)
  refine ⟨stockBus, stockBus.claims ++ LeanVM.Protocol.Verifier.tableColumnClaims (rowsAt w c.tableLogHeights ev) ++
           pub,
    matchBus, padded, claimsRead, fun d hd p hp => ?_, ?_⟩
  · have fit := (List.mem_append.mp hd).elim (fun h => (List.mem_append.mp h).elim (busFit d) (tableFit d))
      (publicFit d)
    refine fit.trans (fixed_placed fixed ?_).1.symm
    change (withRows lc ns).placements[d.column]?.join = some p
    rw [hp]
    rfl
  · unfold stockFrontClaims
    exact busFront.bind (tablePhase.bind (pubFront.bind (FrontRunU.pure _ _ _)))

end VerifierCircuit.Proof
