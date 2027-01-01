module

public import VerifierCircuit.Proof.WhirLevelULadderOf
public import VerifierCircuit.Proof.AsmUCheckedFront
public import VerifierCircuit.Proof.AsmUCheckedKeccak
public import VerifierCircuit.Proof.AsmUCheckedTail
public import VerifierCircuit.Proof.SizesUAnnouncedStacking
public import VerifierCircuit.Proof.FinishUPortsOrder
public import VerifierCircuit.Proof.AsmUCheckedRoot
public import VerifierCircuit.Proof.ComposeHonestStart
import Batteries.Control.Lemmas

/-! # The extract direction of the walk of a range

A satisfying assignment of the recorded walk of a range reads a class of the range, and the stock front program of that
class runs over the active front words to a stock boundary that the opening of the walk reads (`OpeningInputU`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables opKeccak)
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)
open LeanPCS.Security.Middle (Input digest)

/-- The bytes of the active front words of a front trace. -/
def frontBytesU (w : Word → UInt64) (f : FrontTraceU) : Bytes :=
  frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList)

/-- The values that the stock interpreter and the circuit share at the entry to WHIR, at the class `c` of the ladder
that the witness reads (the twin of `OpeningInput`). -/
structure OpeningInputU (f : FrontTraceU) (w : Word → UInt64) (cut : StockBoundary) (mid : VerifierProgramState) :
    Prop where
  sponge : mid.sponge = readSponge w f.transcript.sponge
  config : ∃ (c : Universal.Whir.Config) (lanes : Nat), c.logN = cut.logN ∧
    Spec.Verifier.Whir.ladder cut.logN cut.rate = some c.levels ∧ LadderReads w f.result.opening.ladder c ∧
    OneHotReads w f.result.opening.ladder.lanes lanes ∧ lanes ≤ 2 ^ c.folds[0]! ∧
    mid.roots = [(f.result.opening.root.map w,classHeight c 0,classLeaf c 0,lanes)]
  target : cut.target = eval w f.result.opening.target
  basis : WeightReadsAtU w f.result.opening.ladder.stack.high cut.logN f.result.opening.basis cut.basis

/-- The bounds of the opening that the extract direction of WHIR on the pool takes (`verifyWhir_keptU`). -/
structure OpeningBoundU (res : Universal.WalkResult) (b : Builder) : Prop where
  target : ValBound res.opening.target b
  root : Bounded res.opening.root b
  cells : LadderCells res.opening.ladder b
  shape : LadderShape res.opening.ladder
  lanes : ∀ top, res.opening.ladder.top = some top → res.opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!
  basis : ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q →
    Checked q (res.opening.basis pt) ValBound (fun _ _ => True)
  point : ∀ p ∈ res.bytecodePoint, Bounded p b
  value : Bounded res.bytecodeValue b

/-- The stock front program of the class that `w` reads runs over the active front words of the walk to a boundary
that the opening of the walk reads (the twin of `FullFront`). -/
def FullFrontU (w : Word → UInt64) (t u : Transcript) (code : List K) (input : Digest) (res : Universal.WalkResult) :
    Prop :=
  ∃ (cut : StockBoundary) (c : Universal.Whir.Config) (lanes : Nat) (cells : List Word)
    (units : List (Nat × Nat × Val)) (scalars : List E),
    c.logN = cut.logN ∧ Spec.Verifier.Whir.ladder cut.logN cut.rate = some c.levels ∧
    LadderReads w res.opening.ladder c ∧ OneHotReads w res.opening.ladder.lanes lanes ∧ lanes ≤ 2 ^ c.folds[0]! ∧
    cut.target = eval w res.opening.target ∧
    WeightReadsAtU w res.opening.ladder.stack.high cut.logN res.opening.basis cut.basis ∧
    cut.claim = ⟨res.bytecodePoint.map (readExt w),readExt w res.bytecodeValue⟩ ∧
    u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
    (∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size) ∧
    ∀ rest roots log, stockRun (stockFront code (input.map w))
        (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
      some (cut,stockState w u rest (roots ++ [(res.opening.root.map w,classHeight c 0,classLeaf c 0,lanes)])
        {log with scalars := log.scalars ++ scalars})

/-- The stock front program after the out-of-domain sample, word for word as `stockFront` has it. -/
def stockAfterOod (layout : Layout) (rate : Nat) (input : Digest256) (ood : Spec.Verifier.StackClaim) :
    VerifierProgram StockBoundary := do
  let bus ← Spec.Verifier.verifyBusBalance layout
  let ev ← Spec.Verifier.tablePhase layout bus
  let cs := bus.claims ++ Spec.Verifier.tableColumnClaims ev
  let pub ← Spec.Verifier.publicInputPhase layout input
  let (o,slices) ← Spec.Verifier.keccakPhase layout ev
  let (target,weight) ← Spec.Verifier.ringSwitch o slices
  let claims := Spec.Verifier.ringSwitchClaim layout target weight :: (cs ++ pub).filterMap (·.onStack layout) ++ [ood]
  let (target,basis) ← stockBatch claims
  return ⟨layout.stackLog,rate,target,basis,layout.bytecode,⟨bus.bytecodePoint,bus.bytecodeValue⟩⟩

/-- The stock front program is the sizes, the root, the out-of-domain sample and `stockAfterOod`. -/
theorem stockFront_afterOod (code : List K) (input : Digest256) : stockFront code input = (do
    let (layout,rate) ← Spec.Verifier.readAnnouncedSizes code
    Spec.Verifier.commitStack layout.stackLog rate layout.stackLanes
    let ood ← Spec.Verifier.readOod layout.stackLog
    stockAfterOod layout rate input ood) := by
  rfl

/-- The walk of a range after the out-of-domain sample, word for word as `Universal.walk` has it. -/
def afterOodU (l : Layout) (counts : Universal.Counts) (placements : Universal.Placements)
    (rows : List (List Val)) (input root : Digest) (ood : StackClaim) : Walk Universal.WalkResult := do
  let bus ← Universal.verifyBusBalance l counts placements rows
  let nc := (tables.map (·.nConstraints)).sum
  let xi ← powers (← Transcript.sample) (nc + 3)
  let (cp, fp) := xi.splitAt nc
  let ev ← Universal.tableSumcheck tables counts bus.forms cp fp bus.point (← dot fp bus.totals)
  let mut claims := bus.claims ++ (Spec.Verifier.globalColumnBases.zip ev).flatMap fun (base, pt, vs) =>
    vs.zipIdx.map fun (v,k) => ⟨base + k, pt, v⟩
  let c ← Transcript.sample
  let pt := c :: List.replicate ((l.placement Spec.Verifier.memory0).variableCount - 1) (.constant 0)
  let w := input.map Val.ofWord
  let z := Val.constant 0
  for ((a, b), col) in [(w[0],w[2]), (w[1],w[3]), (z,z)].zipIdx do
    claims := claims ++ [⟨col, pt, ← multilinearEval [a,b] [c]⟩]
  let (point, vs) := ev[opKeccak]!
  let ((out, ov), ins, iv) ← keccakClaims ((vs.drop Spec.Verifier.keccakOut).take Spec.Verifier.keccakOutputWords)
    ((vs.drop Spec.Verifier.keccakInw).take Spec.Verifier.keccakInputWords)
  let some height := counts.heights[opKeccak]? | failure
  let (kpt, slices) ← Universal.KeccakGkr.verifyKeccak height l.tableLogHeights[opKeccak]! point out ov ins iv
  let (target, weight) ← Universal.ringSwitch kpt slices height
  claims := claims.filter (placements.commits ·.column)
  let (ood, oodValue) := ood
  let values := [target] ++ claims.map (·.value) ++ [oodValue]
  let expose := fun (v : Val) => do
    let limbs ← v.limbs
    for w in limbs do Word.expose w
    return limbs
  let bytecodePoint ← liftM (bus.bytecodePoint.mapM expose)
  let bytecodeValue ← expose bus.bytecodeValue
  guard (values.length ≤ Spec.Verifier.maxStackedClaims)
  let scales ← powers (← Transcript.sample) values.length
  let target ← dot scales values
  let basis := fun x => do
    let shared ← placements.atStack x
    let first ← (← placements.above Spec.Verifier.qkeccak shared).mul (← weight x)
    dot scales ([first] ++ (← placements.onStack claims shared) ++ [← ood x])
  return ⟨⟨root, counts.ladder, target, basis⟩, bytecodePoint, bytecodeValue⟩

/-- The walk of a range is the sizes, the placements, the root, the out-of-domain sample and `afterOodU`. -/
theorem walkU_split (l : Layout) (r : Universal.Range) (input : Digest) : Universal.walk l r input = (do
    let (counts, rows) ← Universal.readAnnounced l r
    let placements ← (liftM (Universal.Placements.new counts.stacking l) : Walk _)
    let root ← Transcript.nextDigest
    let ood ← Universal.readOod counts.stacking.stack
    afterOodU l counts placements rows input root ood) := by
  rfl

private theorem walk_failure_bind {α β : Type} (g : α → Walk β) : ((failure : Walk α) >>= g) = failure := by
  refine StateT.ext fun t => StateT.ext fun s => ?_
  simp only [StateT.run_bind, StateT.run_failure, Option.failure_eq_none]
  rfl

/-- The walk after the out-of-domain sample is the front claims, the Keccak reduction with the ring switch, and the
stacked batch. -/
theorem afterOodU_split (l : Layout) (counts : Universal.Counts) (placements : Universal.Placements)
    (rows : List (List Val)) (input root : Digest) (ood : StackClaim) :
    afterOodU l counts placements rows input root ood = (do
      let (bus, ev, claims) ← frontClaimsU l counts placements rows input
      let ring ← keccakRingU l counts ev
      batchTailU counts placements root bus claims ring ood) := by
  simp only [afterOodU, frontClaimsU, keccakRingU, batchTailU, publicColumns, tableColumns, bind_assoc, pure_bind]
  cases counts.heights[opKeccak]? with
  | none => simp only [walk_failure_bind]
  | some height => simp only [bind_assoc]

/-- The stock program after the out-of-domain sample is the stock front claims, the Keccak phase with the ring
switch, and the stock batch. -/
theorem stockAfterOod_split (lc : Layout) (rate : Nat) (input : Digest256) (ood : Spec.Verifier.StackClaim) :
    stockAfterOod lc rate input ood = (do
      let (bus, ev, claims) ← stockFrontClaims lc input
      let ring ← (do
        let (o, slices) ← Spec.Verifier.keccakPhase lc ev
        Spec.Verifier.ringSwitch o slices)
      stockBatchTail lc rate bus claims ring ood) := by
  simp only [stockAfterOod, stockFrontClaims, stockBatchTail, stock_bind_assoc, program_pure_bind,
    List.append_assoc]

theorem CountsBound.grow {counts : Universal.Counts} {s b : Builder} (h : CountsBound counts s)
    (g : s.values.size ≤ b.values.size) : CountsBound counts b :=
  ⟨h.1.grow g, fun o ho => (h.2.1 o ho).grow g, h.2.2.1.grow g, h.2.2.2.grow g⟩

/-- The middle and the end of the walk of a range read as the stock program of the class after its out-of-domain
sample (the twin of `afterRoot_at` without the root and the sample). -/
theorem afterOodU_stock {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    {r : Universal.Range} {code : List K} {l : Layout} (hr : r.layout code = some l)
    {counts : Universal.Counts} {placements : Universal.Placements} {rows : List (List Val)} {input root : Digest}
    {ood : StackClaim} {z : List Val} (hi : Bounded input s) (hc : CountsBound counts s)
    (hp : PlacementsBound placements s) (hrows : ∀ row ∈ rows, ListBound row s) (hood : ValBound ood.2 s)
    (oodPoint : ood.1 = eqEval z) (hz : ListBound z s) (facts : AnnouncedRunFacts l (counts, rows))
    {res : Universal.WalkResult} (run : ((afterOodU l counts placements rows input root ood).run t).run s =
      some ((res,u),b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ ValBound res.opening.target b ∧
      (∀ p ∈ res.bytecodePoint, Bounded p b) ∧ Bounded res.bytecodeValue b ∧ BasisChecked res.opening.basis b ∧
      res.opening.root = root ∧ res.opening.ladder = counts.ladder ∧
      ∀ w, BaseWords w → Holds w b → Holds w s ∧
        ∀ (c : Shape) (lc : Layout) (ns : List Nat) (value : Universal.Source → Nat)
          (oodStock : Spec.Verifier.StackClaim),
          r.has c = true → c.layout code = some lc → ns.length = tables.length → rowHeights ns = c.tableLogHeights →
          CountsRead w counts c lc → PlacementsReads w value placements (withRows lc ns) →
          rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns →
          WeightReadsU w lc.stackLog ood.1 oodStock.1 → eval w ood.2 = oodStock.2 →
          ∃ cut : StockBoundary, cut.logN = lc.stackLog ∧ cut.rate = c.logInvRate ∧
            cut.target = eval w res.opening.target ∧
            WeightReadsAtU w counts.stacking.stack.high cut.logN res.opening.basis cut.basis ∧
            cut.claim = ⟨res.bytecodePoint.map (readExt w),readExt w res.bytecodeValue⟩ ∧
            FrontRunU w t u (stockAfterOod (withRows lc ns) c.logInvRate (input.map w) oodStock) cut := by
  rw [afterOodU_split] at run
  obtain ⟨⟨bus,ev,claims⟩,t1,s1,frontRun,run⟩ := Pins.Front.walk_bind run
  obtain ⟨ring,t2,s2,ringRun,tailRun⟩ := Pins.Front.walk_bind run
  obtain ⟨a1,g1,r1,busBound,evBound,claimsBound,-,widths,-,frontLaw⟩ :=
    frontClaimsU_stock hs ht hr hi hc hp hrows facts.count frontRun
  obtain ⟨a2,g2,r2,ringBound,ringBasis,ringLaw⟩ :=
    keccakRingU_stock a1 r1 hr (hc.grow g1) evBound widths facts.keccak facts.keccakFits ringRun
  have g12 := g1.trans g2
  obtain ⟨a3,g3,r3,targetBound,pointBound,valueBound,basisBound,rootEq,ladderEq,tailLaw⟩ :=
    batchTailU_stock a2 r2 (hp.grow g12) (busBound.grow g2) (claimsBound.grow g2) ringBound ringBasis
      (valBound_grow hood g12) oodPoint (listBound_grow hz g12) tailRun
  refine ⟨a3,g12.trans g3,r3,targetBound,pointBound,valueBound,basisBound,rootEq,ladderEq,fun w base holds => ?_⟩
  obtain ⟨holds2,tailRead⟩ := tailLaw w base holds
  obtain ⟨holds1,ringRead⟩ := ringLaw w base holds2
  obtain ⟨holds0,frontRead⟩ := frontLaw w base holds1
  refine ⟨holds0,fun c lc ns value oodStock has fixed len classes countsRead placeReads bits oodReads oodValue => ?_⟩
  obtain ⟨stockBus,stockClaims,busMatch,padded,rel,lengths,frontStock⟩ :=
    frontRead c lc ns value has fixed len classes countsRead placeReads bits
  obtain ⟨stockRing,length,ringReads,fits,ringTake,ringStock⟩ :=
    ringRead c lc ns has fixed len classes countsRead padded
  obtain ⟨cut,logN,rate,target,basis,claim,tailStock⟩ :=
    tailRead code c.logMemory ns (withRows lc ns) c.logInvRate value stockBus stockClaims stockRing length
      counts.stacking.stack.high oodStock (layout_of_row_classes fixed ns len classes) placeReads busMatch rel
      lengths ringReads fits ringTake oodReads oodValue
  refine ⟨cut,logN,rate,target,basis,claim,?_⟩
  rw [stockAfterOod_split]
  exact frontStock.bind (ringStock.bind tailStock)

/-- The extract direction of the walk of a range (the twin of `walk_stock`). A satisfying assignment reads a class of
the range, and the stock front program of the class runs over the active front words to the boundary that the
opening of the walk reads. -/
theorem walkU_stock {s b : Builder} {t u : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (h : BaseWords w) {r : Universal.Range} {code : List K} {l : Layout} {cap : Nat}
    (hc : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
      (input : Digest) (hi : Bounded input s) {res : Universal.WalkResult}
    (run : ((Universal.walk l r input).run t).run s = some ((res,u),b)) :
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ OpeningBoundU res b ∧
      (Holds w b → Holds w s ∧ FullFrontU w t u code input res) := by
  rw [walkU_split] at run
  obtain ⟨⟨counts,rows⟩,u₁,b₁,sizesRun,run⟩ := Pins.Front.walk_bind run
  obtain ⟨placements,u₂,b₂,placeRun,run⟩ := Pins.Front.walk_bind run
  obtain ⟨root,u₃,b₃,rootRun,run⟩ := Pins.Front.walk_bind run
  obtain ⟨ood,u₄,b₄,oodRun,afterRun⟩ := Pins.Front.walk_bind run
  -- T1 the sizes, with the facts of the run and the units.
  obtain ⟨a₁,g₁,r₁,countsBound,ladderBound,rowsBound,sizesLaw⟩ :=
    readAnnouncedU_blocks ladderOf_ladderChecked hr hs ht sizesRun
  have facts := (readAnnouncedU_runFacts hc hr).run sizesRun
  have sizesUnits := ((KeepsUnits.readAnnounced l r).run sizesRun).1
  -- T2 the placements.
  have stacking := (readAnnouncedU_stackingFacts hc hr).run sizesRun
  obtain ⟨placed,rfl⟩ := Pins.Front.lift_run placeRun
  obtain ⟨a₂,g₂,placeBound,placeLaw⟩ := (placements_checked a₁ counts.stacking l countsBound.2.2.2
    stacking.stackTop stacking.depthTop stacking.kappaWithin stacking.alone).check placed
  -- T3 the root.
  obtain ⟨a₃,e₃,r₃,rootBound⟩ := (frontDigest_stage a₂ (r₁.grow g₂)).partialStage.run rootRun
  have rootUnits := (KeepsUnits.nextDigest.run rootRun).1
  -- T4 the out-of-domain sample, at each stack log.
  have g₁₃ : b₁.values.size ≤ b₃.values.size := g₂.trans e₃.size
  have stackBound := countsBound.2.2.2.1.grow g₁₃
  have oodAt := fun n => readOodU_at a₃ r₃ h counts.stacking.stack n stackBound oodRun
  obtain ⟨a₄,g₄,r₄,oodBound,-⟩ := oodAt 0
  obtain ⟨z,zBound,oodPoint⟩ : ∃ z, ListBound z b₄ ∧ ood.1 = eqEval z := by
    rw [readOod_point] at oodRun
    obtain ⟨q,u',b',pointRun,last⟩ := Pins.Front.walk_bind oodRun
    obtain ⟨-,-,-,⟨zBound,-⟩,-⟩ := (oodPoint_at a₃ r₃ h counts.stacking.stack 0 stackBound).check pointRun
    cases last
    exact ⟨q.1,zBound,rfl⟩
  -- T5 to T11 the rest of the walk.
  have g₁₄ := g₁₃.trans g₄
  obtain ⟨a₅,g₅,r₅,targetBound,pointBound,valueBound,basisBound,rootEq,ladderEq,afterLaw⟩ :=
    afterOodU_stock a₄ r₄ hr (fun i hit => (hi i hit).trans_le (g₁.trans g₁₄)) (CountsBound.grow countsBound g₁₄)
      (placeBound.grow (e₃.size.trans g₄)) (fun row hrow => listBound_grow (rowsBound row hrow) g₁₄) oodBound
      oodPoint zBound facts afterRun
  -- T13 the bounds of the opening.
  have g₁₅ := g₁₄.trans g₅
  have ladderCells := ladderBound.1
  refine ⟨a₅,g₁.trans g₁₅,r₅,⟨targetBound,?_,?_,ladderEq ▸ ladderBound.2,?_,basisBound,pointBound,valueBound⟩,
    fun holds => ?_⟩
  · rw [rootEq]; exact fun i hit => (rootBound i hit).trans_le (g₄.trans g₅)
  · rw [ladderEq]
    exact ⟨ladderCells.1.grow g₁₅,ladderCells.2.1.grow g₁₅,ladderCells.2.2.1.grow g₁₅,
      fun slot mem => (ladderCells.2.2.2.1 slot mem).grow g₁₅,listBound_grow ladderCells.2.2.2.2 g₁₅⟩
  · rw [ladderEq]; exact ladderBound.2.lanes_fits facts.lanes.2.2
  -- The witness reads back to the start and gives the class of the sizes.
  obtain ⟨holds₄,afterRead⟩ := afterLaw w h holds
  obtain ⟨holds₃,-⟩ := (oodAt 0).2.2.2.2 holds₄
  have holds₂ : Holds w b₂ :=
    ⟨((nextDigest_stock w h.zero h.oneExt u₂ 0 0 0).read rootRun holds₃.1).1,(e₃.copies w).mp holds₃.2⟩
  obtain ⟨holds₁,placeReads⟩ := placeLaw w h holds₂
  obtain ⟨holds₀,c,lc,ns,has,fixed,-,len,classes,countsRead,countsBlocks,ladderReads,bits,sizesFront⟩ :=
    sizesLaw w h holds₁
  refine ⟨holds₀,?_⟩
  -- T2 the placements read as the stock placements of the class.
  obtain ⟨heights,a,as',lad⟩ := recordedLayout fixed
  have built := layout_of_row_classes fixed ns len classes
  obtain ⟨-,-,-,-,highLayout,highBuilt,highEq⟩ := range_layout_facts hr
  have bytecode : (withRows lc ns).logBytecode = l.logBytecode := by
    obtain ⟨n₁,h₁,-,-,-,-,-,-,-,-,-,e₁,-⟩ := buildLayout_parts built
    obtain ⟨n₂,h₂,-,-,-,-,-,-,-,-,-,e₂,-⟩ := buildLayout_parts highBuilt
    rw [highEq, e₁, Option.some.inj (h₁.symm.trans h₂)]
    exact e₂.symm
  have lengths : l.push.length = (withRows lc ns).push.length ∧ l.count.length = (withRows lc ns).count.length := by
    have lengths := busLengths_of_built highBuilt built; rw [highEq]; exact lengths
  have reads := placeReads _ _ (countsBlocks ns (withRows lc ns) built bytecode heights) (slotsFollow_of_built built)
    lengths.1 lengths.2
  -- T4 at the stack log of the class, then T5 to T11.
  obtain ⟨oodStock,oodFront,oodReads,oodValue⟩ := ((oodAt lc.stackLog).2.2.2.2 holds₄).2 countsRead.2.2.2.1
  obtain ⟨cut,logN,rate,target,basis,claim,afterFront⟩ :=
    afterRead c lc ns _ oodStock has fixed len classes countsRead reads bits oodReads oodValue
  -- T12 the ladder of the class and its lanes.
  obtain ⟨levels,ladderAt,-,ladderReadsAt⟩ := ladderReads.2.2.2 lc.stackLog c.logInvRate countsRead.2.2.2.1
    countsRead.2.2.1
  rw [lad] at ladderAt
  cases ladderAt
  let c' : Universal.Whir.Config := ⟨lc.stackLog, a :: as'⟩
  have lanesFit : lc.stackLanes ≤ 2 ^ c'.folds[0]! := by
    change lc.stackLanes ≤ 2 ^ a.fold
    rw [ladder_head_fold lad]
    exact countsRead.2.2.2.2.1.high.trans (ladderReads.2.2.1 ▸ facts.lanes.2.1)
  -- T3 the root, read at the first level of the class.
  have commit : Spec.Verifier.commitStack (withRows lc ns).stackLog c.logInvRate (withRows lc ns).stackLanes =
      VerifierProgram.readCommitment (classHeight c' 0) (classLeaf c' 0) lc.stackLanes := by
    rw [show classLeaf c' 0 = 2 ^ a.fold from Nat.one_mul _]
    change Spec.Verifier.commitStack lc.stackLog c.logInvRate lc.stackLanes = _
    simp only [Spec.Verifier.commitStack, lad, Spec.Verifier.liftOption]
    rfl
  obtain ⟨-,rootFront,rootStock⟩ := (nextDigest_stock w h.zero h.oneExt u₂ (classHeight c' 0) (classLeaf c' 0)
    lc.stackLanes).read rootRun holds₃.1
  obtain ⟨cells,units,scalars,front,unitsEq,within,stock⟩ := stockFront_root (code := code)
    (tail := fun layout rate => stockAfterOod layout rate (input.map w))
    (e := (root.map w,classHeight c' 0,classLeaf c' 0,lc.stackLanes)) sizesFront (rootUnits.trans sizesUnits)
    rootFront (fun rest roots log => by rw [commit]; exact rootStock rest roots log) (oodFront.bind afterFront)
  unfold FullFrontU
  rw [ladderEq, ladderReads.1, ladderReads.2.2.1, rootEq]
  exact ⟨cut,c',lc.stackLanes,cells,units,scalars,logN.symm,by rw [logN, rate]; exact lad,ladderReadsAt,
    countsRead.2.2.2.2.1,lanesFit,target,basis,claim,front,unitsEq,within,stock⟩

/-- The extract direction of the recorded front of a range (the twin of `recordedFront_extract`). -/
theorem recordedFrontU_extract {l r code i u f} {cap : Nat} (capacity : Universal.Range.ofCapacity code cap = some r)
    (layout : r.layout code = some l)
    (front : recordedFrontU l r code i u f) {w : Word → UInt64} (base : BaseWords w)
    (holds : Holds w f.builder) (pub : Input)
    (input : (f.builder.circuit.ports.toList.take 4).map w = inputWords pub) (rest : Bytes) :
    ∃ cut mid, stockRun (stockFront code (digest pub)) (initialStock code (digest pub) (frontBytesU w f ++ rest)) =
        some (cut,mid) ∧
      mid.proof = rest ∧ OpeningInputU f w cut mid ∧
      cut.claim = ⟨f.result.bytecodePoint.map (readExt w),readExt w f.result.bytecodeValue⟩ := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pubRun,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seedRun,walkRun⟩ := Option.bind_eq_some_iff.mp run
  -- E1 the ports of the walk are the four input ports, then the bytecode point and value (`walkU_port_order`).
  obtain ⟨ws',b',t',a',pub',seed',-,-,-,four,-⟩ := honest_front_start code i u
  rw [pubRun] at pub'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pub')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seedRun.symm.trans seed'))
  have seeds : PortsKept (Transcript.new u (Spec.Verifier.fiatShamirIv code) ws) := by
    unfold Transcript.new Sponge.new; repeat port_step
  have ports : b.circuit.ports.toList = f.builder.circuit.ports.toList.take 4 := by
    rw [walkU_port_order walkRun]
    unfold publicPortList
    rw [← four, ← Array.length_toList, List.take_left, (show KeepsPorts _ from seeds).eq seedRun]
  -- E2 the start of the walk.
  obtain ⟨alloc,ready,bounded,empty,init⟩ := initial_prefix pubRun seedRun ports
  -- E3 the walk.
  obtain ⟨-,-,-,-,read⟩ := walkU_stock alloc ready w base capacity layout ws bounded walkRun
  obtain ⟨back,cut,c,lanes,cells,units,scalars,logN,ladder,ladderReads,lanesRead,lanesFit,target,basis,claim,frontEq,
    unitsEq,-,stock⟩ := read holds
  -- E4 the seed has no front word and no unit, so the active words from 0 are those of the walk.
  obtain ⟨words,seed⟩ := init w base back pub input
  have noUnits : t.units.toList = [] := by
    change ((Sponge.new _ ws).run b).bind _ = _ at seedRun
    obtain ⟨⟨sp,d⟩,-,eq⟩ := Option.bind_eq_some_iff.mp seedRun
    cases eq
    rfl
  have size : t.front.size = 0 := by simpa using congrArg List.length empty
  simp only [empty,noUnits,List.nil_append] at frontEq unitsEq
  let mid := stockState w f.transcript rest [(f.result.opening.root.map w,classHeight c 0,classLeaf c 0,lanes)]
    {scalars := scalars}
  have initialEq : stockState w t (frontBytesU w f ++ rest) [] {} =
      initialStock code (digest pub) (frontBytesU w f ++ rest) := by
    change VerifierProgramState.mk _ _ _ _ = _; rw [seed]; rfl
  have execution := stock rest [] {}
  rw [size, words, ← frontEq, ← unitsEq] at execution
  change stockRun _ (stockState w t (frontBytesU w f ++ rest) [] {}) = _ at execution
  rw [initialEq] at execution
  refine ⟨cut,mid,by simpa [mid] using execution,rfl,⟨rfl,⟨c,lanes,logN,ladder,ladderReads,lanesRead,lanesFit,rfl⟩,
    target,basis⟩,claim⟩

end VerifierCircuit.Proof
