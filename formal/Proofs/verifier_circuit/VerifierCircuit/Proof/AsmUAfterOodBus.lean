module

public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.BusPaddingBridge
public import VerifierCircuit.Proof.SwitchOneHotBridge
public import VerifierCircuit.Proof.StackUBusFit
public import VerifierCircuit.Proof.BusTableUForward
public import VerifierCircuit.Proof.BusTableUWidths
public import VerifierCircuit.Proof.BusTableUClaims
public import VerifierCircuit.Proof.BusTablePadded
public import VerifierCircuit.Proof.WalkOodUForward
public import VerifierCircuit.Proof.WalkForwardMiddle
import VerifierCircuit.Proof.WhirFrontBasisDimensions

/-! # The honest bus, table sumcheck and their claims of the walk of a range

Where the hints read the class `c` of the range, its placements and the bits of its row counts, the first part of the
walk after the out-of-domain sample (the text of `frontClaimsU`) replays the stock bus balance and table phase of the
stock layout of the class (`frontClaimsU_forward`). The layouts of the range and of the class come from
one bytecode, so their bus blocks have one shape (`buildLayout_shape`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors buildLayout)

private theorem floors_length : tableLogFloors.length = tables.length := by decide

/-- Two layouts built from one bytecode have bus blocks of one shape and one bytecode log. -/
theorem buildLayout_shape {code : List K} {m m' : Nat} {rows rows' : List Nat} {l l' : Layout}
    (built : buildLayout code m rows = some l) (built' : buildLayout code m' rows' = some l') :
    (l.push.map blockShape = l'.push.map blockShape ∧ l.pull.map blockShape = l'.pull.map blockShape ∧
      l.count.map blockShape = l'.count.map blockShape) ∧ l.logBytecode = l'.logBytecode := by
  obtain ⟨n, log, -, -, -, -, -, len, heights, -, -, bytecode, blocks⟩ := buildLayout_parts built
  obtain ⟨n', log', -, -, -, -, -, len', heights', -, -, bytecode', blocks'⟩ := buildLayout_parts built'
  obtain rfl : n = n' := Option.some.inj (log.symm.trans log')
  have hl : l.tableLogHeights.length = tables.length := by simp [heights, len, floors_length]
  have hl' : l'.tableLogHeights.length = tables.length := by simp [heights', len', floors_length]
  obtain ⟨push, pull, count⟩ := busBlocks_shape _ _ _ _ hl len hl' len'
  simp only [Prod.ext_iff] at blocks blocks'
  rw [blocks.1, blocks.2.1, blocks.2.2, blocks'.1, blocks'.2.1, blocks'.2.2]
  exact ⟨⟨push, pull, count⟩, bytecode.trans bytecode'.symm⟩

/-- Each row count is at most two to the height of its class. -/
theorem rowHeights_fit (ns : List Nat) (len : ns.length = tables.length) :
    List.Forall₂ (fun n k => n ≤ 2 ^ k) ns (rowHeights ns) := by
  have fs : ns.length = tableLogFloors.length := len.trans floors_length.symm
  unfold rowHeights
  generalize tableLogFloors = floors at fs
  clear len
  induction ns generalizing floors with
  | nil => exact .nil
  | cons n ns ih =>
    cases floors with
    | nil => simp at fs
    | cons f floors => exact .cons ((log2Ceil_le _ _).mp (le_max_left _ _)) (ih floors (by simpa using fs))

/-- The bus depth of a layout with other row counts is the bus depth of the layout. -/
theorem busDepth_withRows (l : Layout) (ns : List Nat) :
    busDepth (withRows l ns) = (LeanVM.Protocol.Verifier.busLayout [0, 1, l.logMemory, l.logBytecode] l.push).depth := by
  simp only [busDepth, withRows, busLayout_rows]

private theorem ForwardU.ofReady {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : Ready t s → ForwardU s t f p B R) :
    ForwardU s t f p B R :=
  ⟨fun sync run => (h sync.ready).replay sync run⟩

/-- Where the hints read the class `c` of the range, its placements and the bits of its row counts, the bus, the table
sumcheck and their claims of the walk of a range replay the stock ones of the class. -/
theorem frontClaimsU_forward {s : Builder} (t : Transcript) (reads : t.reads = true) {code : List K}
    {r : Universal.Range} {l : Layout} (hl : r.layout code = some l) {c : Shape} {lc : Layout} {ns : List Nat}
    (has : r.has c = true) (fixed : c.layout code = some lc) (len : ns.length = tables.length)
    (classes : rowHeights ns = c.tableLogHeights) {counts : Universal.Counts} {placements : Universal.Placements}
    {rows : List (List Val)} {input : Digest} {digest : Digest256}
    (tops : ∀ o ∈ counts.heights, o.high ≤ counts.stacking.depth.high) (hi : Bounded input s)
    (hcounts : CountsBound counts s) (hp : PlacementsBound placements s)
    (selectorsFit : SelectorsFit placements counts.stacking.depth.high) (hrows : ∀ row ∈ rows, ListBound row s)
    (named : ∀ w, Agrees w s → input.map w = digest ∧ CountsRead w counts c lc ∧
      (∃ value, PlacementsReads w value placements (withRows lc ns)) ∧
      rows.map (List.map (eval w)) = List.zipWith (fun o n => padBits n o.high) counts.heights ns) :
    ForwardU s t (do
        let bus ← Universal.verifyBusBalance l counts placements rows input
        let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
        let ev ← Universal.tableSumcheck tables counts bus.forms fp bus.point (← dot fp bus.totals)
        return (bus, ev, bus.claims ++ tableColumns ev))
      (do
        let bus ← LeanVM.Protocol.Verifier.verifyBusBalance (withRows lc ns) digest
        let ev ← LeanVM.Protocol.Verifier.tablePhase (withRows lc ns) bus
        return (bus, ev, bus.claims ++ LeanVM.Protocol.Verifier.tableColumnClaims ev))
      (fun f b => BusBound f.1 b ∧ RowsBound f.2.1 b ∧ f.2.1.map (·.2.length) = LeanVM.Protocol.Verifier.tableWidths ∧
        ColumnsBound f.2.2 b)
      (fun w f g => BusMatchesU w f.1 g.1 ∧ rowsAt w c.tableLogHeights f.2.1 = g.2.1 ∧
        PaddedRows w counts.heights c.tableLogHeights f.2.1 ∧ List.Forall₂ (ClaimReads w) f.2.2 g.2.2) := by
  have built : buildLayout code c.logMemory ns = some (withRows lc ns) := layout_of_row_classes fixed ns len classes
  obtain ⟨-, heights, -, -⟩ := fixed_facts fixed
  have heights' : (withRows lc ns).tableLogHeights = c.tableLogHeights := heights
  have count : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨-, -, -, -, high, highBuilt, lEq⟩ := range_layout_facts hl
  obtain ⟨shape, bytecode⟩ := buildLayout_shape highBuilt built
  obtain ⟨_, -, -, -, -, -, -, -, -, -, memory, -, -⟩ := buildLayout_parts built
  have depth := busDepth_withRows lc ns
  have countsLength : counts.heights.length = tables.length :=
    ((named (hints s) fun _ _ => rfl).2.1.2.1.length_eq).trans count
  have heightsAt (w : Word → UInt64) (hw : Agrees w s) : List.Forall₂ (OneHotAt w) counts.heights c.tableLogHeights :=
    (forall₂_oneHotReads_iff_oneHotAt w _ _).mp (named w hw).2.1.2.1
  have bus := verifyBusBalanceU_forward (s := s) t reads (selectorReadsFit (withRows lc ns) built
    counts.stacking.depth.high) l counts (selectorReplay counts.stacking.depth.high) placements rows hrows
    hcounts.2.2.2.2.2.1 hcounts.1 (fun o ho => hcounts.2.1 o ho) tops ⟨hp, selectorsFit⟩ ns
    ((congrArg List.length heights').trans count) len (built_bus_blocks built) (lEq ▸ shape) (lEq ▸ bytecode)
    (heights' ▸ classes ▸ rowHeights_fit ns len)
    (fun w hw => by
      obtain ⟨-, countsRead, placed, bits⟩ := named w hw
      refine ⟨depth ▸ (oneHotReads_iff_oneHotAt w _ _).mp countsRead.2.2.2.2.2,
        memory ▸ (oneHotReads_iff_oneHotAt w _ _).mp countsRead.1, placed, heights' ▸ heightsAt w hw, ?_⟩
      simpa only [padBits_eq_rowBits] using bits)
    input digest hi (fun w hw => (named w hw).1)
  unfold LeanVM.Protocol.Verifier.tablePhase
  refine bus.bind fun bus u b a pre ⟨hb, widths, totals⟩ busNames => ForwardU.ofReady fun ready => ?_
  rw [program_bind_assoc]
  refine ((sample_forward b u).toU KeepsUnits.sample).bindRun fun x u₁ b₁ x' run₁ pre₁ hx vx => ?_
  have empty := (sample_pending.run run₁ ready.2).1
  let scale := LeanVM.Protocol.Verifier.powers x' LeanVM.Protocol.Verifier.nTrees
  refine (ForwardU.lift (powers x LeanVM.Protocol.Verifier.nTrees) scale (R := fun w xs y => xs.map (eval w) = y)
    (fun hs => powers_sized_replay hs x hx _) fun w base hw => by
      simpa only [scale, vx w hw] using powers_reads w base x LeanVM.Protocol.Verifier.nTrees).recordKeep
    fun fp b₂ pre₂ ⟨hfp, nfp⟩ vfp => ?_
  have fpCount : fp.length = 3 := nfp
  refine (ForwardU.lift (dot fp bus.totals) (LeanVM.Protocol.Verifier.dot scale a.totals)
    (R := fun w v y => eval w v = y)
    (fun hs => dot_replay hs _ _ hfp (listBound_grow hb.totals (pre₁.size.trans pre₂.size)) (fpCount.trans totals.symm))
    fun w base hw => by
      simpa only [vfp w hw, (busNames w (pre₁.agrees w (pre₂.agrees w hw))).totals] using
        dot_reads w base fp bus.totals).recordKeep fun y b₃ pre₃ hy vy => ?_
  have mid₃ := pre₁.trans (pre₂.trans pre₃)
  have back₃ := pre.trans mid₃
  have table := tableSumcheckU_forward (s := b₃) u₁ empty counts bus.forms fp bus.point y
    c.tableLogHeights a.forms scale (a.point ++ List.replicate (bus.point.length - a.point.length) 0)
    (LeanVM.Protocol.Verifier.dot scale a.totals)
    (fun w hw => heightsAt w (back₃.agrees w hw)) (fun w hw => (busNames w (mid₃.agrees w hw)).forms) countsLength
    (by rw [fpCount]; exact widths)
    (fun o ho x hx => valBound_grow (hcounts.2.1 o ho x hx) back₃.size) (hb.forms.grow mid₃.size)
    (listBound_grow hb.point mid₃.size) (listBound_grow hfp pre₃.size) hy
    (fun w hw => vfp w (pre₃.agrees w hw))
    (fun w hw => (busNames w (mid₃.agrees w hw)).point.2) vy
  rw [tableSumcheck_padded] at table
  rw [heights']
  refine table.bindRun fun ev v d z runT preT hev evNames => ?_
  have evWidths := (tableSumcheckU_widths counts _ _ _ _ countsLength).run runT
  have midT := mid₃.trans preT
  exact ForwardU.pure (bus, ev, bus.claims ++ tableColumns ev)
    (a, z, a.claims ++ LeanVM.Protocol.Verifier.tableColumnClaims z)
    ⟨hb.grow midT.size, hev, evWidths, fun x hx => (List.mem_append.mp hx).elim
      (fun h => ⟨listBound_grow (hb.claims x h).1 midT.size, valBound_grow (hb.claims x h).2 midT.size⟩)
      (tableColumns_bound ev hev x)⟩
    fun w hw => ⟨busNames w (midT.agrees w hw), (evNames w hw).1, (evNames w hw).2,
      List.rel_append (busNames w (midT.agrees w hw)).claims
        (by rw [← (evNames w hw).1]; exact tableClaims_reads (evNames w hw).2)⟩

end VerifierCircuit.Proof
