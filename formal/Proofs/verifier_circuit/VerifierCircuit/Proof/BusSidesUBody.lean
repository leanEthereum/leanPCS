module

public import VerifierCircuit.Proof.BusSidesUSide
public import VerifierCircuit.Proof.BusSidesUZeros
public import VerifierCircuit.Proof.BusBalanceBounds

/-! # The body of the bus balance of a range at each satisfying assignment

The selectors of a side come from the placements, and their reading is the hypothesis `SelectorReads`. The padding
weights at the masked points read as the stock padding weights at the class heights (`maskedPads_reads`). A side with
its selectors reads as the stock side at the whole point (`sideU_checked`), and so do the three sides
(`sidesU_checked`). The whole point is the point of the class continued by zeros, so the body reads as the stock body of
the class (`busBodyU_checked`), with the claims and the point of the circuit read as the stock ones followed by zeros.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout BusBlock busBlocks tables)
open Spec.VerifierCircuit.Universal (Counts Placements Bus.masked)

/-- The reading of the bus selectors, which `StackUBus` proves. From placements that satisfy `Inv`, the
recording of the bus selectors of side `side` at a bounded point keeps them bounded and the next placements satisfy
`Inv`. Where the placements read as those of the class `lc` (`R`), the selectors read as the selectors of the stock side
`side` of `lc` at the point, and the next placements read so too. `grow` holds because the steps between two sides add
cells. -/
structure SelectorReads (Inv : Placements → Builder → Prop) (R : (Word → UInt64) → Placements → Prop) (lc : Layout) :
    Prop where
  checked : ∀ {s : Builder} {placements : Placements} (side : Nat) (point : List Val), side < 3 → Allocated s →
    Inv placements s → ListBound point s →
    Checked s ((Placements.busSelectors side point).run placements)
      (fun r b => ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ Inv r.2 b)
      (fun w r => R w placements →
        r.1[0].map (eval w) = (stockSide lc side).framework.map (·.eqAbove (point.map (eval w))) ∧
        r.1[1].map (eval w) = (stockSide lc side).tables.map (·.eqAbove (point.map (eval w))) ∧ R w r.2)
  grow : ∀ {placements : Placements} {s b : Builder}, Inv placements s → s.values.size ≤ b.values.size →
    Inv placements b

/-- A reading under a condition, for a step that keeps the raw constraints. -/
theorem Reads.cond {α : Type} {w : Word → UInt64} {f : Build α} {H : Prop} {Q : α → Prop} (raw : RawAction w f)
    (h : H → Reads w f Q) : Reads w f (fun x => H → Q x) :=
  ⟨fun run ht => ⟨(raw.read run ht).1, fun hh => ((h hh).read run ht).2⟩⟩

/-- The present `Checked.ofPartial` of `WhirLast`, which sits too high in the build for this module. -/
theorem checked_ofPartial {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (alloc : PartialReplay s f B) (reads : ∀ w, BaseWords w → Reads w f (P w)) :
    Checked s f B P := by
  constructor
  intro a t he
  obtain ⟨ht, e, hb⟩ := alloc.run he
  refine ⟨ht, e.size, hb, fun w base hw => ?_⟩
  obtain ⟨raw, p⟩ := (reads w base).read he hw.1
  exact ⟨⟨raw, (e.copies w).mp hw.2⟩, p⟩

/-- A side whose selectors the placements give reads as the stock side of the class at the whole point. -/
theorem sideU_checked {s : Builder} (hs : Allocated s) {Inv : Placements → Builder → Prop}
    {R : (Word → UInt64) → Placements → Prop} {lc : Layout} (selectors : SelectorReads Inv R lc) {side : Nat}
    (hside : side < 3) (fs : FormGrid) {blocks stock : List BusBlock}
      (same : blocks.map blockShape = stock.map blockShape)
    (knownForms ws : List Val) (shift : Val) (point pads : List Val) (tree : Val) (placements : Placements)
    (hg : GridBound fs s) (hk : ListBound knownForms s) (hw : ListBound ws s) (hb : ValBound shift s)
    (hp : ListBound point s) (ha : ListBound pads s) (hv : ValBound tree s) (inv : Inv placements s) :
    Checked s (sideU fs side blocks knownForms ws shift point pads tree placements)
      (fun r b => SideBound r.1 b ∧ Inv r.2 b)
      (fun w r => ∀ gs, GridMatches w fs gs → R w placements →
        (∀ b ∈ stock, eval w pads[b.owner]! =
          LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take b.logRows) b.rows) →
        SideMatches w r.1 (LeanVM.Protocol.Verifier.accumulateSide gs side stock (stockSide lc side) (knownForms.map
                                                                                                       (eval w))
          (ws.map (eval w)) (eval w shift) (point.map (eval w)) (eval w tree)) ∧ R w r.2) := by
  unfold sideU
  refine Checked.bind (Q := fun r w c => c.2 = r.2 ∧ ∀ gs, GridMatches w fs gs →
      r.1[0].map (eval w) = (stockSide lc side).framework.map (·.eqAbove (point.map (eval w))) →
      r.1[1].map (eval w) = (stockSide lc side).tables.map (·.eqAbove (point.map (eval w))) →
      (∀ b ∈ stock, eval w pads[b.owner]! = LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take
                                                                                     b.logRows) b.rows) →
      SideMatches w c.1 (LeanVM.Protocol.Verifier.accumulateSide gs side stock (stockSide lc side) (knownForms.map
                                                                                                     (eval w))
        (ws.map (eval w)) (eval w shift) (point.map (eval w)) (eval w tree)))
    (selectors.checked side point hside hs inv hp) (fun ⟨sels, next⟩ t ht st ⟨h0, h1, inv'⟩ => ?_)
    fun w r c _ hr ⟨eq, read⟩ gs rel rp pads => ?_
  · dsimp only
    rw [accumulateWith_shape same]
    refine checked_ofPartial ((accumulateWith_partial ht fs side stock sels[0] sels[1] knownForms ws shift pads tree
      (hg.grow st) h0 h1 (listBound_grow hk st) (listBound_grow hw st) (valBound_grow hb st) (listBound_grow ha st)
      (valBound_grow hv st)).bind fun x b hb' e hx => (Replay.pure hb' (x := (x, next))
        (P := fun c b => SideBound c.1 b ∧ Inv c.2 b) ⟨hx, selectors.grow inv' e.size⟩).partial) fun w base => ?_
    have raw := accumulateWith_raw w base fs side stock sels[0] sels[1] knownForms ws shift pads tree
    have reads : Reads w (accumulateWith fs side stock sels[0] sels[1] knownForms ws shift pads tree) (fun x =>
        ∀ gs, GridMatches w fs gs →
          sels[0].map (eval w) = (stockSide lc side).framework.map (·.eqAbove (point.map (eval w))) →
          sels[1].map (eval w) = (stockSide lc side).tables.map (·.eqAbove (point.map (eval w))) →
          (∀ b ∈ stock, eval w pads[b.owner]! =
            LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take b.logRows) b.rows) →
          SideMatches w x (LeanVM.Protocol.Verifier.accumulateSide gs side stock (stockSide lc side) (knownForms.map
                                                                                                       (eval w))
            (ws.map (eval w)) (eval w shift) (point.map (eval w)) (eval w tree))) :=
      Reads.forallOf fun gs => Reads.cond raw fun rel => Reads.cond raw fun hsel => Reads.cond raw fun hts =>
        Reads.cond raw fun hpads => accumulateWith_stock w base fs gs side stock (stockSide lc side) sels[0] sels[1]
          knownForms ws shift pads tree (point.map (eval w)) rel hsel hts hpads
    refine reads.bind (fun x => Reads.pure w (x, next) (P := fun c => c = (x, next)) rfl) fun x c hx hc => ?_
    subst hc
    exact ⟨rfl, hx⟩
  · obtain ⟨h0, h1, hnext⟩ := hr rp
    exact ⟨read gs rel h0 h1 pads, eq ▸ hnext⟩

/-- The three sides read as the stock sides of the class at the whole point. -/
theorem sidesU_checked {s : Builder} (hs : Allocated s) {Inv : Placements → Builder → Prop}
    {R : (Word → UInt64) → Placements → Prop} {lc : Layout} (selectors : SelectorReads Inv R lc) (l : Layout)
    (shape : l.push.map blockShape = lc.push.map blockShape ∧ l.pull.map blockShape = lc.pull.map blockShape ∧
      l.count.map blockShape = lc.count.map blockShape)
    (placements : Placements) (point pads ws : List Val) (beta : Val) (trees push pull : List Val)
    (hp : ListBound point s) (ha : ListBound pads s) (hw : ListBound ws s) (hb : ValBound beta s)
    (ht : ListBound trees s) (hpush : ListBound push s) (hpull : ListBound pull s) (inv : Inv placements s) :
    Checked s (sidesU l placements point pads ws beta trees push pull) (fun r b => GridBound r.1 b ∧ ListBound r.2 b)
      (fun w r => R w placements → (∀ b ∈ lc.push ++ lc.pull ++ lc.count, eval w pads[b.owner]! =
          LeanVM.Protocol.Verifier.paddingWeight ((point.map (eval w)).take b.logRows) b.rows) →
        GridMatches w r.1 (stockThree lc (point.map (eval w)) (ws.map (eval w)) (eval w beta) (trees.map (eval w))
          (push.map (eval w)) (pull.map (eval w))).1 ∧
        r.2.map (eval w) = (stockThree lc (point.map (eval w)) (ws.map (eval w)) (eval w beta) (trees.map (eval w))
          (push.map (eval w)) (pull.map (eval w))).2) := by
  have init : GridBound grid0 s := by simp [GridBound, FormRowBound, FormBound, grid0]
  have one : ListBound [Val.constant 1] s := fun _ e => by cases List.mem_singleton.mp e; exact fun _ e => by cases e
  unfold sidesU
  refine Checked.seq (sideU_checked hs selectors (side := 0) (by decide) grid0 shape.1 push ws beta point pads
    trees[0]! placements init hpush hw hb hp ha (listBound_index ht 0) inv)
      fun ⟨⟨a, x⟩, p₁⟩ t₁ h₁ e₁ ⟨⟨ga, hx⟩, inv₁⟩ =>
      ?_
  refine Checked.seq (sideU_checked h₁ selectors (side := 1) (by decide) a shape.2.1 pull ws beta point pads
    trees[1]! p₁ ga (listBound_grow hpull e₁) (listBound_grow hw e₁) (valBound_grow hb e₁) (listBound_grow hp e₁)
    (listBound_grow ha e₁) (valBound_grow (listBound_index ht 1) e₁) inv₁) fun ⟨⟨b, y⟩, p₂⟩ t₂ h₂ e₂ ⟨⟨gb, hy⟩, inv₂⟩ =>
      ?_
  have e₁₂ := e₁.trans e₂
  refine Checked.seq (sideU_checked h₂ selectors (side := 2) (by decide) b shape.2.2 [] [.constant 1] (.constant 0)
    point pads trees[2]! p₂ gb (fun _ e => by cases e) (listBound_grow one e₁₂) (fun _ e => by cases e)
    (listBound_grow hp e₁₂) (listBound_grow ha e₁₂) (valBound_grow (listBound_index ht 2) e₁₂) inv₂)
      fun ⟨⟨c, z⟩, _⟩ t₃ h₃ e₃ ⟨⟨gc, hz⟩, _⟩ => ?_
  refine Checked.pure h₃ ⟨gc, fun v hv => ?_⟩ fun w _ read₃ read₂ read₁ rp pads => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact valBound_grow hx (e₂.trans e₃)
    · exact valBound_grow hy e₃
    · exact hz
  have init : GridMatches w grid0 stockGrid0 := by
    simpa only [grid0, stockGrid0, List.map_const', show List.replicate 3 ({} : LeanVM.Protocol.Verifier.Form) = [{},
                                                                                                                   {},
                                                                                                                       {}]
      from rfl] using emptyGrid_stock w tables.length 3
  obtain ⟨⟨m₁, v₁⟩, r₁⟩ := read₁ _ init rp fun b hb => pads b (by simp [hb])
  obtain ⟨⟨m₂, v₂⟩, r₂⟩ := read₂ _ m₁ r₁ fun b hb => pads b (by simp [hb])
  obtain ⟨⟨m₃, v₃⟩, _⟩ := read₃ _ m₂ r₂ fun b hb => pads b (by simp [hb])
  simp only [stockThree, stockSide, eval_getElem!, List.map_nil, List.map_cons, eval_constant] at m₁ v₁ m₂ v₂ m₃ v₃ ⊢
  exact ⟨m₃, by rw [v₁, v₂, v₃]⟩

/-- The padding weights at the masked points of one-hots that read as the heights `hs` of the class, with the bits of
the row counts `ns`, are the stock padding weights at the first coordinates of the point. -/
theorem maskedPads_reads (w : Word → UInt64) (base : BaseWords w) (point : List Val) {rows : List (List Val)}
    {os : List OneHot} {hs ns : List Nat} (heights : List.Forall₂ (OneHotAt w) os hs)
    (bits : rows.map (List.map (eval w)) = List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n)) os ns)
    (fits : List.Forall₂ (fun n k => n ≤ 2 ^ k) ns hs) :
    Reads w ((rows.zip os).mapM fun (bs, h) => do paddingWeight (← Bus.masked point (← h.mask)) bs) (fun pads =>
      pads.map (eval w) = List.zipWith (fun k n => LeanVM.Protocol.Verifier.paddingWeight
        ((point.map (eval w)).take k) n) hs ns) := by
  induction heights generalizing rows ns with
  | nil =>
    cases fits
    rw [List.zip_nil_right, List.mapM_nil]
    exact Reads.pure w [] rfl
  | @cons o k os hs height _ ih =>
    cases fits with
    | cons fit fits =>
      cases rows with
      | nil => simp at bits
      | cons bs rows =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at bits
        rw [List.zip_cons_cons, List.mapM_cons]
        refine (maskedPadding_reads w base point bs o k _ height bits.1 fit).bind (fun p => (ih bits.2 fits).bind
          (fun ps => Reads.pure w (p :: ps) (P := (· = p :: ps)) rfl)
          (R := fun y => ∃ ps, ps.map (eval w) = _ ∧ y = p :: ps) fun ps y hps hy => ⟨ps, hps, hy⟩)
          fun p y hp ⟨ps, hps, hy⟩ => ?_
        rw [hy, List.map_cons, hp, hps, List.zipWith_cons_cons]

theorem maskedPads_raw (w : Word → UInt64) (base : BaseWords w) (point : List Val) (rows : List (List Val))
    (os : List OneHot) :
    RawAction w ((rows.zip os).mapM fun (bs, h) => do paddingWeight (← Bus.masked point (← h.mask)) bs) :=
  RawAction.mapList _ (fun (p : List Val × OneHot) => (mask_reads w base p.2).raw.bind fun m =>
    (masked_reads w base point m).raw.bind
    fun pm => paddingWeight_back w base pm p.1) _

theorem maskedPads_partial {s : Builder} (hs : Allocated s) (point : List Val) (rows : List (List Val))
    (os : List OneHot) (hp : ListBound point s) (hr : ∀ r ∈ rows, ListBound r s)
    (ho : ∀ o ∈ os, ∀ x ∈ o.entries, ValBound x s) :
    PartialReplay s ((rows.zip os).mapM fun (bs, h) => do paddingWeight (← Bus.masked point (← h.mask)) bs)
      ListBound :=
  PartialReplay.listMap _ hs (P := ValBound) (fun h e => h.lift e) fun x hx _ ha sa =>
    (mask_replay ha x.2 fun y hy => valBound_grow (ho x.2 (List.of_mem_zip hx).2 y hy) sa).partial.bind
      fun m _ hb e hm => (masked_replay hb point m (listBound_grow hp (sa.trans e.size)) hm).partial.bind
        fun pm _ hc e' hpm => pad_partial hc pm x.1 hpm.2
          (listBound_grow (hr x.1 (List.of_mem_zip hx).1) ((sa.trans e.size).trans e'.size))

/-- A bus result of the circuit reads as a stock bus result. Its claims and its point read as the stock ones followed
by zeros, and the rest reads as the stock values. -/
structure BusMatchesU (w : Word → UInt64) (b : BusResult) (a : LeanVM.Protocol.Verifier.BusResult) : Prop where
  claims : List.Forall₂ (ClaimReads w) b.claims a.claims
  bytecodePoint : b.bytecodePoint.map (eval w) = a.bytecodePoint
  bytecodeValue : eval w b.bytecodeValue = a.bytecodeValue
  point : PointReads w b.point a.point
  forms : GridMatches w b.forms a.forms
  totals : b.totals.map (eval w) = a.totals

theorem frameworkClaims_reads (w : Word → UInt64) (m b memory : List Val) (mf bf : Val) (y yb : List E)
    (three : memory.length = 3) (hm : PointReads w m y) (hb : PointReads w b yb) :
    List.Forall₂ (ClaimReads w) (frameworkClaims m b memory mf bf)
      (List.zipWith (fun column value => (⟨column, y, value⟩ : LeanVM.Protocol.Verifier.ColumnClaim))
                                          [LeanVM.Protocol.Verifier.memory0, LeanVM.Protocol.Verifier.memory1,
                                              LeanVM.Protocol.Verifier.memory2] (memory.map (eval w)) ++
        [⟨LeanVM.Protocol.Verifier.memoryFinalCounters, y, eval w mf⟩, ⟨LeanVM.Protocol.Verifier.bytecodeFinalCounters,
                                                                         yb, eval w bf⟩]) := by
  match memory, three with
  | [_, _, _], _ =>
    exact .cons ⟨rfl, hm, rfl⟩ (.cons ⟨rfl, hm, rfl⟩ (.cons ⟨rfl, hm, rfl⟩ (.cons ⟨rfl, hm, rfl⟩
      (.cons ⟨rfl, hb, rfl⟩ .nil))))

/-- Where the placements, the one-hots of the heights and the bits of the rows read as those of the class `lc`, and
the point of the front reads as zero after the bus depth of the class, the body reads as the stock body of the class. -/
theorem busBodyU_checked {s : Builder} (hs : Allocated s) {Inv : Placements → Builder → Prop}
    {R : (Word → UInt64) → Placements → Prop} {lc : Layout} (selectors : SelectorReads Inv R lc) (l : Layout)
    (counts : Counts) (placements : Placements) (rows : List (List Val)) (v : BusFront Val) (m : List Val)
    (bound : FrontBound v s) (hm : ListBound m s) (hr : ∀ r ∈ rows, ListBound r s)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s) (inv : Inv placements s) (ns : List Nat)
    (hh : lc.tableLogHeights.length = tables.length) (hn : ns.length = tables.length)
    (blocks : (lc.push, lc.pull, lc.count) = busBlocks lc.tableLogHeights ns)
    (shape : l.push.map blockShape = lc.push.map blockShape ∧ l.pull.map blockShape = lc.pull.map blockShape ∧
      l.count.map blockShape = lc.count.map blockShape)
    (bytecode : l.logBytecode = lc.logBytecode) (fits : List.Forall₂ (fun n k => n ≤ 2 ^ k) ns lc.tableLogHeights) :
    Checked s (busBodyU l counts placements rows v m) BusBound (fun w out =>
      R w placements → List.Forall₂ (OneHotAt w) counts.heights lc.tableLogHeights →
      rows.map (List.map (eval w)) = List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n)) counts.heights
        ns →
      busDepth lc ≤ v.point.length →
      (v.point.map (eval w)).drop (busDepth lc) = List.replicate (v.point.length - busDepth lc) 0 →
      m.map (eval w) = (v.point.map (eval w)).take lc.logMemory ++ List.replicate (m.length - lc.logMemory) 0 →
      BusMatchesU w out (stockBusBody lc (v.classValues w (busDepth lc)))) := by
  obtain ⟨_, memoryLe, bytecodeLe⟩ := busDepth_bounds lc
  have constant (c : E) {b : Builder} : ValBound (.constant c) b := fun _ e => by cases e
  have pads : Checked s ((rows.zip counts.heights).mapM fun (bs, h) => do
      paddingWeight (← Bus.masked v.point (← h.mask)) bs) ListBound (fun w pads =>
        List.Forall₂ (OneHotAt w) counts.heights lc.tableLogHeights →
        rows.map (List.map (eval w)) = List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n))
          counts.heights ns →
        pads.map (eval w) = List.zipWith (fun k n => LeanVM.Protocol.Verifier.paddingWeight ((v.point.map (eval
                                                                                                            w)).take k)
                                                                                                                n)
          lc.tableLogHeights ns) :=
    checked_ofPartial (maskedPads_partial hs v.point rows counts.heights bound.point hr entries) fun w base =>
      Reads.cond (maskedPads_raw w base v.point rows counts.heights) fun heights =>
        Reads.cond (maskedPads_raw w base v.point rows counts.heights) fun bits =>
          maskedPads_reads w base v.point heights bits fits
  have fp {b : Builder} (hb : Allocated b) (sb : s.values.size ≤ b.values.size) (pc ic mc bc : Val)
      (hc : ValBound pc b) (hi : ValBound ic b) (hd : ValBound mc b) (he : ValBound bc b) :=
    checked_ofPartial (fingerprints_partial hb v.weights v.memory v.inputs v.mi v.bi v.ii v.value pc ic mc bc
      (listBound_grow bound.weights sb) (listBound_grow bound.memory sb) (listBound_grow bound.inputs sb)
      (valBound_grow bound.mi sb) (valBound_grow bound.bi sb) (valBound_grow bound.ii sb)
      (valBound_grow bound.value sb) hc hi hd he)
      fun w base => fingerprints_values w base v.weights v.memory v.inputs v.mi v.bi v.ii v.value pc ic mc bc
        bound.two
  unfold busBodyU
  refine Checked.seq pads fun pads t₁ h₁ e₁ hpads => ?_
  refine Checked.seq (fp h₁ e₁ _ _ _ _ (constant 1) (constant _) (constant 1) (constant 1)) fun p t₂ h₂ e₂ hp => ?_
  have e₁₂ := e₁.trans e₂
  refine Checked.seq (fp h₂ e₁₂ _ _ _ _ (constant _) (constant 1) (valBound_grow bound.mf e₁₂)
    (valBound_grow bound.bf e₁₂))
    fun q t₃ h₃ e₃ hq => ?_
  have e₂₃ := e₂.trans e₃
  have e₁₃ := e₁.trans e₂₃
  refine Checked.seq (sidesU_checked h₃ selectors l shape placements v.point pads v.weights v.beta v.trees p q
    (listBound_grow bound.point e₁₃) (listBound_grow hpads e₂₃) (listBound_grow bound.weights e₁₃)
    (valBound_grow bound.beta e₁₃) (listBound_grow bound.trees e₁₃) (listBound_grow hp e₃) hq
    (selectors.grow inv e₁₃)) fun ⟨forms, totals⟩ t₄ h₄ e₄ ⟨hforms, htotals⟩ => ?_
  have e₀₄ := e₁₃.trans e₄
  have code : ListBound (v.point.take l.logBytecode) t₄ := fun x hx =>
    valBound_grow (bound.point x (List.mem_of_mem_take hx)) e₀₄
  refine Checked.pure h₄ ⟨framework_bound _ _ _ _ _ (listBound_grow hm e₀₄) code (listBound_grow bound.memory e₀₄)
    (valBound_grow bound.mf e₀₄) (valBound_grow bound.bf e₀₄),
    fun x hx => (List.mem_append.mp hx).elim (code x) (listBound_grow bound.slotPoint e₀₄ x),
    valBound_grow bound.value e₀₄, listBound_grow bound.point e₀₄, hforms, htotals⟩
    fun w _ sides fq fp readPads rp heights bits long zeros masked => ?_
  let d := busDepth lc
  have cutLength : ((v.point.map (eval w)).take d).length = d := by simp only [List.length_take, List.length_map]; omega
  have whole : v.point.map (eval w) = (v.point.map (eval w)).take d ++ List.replicate (v.point.length - d) 0 := by
    rw [← zeros, List.take_append_drop]
  have padValues := readPads heights bits
  have perBlock (b : BusBlock) (hb : b ∈ lc.push ++ lc.pull ++ lc.count) :
      eval w pads[b.owner]! = LeanVM.Protocol.Verifier.paddingWeight ((v.point.map (eval w)).take b.logRows) b.rows :=
          by
    rw [show lc.push = _ from congrArg (·.1) blocks, show lc.pull = _ from congrArg (·.2.1) blocks,
      show lc.count = _ from congrArg (·.2.2) blocks] at hb
    exact paddingForBlock w v.point pads lc.tableLogHeights ns b hh hn hb padValues
  obtain ⟨grid, sums⟩ := sides rp perBlock
  simp only [eval_constant] at fp fq
  rw [whole, stockThree_zeros lc ns hh hn blocks _ _ _ _ _ _ _ cutLength, fp, fq, bytecode] at grid sums
  have memoryCut : ((v.point.map (eval w)).take d).take lc.logMemory = (v.point.map (eval w)).take lc.logMemory := by
    rw [List.take_take, Nat.min_eq_left memoryLe]
  have memoryLength : ((v.point.map (eval w)).take lc.logMemory).length = lc.logMemory := by
    simp only [List.length_take, List.length_map]; omega
  have memoryPoint : PointReads w m (((v.point.map (eval w)).take d).take lc.logMemory) := by
    have len := congrArg List.length masked
    simp only [List.length_map, List.length_append, List.length_replicate, memoryLength] at len
    rw [memoryCut]
    exact ⟨by rw [memoryLength]; omega, by rw [memoryLength]; exact masked⟩
  have codePoint : PointReads w (v.point.take l.logBytecode) (((v.point.map (eval w)).take d).take lc.logBytecode) := by
    rw [List.take_take, Nat.min_eq_left bytecodeLe, ← bytecode, ← List.map_take]
    exact ⟨by simp, by simp⟩
  have point : PointReads w v.point ((v.point.map (eval w)).take d) :=
    ⟨by rw [cutLength]; exact long, by rw [cutLength]; exact whole⟩
  have codeValues : (v.point.take l.logBytecode ++ v.slotPoint).map (eval w) =
      ((v.point.map (eval w)).take d).take lc.logBytecode ++ v.slotPoint.map (eval w) := by
    rw [List.map_append, List.take_take, Nat.min_eq_left bytecodeLe, ← bytecode, List.map_take]
  exact ⟨frameworkClaims_reads w m _ v.memory v.mf v.bf _ _ bound.three memoryPoint codePoint, codeValues, rfl, point,
    grid, sums⟩

end VerifierCircuit.Proof
