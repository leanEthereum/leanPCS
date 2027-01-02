module

public import VerifierCircuit.Proof.BusSidesUForwardFront
public import VerifierCircuit.Proof.BusSidesUBody
public import VerifierCircuit.Proof.BusSidesURecords
import VerifierCircuit.Proof.BusBalanceBounds

/-! # The bus balance of a range from an accepting stock run

The selectors of a side come from the placements. Their honest recording is the hypothesis `SelectorReplay`, which
extends the builder. A side with its selectors given then extends the builder too (`sideU_replay`), and so do the three
sides (`sidesU_replay`) and the body (`busBodyU_replay`). The body has no read, so it replays the pure stock body, and
its extract lemma `busBodyU_checked` reads its result at the honest hints. With the front (`busFrontU_forward`), the
universal bus balance replays the stock bus phase of the class (`verifyBusBalanceU_forward`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout BusBlock busBits busBlocks tables)
open Spec.VerifierCircuit.Universal (Counts Placements Bus.masked)

/-- The honest recording of the bus selectors, which `StackUBus` proves. It is `SelectorRecords` with
`Replay` in place of `Records`. From placements that satisfy `Inv` at a bounded point of `n` coordinates, the recording
of the selectors of side `side < 3` succeeds, keeps the earlier cells and adds no copy constraint. The reason is the
honest run, whose end builder must keep the hints of the start and satisfy each constraint. `Records` gives neither.
The selectors are products and sums of the placements and the point, with no equality check, so they extend the
builder. -/
structure SelectorReplay (Inv : Placements → Builder → Prop) (n : Nat) : Prop where
  run : ∀ {s : Builder} {placements : Placements} (side : Nat) (point : List Val), side < 3 → Allocated s →
    Inv placements s → ListBound point s → point.length = n →
    Replay s ((Placements.busSelectors side point).run placements) (fun r b =>
      ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ r.1[0].length = (if side = 2 then 0 else 4) ∧ Inv r.2 b)
  grow : ∀ {placements : Placements} {s b : Builder}, Inv placements s → s.values.size ≤ b.values.size →
    Inv placements b

/-- The honest recording of the selectors gives their records. -/
theorem SelectorReplay.records {Inv : Placements → Builder → Prop} {n : Nat} (h : SelectorReplay Inv n) :
    SelectorRecords Inv n :=
  ⟨fun side point hside hs hinv hp len => (h.run side point hside hs hinv hp len).records, h.grow⟩

/-- A side whose selectors the placements give extends the builder. The reason for `count` is the dot product of the
framework selectors with the known forms. -/
theorem sideU_replay {Inv : Placements → Builder → Prop} {n : Nat} (selectors : SelectorReplay Inv n) {s : Builder}
    (hs : Allocated s) (fs : FormGrid) (side : Nat) (blocks : List BusBlock) (knownForms ws : List Val) (shift : Val)
    (point pads : List Val) (tree : Val) (placements : Placements) (hside : side < 3) (hinv : Inv placements s)
    (hg : GridBound fs s) (hk : ListBound knownForms s) (count : knownForms.length = if side = 2 then 0 else 4)
    (hw : ListBound ws s) (hb : ValBound shift s) (hp : ListBound point s) (len : point.length = n)
    (ha : ListBound pads s) (hv : ValBound tree s) :
    Replay s (sideU fs side blocks knownForms ws shift point pads tree placements) (fun r b =>
      SideBound r.1 b ∧ r.1.1.toList.map Array.size = fs.toList.map Array.size ∧ Inv r.2 b) := by
  unfold sideU
  refine (selectors.run side point hside hs hinv hp len).bind fun ⟨sel, next⟩ b hb' sb ⟨h₀, h₁, n₀, hn⟩ => ?_
  have e := sb.size
  refine (accumulateWith_replay hb' fs side blocks _ _ knownForms ws shift pads tree (hg.grow e) h₀ h₁
    (listBound_grow hk e) (listBound_grow hw e) (valBound_grow hb e) (listBound_grow ha e) (valBound_grow hv e)
    (n₀.trans count.symm)).bind fun r c hc bc hr => ?_
  exact Replay.pure hc ⟨hr.1, hr.2, selectors.grow hn bc.size⟩

/-- The three sides extend the builder, with a row of three forms for each table and three totals. -/
theorem sidesU_replay {Inv : Placements → Builder → Prop} {n : Nat} (selectors : SelectorReplay Inv n)
    {s : Builder} (hs : Allocated s) (l : Layout) (placements : Placements) (point pads ws : List Val) (beta : Val)
    (trees push pull : List Val) (hinv : Inv placements s) (hp : ListBound point s) (len : point.length = n)
    (ha : ListBound pads s) (hw : ListBound ws s) (hb : ValBound beta s) (ht : ListBound trees s)
    (hpush : ListBound push s) (hpull : ListBound pull s) (np : push.length = 4) (nq : pull.length = 4) :
    Replay s (sidesU l placements point pads ws beta trees push pull) (fun r b => GridBound r.1 b ∧
      ListBound r.2 b ∧ r.1.toList.map Array.size = List.replicate tables.length 3 ∧ r.2.length = 3) := by
  have init : GridBound grid0 s := by simp [GridBound, FormRowBound, FormBound, grid0]
  unfold sidesU
  refine (sideU_replay selectors hs grid0 0 l.push push ws beta point pads trees[0]! placements (by decide) hinv
    init hpush (by simp [np]) hw hb hp len ha (listBound_index ht 0)).bind
      fun ⟨⟨a, x⟩, p₁⟩ b hb₁ sb ⟨⟨ga, hx⟩, na, h₁⟩ => ?_
  have e := sb.size
  refine (sideU_replay selectors hb₁ a 1 l.pull pull ws beta point pads trees[1]! p₁ (by decide) h₁ ga
    (listBound_grow hpull e) (by simp [nq]) (listBound_grow hw e) (valBound_grow hb e) (listBound_grow hp e) len
    (listBound_grow ha e) (valBound_grow (listBound_index ht 1) e)).bind
      fun ⟨⟨c, y⟩, p₂⟩ d hd bd ⟨⟨gc, hy⟩, nc, h₂⟩ => ?_
  have sd := e.trans bd.size
  refine (sideU_replay selectors hd c 2 l.count [] [.constant 1] (.constant 0) point pads trees[2]! p₂ (by decide)
    h₂ gc (fun _ h => nomatch h) (by simp) (fun x h => List.mem_singleton.mp h ▸ constant_bound 1 d)
    (constant_bound 0 d) (listBound_grow hp sd) len (listBound_grow ha sd)
    (valBound_grow (listBound_index ht 2) sd)).bind
      fun ⟨⟨f, z⟩, _⟩ g hg dg ⟨⟨gf, hz⟩, nf, _⟩ => ?_
  refine Replay.pure hg ⟨gf, fun v hv => ?_, by rw [nf, nc, na]; simp [grid0], rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  exacts [valBound_grow hx (bd.size.trans dg.size), valBound_grow hy dg.size, hz]

/-- The body of the bus balance extends the builder. The reason for `nw` is the fingerprints, which read six weights.
The reasons for `heights` and `rowLengths` are the padding weights, which take one bit of the row count more than the
coordinates of the masked point. The mask of a one-hot with an entry has its largest height of coordinates, and the
point has the coordinates of the bus depth. -/
theorem busBodyU_replay {Inv : Placements → Builder → Prop} {s : Builder} (hs : Allocated s) (l : Layout)
    (counts : Counts) (placements : Placements) (rows : List (List Val)) (v : BusFront Val) (m : List Val)
    (selectors : SelectorReplay Inv v.point.length) (hinv : Inv placements s) (bound : FrontBound v s)
    (hm : ListBound m s) (nw : v.weights.length = 2 ^ busBits)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s)
    (heights : ∀ o ∈ counts.heights, o.entries ≠ [] ∧ o.high ≤ v.point.length) (hr : ∀ r ∈ rows, ListBound r s)
    (rowLengths : ∀ p ∈ rows.zip counts.heights, p.1.length = p.2.high + 1) :
    Replay s (busBodyU l counts placements rows v m) (fun r b =>
      BusBound r b ∧ r.forms.toList.map Array.size = List.replicate tables.length 3 ∧ r.totals.length = 3) := by
  have pad : ∀ p ∈ rows.zip counts.heights, ∀ b, Allocated b → s.values.size ≤ b.values.size →
      Replay b (do paddingWeight (← Bus.masked v.point (← p.2.mask)) p.1) ValBound := by
    rintro ⟨bs, o⟩ hit b hb sb
    have ⟨entry, le⟩ := heights o (List.of_mem_zip hit).2
    have row : bs.length = o.high + 1 := rowLengths _ hit
    refine ((mask_replay hb o fun x hx => valBound_grow (entries o (List.of_mem_zip hit).2 x hx) sb).withResult
      (mask_length o)).bind fun mask c hc bc ⟨hmask, nmask⟩ => ?_
    refine (masked_replay hc v.point mask (listBound_grow bound.point (sb.trans bc.size)) hmask).bind
      fun pt d hd cd ⟨npt, hpt⟩ => ?_
    have := List.length_pos_iff.mpr entry
    exact paddingWeight_replay hd pt bs hpt (listBound_grow (hr bs (List.of_mem_zip hit).1)
      ((sb.trans bc.size).trans cd.size)) (by unfold OneHot.high at row le; omega)
  have six : 6 ≤ v.weights.length := nw ▸ by decide
  have fp {b : Builder} (hb : Allocated b) (sb : s.values.size ≤ b.values.size) (x i y z : Val) (hx : ValBound x b)
      (hi : ValBound i b) (hy : ValBound y b) (hz : ValBound z b) :=
    fingerprints_replay hb v.weights v.memory v.inputs v.mi v.bi v.ii v.value x i y z (listBound_grow bound.weights sb)
      (listBound_grow bound.memory sb) (listBound_grow bound.inputs sb) (valBound_grow bound.mi sb)
      (valBound_grow bound.bi sb) (valBound_grow bound.ii sb) (valBound_grow bound.value sb) hx hi hy hz six
      bound.three bound.two
  unfold busBodyU
  refine (Replay.listMap (P := ValBound) _ hs (fun h e => h.lift e) pad).bind fun pads b hb sb hp => ?_
  refine (fp hb sb.size _ _ _ _ (constant_bound 1 b) (constant_bound _ b) (constant_bound 1 b)
    (constant_bound 1 b)).bind
    fun p c hc bc ⟨hpush, np⟩ => ?_
  have sc := sb.size.trans bc.size
  refine (fp hc sc _ _ v.mf v.bf (constant_bound _ c) (constant_bound 1 c) (valBound_grow bound.mf sc)
    (valBound_grow bound.bf sc)).bind fun q d hd cd ⟨hpull, nq⟩ => ?_
  have sd := sc.trans cd.size
  refine (sidesU_replay selectors hd l placements v.point pads v.weights v.beta v.trees p q (selectors.grow hinv sd)
    (listBound_grow bound.point sd) rfl (listBound_grow hp (bc.size.trans cd.size)) (listBound_grow bound.weights sd)
    (valBound_grow bound.beta sd) (listBound_grow bound.trees sd) (listBound_grow hpush cd.size) hpull np nq).bind
      fun ⟨forms, totals⟩ e he de ⟨hg, ht, nf, nt⟩ => ?_
  have se := sd.trans de.size
  have code : ListBound (v.point.take l.logBytecode) e := fun x hx =>
    valBound_grow (bound.point x (List.mem_of_mem_take hx)) se
  exact Replay.pure he ⟨⟨framework_bound _ _ _ _ _ (listBound_grow hm se) code (listBound_grow bound.memory se)
    (valBound_grow bound.mf se) (valBound_grow bound.bf se),
    fun x hx => (List.mem_append.mp hx).elim (code x) (listBound_grow bound.slotPoint se x),
    valBound_grow bound.value se, listBound_grow bound.point se, hg, ht⟩, nf, nt⟩

/-- The one-hots of the heights of a class have an entry. -/
private theorem oneHots_entries {w : Word → UInt64} {os : List OneHot} {hs : List Nat}
    (h : List.Forall₂ (OneHotAt w) os hs) : ∀ o ∈ os, o.entries ≠ [] := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact List.ne_nil_of_length_pos (by have := head.2.1; omega)
    · exact ih o ho

/-- Row bits that read as the bits of the row counts up to the top heights have one bit more than the top height. -/
private theorem rowLengths_of_bits {w : Word → UInt64} {rows : List (List Val)} {os : List OneHot} {ns : List Nat}
    (bits : rows.map (List.map (eval w)) = List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n)) os ns) :
    ∀ p ∈ rows.zip os, p.1.length = p.2.high + 1 := by
  induction rows generalizing os ns with
  | nil => simp
  | cons r rows ih =>
    cases os with
    | nil => simp
    | cons o os =>
      cases ns with
      | nil => simp at bits
      | cons n ns =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at bits
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simpa using congrArg List.length bits.1
        · exact ih bits.2 p hp

/-- Where the transcript reads proof bytes, at hints that read the one-hots of the bus depth, of the memory and of the
heights, the placements and the bits of the row counts as those of the class `lc`, the universal bus balance replays
the stock bus phase of the class. Its result reads as the stock result, the claims and the point as the stock ones
followed by zeros. The reason for `reads` is the GKR, whose children read proof bytes only where the transcript reads
them. The reason for `selectors` and `replay` is the selectors of the sides. The reason for `tops` is the padding
weights, which need the masked point of each height to have the top height of coordinates. The reason for `hi` and
`named` is the input fingerprint. The other hypotheses are
those of `verifyBusBalanceU_at`, with the same reasons. -/
theorem verifyBusBalanceU_forward {s : Builder} (t : Transcript) (reads : t.reads = true)
    {Inv : Placements → Builder → Prop} {R : (Word → UInt64) → Placements → Prop} {lc : Layout}
    (selectors : SelectorReads Inv R lc) (l : Layout) (counts : Counts)
    (replay : SelectorReplay Inv counts.stacking.depth.high) (placements : Placements) (rows : List (List Val))
    (hr : ∀ r ∈ rows, ListBound r s) (depthBound : ∀ x ∈ counts.stacking.depth.entries, ValBound x s)
    (memoryBound : ∀ x ∈ counts.memory.entries, ValBound x s)
    (entries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x s)
    (tops : ∀ o ∈ counts.heights, o.high ≤ counts.stacking.depth.high) (inv : Inv placements s) (ns : List Nat)
    (hh : lc.tableLogHeights.length = tables.length) (hn : ns.length = tables.length)
    (blocks : (lc.push, lc.pull, lc.count) = busBlocks lc.tableLogHeights ns)
    (shape : l.push.map blockShape = lc.push.map blockShape ∧ l.pull.map blockShape = lc.pull.map blockShape ∧
      l.count.map blockShape = lc.count.map blockShape)
    (bytecode : l.logBytecode = lc.logBytecode) (fits : List.Forall₂ (fun n k => n ≤ 2 ^ k) ns lc.tableLogHeights)
    (classes : ∀ w, Agrees w s → OneHotAt w counts.stacking.depth (busDepth lc) ∧
      OneHotAt w counts.memory lc.logMemory ∧ R w placements ∧
      List.Forall₂ (OneHotAt w) counts.heights lc.tableLogHeights ∧
      rows.map (List.map (eval w)) = List.zipWith (fun o n => (List.range (o.high + 1)).map (rowBit n))
        counts.heights ns)
    (input : Digest) (digest : LeanVM.Protocol.Digest256) (hi : Bounded input s)
    (named : ∀ w, Agrees w s → input.map w = digest) :
    ForwardU s t (Universal.verifyBusBalance l counts placements rows input)
      (LeanVM.Protocol.Verifier.verifyBusBalance lc digest)
      (fun b s => BusBound b s ∧ b.forms.toList.map Array.size = List.replicate tables.length 3 ∧ b.totals.length = 3)
      BusMatchesU := by
  obtain ⟨-, -, -, known, bits⟩ := classes _ fun _ _ => rfl
  rw [busU_split, stockBus_split]
  refine (busFrontU_forward t reads l lc counts depthBound memoryBound bytecode (fun w hw =>
    ⟨(classes w hw).1, (classes w hw).2.1⟩) input digest hi named).bind
    fun ⟨v, m⟩ u b z pre ⟨bound, hm, nw, np⟩ named => ?_
  have sb := pre.size
  have grownRows : ∀ r ∈ rows, ListBound r b := fun r hit => listBound_grow (hr r hit) sb
  have grownEntries : ∀ o ∈ counts.heights, ∀ x ∈ o.entries, ValBound x b := fun o ho x hx =>
    valBound_grow (entries o ho x hx) sb
  refine ForwardU.liftChecked _ _ (fun hb => busBodyU_replay hb l counts placements rows v m (np ▸ replay)
    (replay.grow inv sb) bound hm nw grownEntries (fun o ho => ⟨oneHots_entries known o ho, np ▸ tops o ho⟩)
    grownRows (rowLengths_of_bits bits)) (fun hb => busBodyU_checked hb selectors l counts placements rows v m bound
    hm grownRows grownEntries (selectors.grow inv sb) ns hh hn blocks shape bytecode fits) fun w out hw read => ?_
  obtain ⟨values, zeros, masked⟩ := named w hw
  obtain ⟨depth, -, placed, heights, bits⟩ := classes w (pre.agrees w hw)
  rw [← values]
  exact read placed heights bits (np ▸ depth.high) (by rw [np]; exact zeros) masked

end VerifierCircuit.Proof
