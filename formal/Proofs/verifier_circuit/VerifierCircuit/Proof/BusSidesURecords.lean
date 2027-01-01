module

public import VerifierCircuit.Proof.BusSidesURecordsFront
public import VerifierCircuit.Proof.WhirRunsMerkle
import VerifierCircuit.Proof.BusGridSize
import VerifierCircuit.Proof.BusBalanceBounds

/-! # The records of the bus balance of a range

The selectors of a side come from the placements. Their records are the hypothesis `SelectorRecords`, with an
invariant of the placements that each side keeps. A side with its selectors given records as the present side
(`accumulateWith_replay`), so the three sides (`sidesU_records`), the body (`busBodyU_records`) and the whole bus
balance (`verifyBusBalanceU_records`) record for any hints, with the bounds and the sizes of the present statement. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout BusBlock busBits tables)
open Spec.VerifierCircuit.Universal (Counts Placements Bus.masked)

/-- The records of the bus selectors of the placements at a GKR point of `n` coordinates. `Inv` is a property of the
placements at a builder. The selectors of a side are the eq weights of its places at the point. They record for any
hints where the places and the windows fit the point, and `Inv` states this fit. The places have the coordinates of the
bus depth, so the point has `n` coordinates. `busSelectors` takes the cube of a side from a list of three, so
`side < 3`. The push and the pull side have three framework selectors and the count side has none, because a dot
product takes them with the known forms of the side. The sides run in turn and add cells between them, so `Inv` holds
for the next placements and at a larger builder. -/
structure SelectorRecords (Inv : Placements → Builder → Prop) (n : Nat) : Prop where
  run : ∀ {s : Builder} {placements : Placements} (side : Nat) (point : List Val), side < 3 → Allocated s →
    Inv placements s → ListBound point s → point.length = n →
    Records s ((Placements.busSelectors side point).run placements) (fun r b =>
      ListBound r.1[0] b ∧ ListBound r.1[1] b ∧ r.1[0].length = (if side = 2 then 0 else 3) ∧ Inv r.2 b)
  grow : ∀ {placements : Placements} {s b : Builder}, Inv placements s → s.values.size ≤ b.values.size →
    Inv placements b

/-- A side with bounded inputs records for any hints and keeps the sizes of the grid. The reason for `count` is the
dot product of the framework selectors with the known forms. -/
theorem accumulateWith_replay {s : Builder} (hs : Allocated s) (fs : FormGrid) (side : Nat) (blocks : List BusBlock)
    (sels ts knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) (hg : GridBound fs s)
    (hsel : ListBound sels s) (hts : ListBound ts s) (hk : ListBound knownForms s) (hw : ListBound ws s)
    (hb : ValBound shift s) (ha : ListBound pads s) (hv : ValBound tree s) (count : sels.length = knownForms.length) :
    Replay s (accumulateWith fs side blocks sels ts knownForms ws shift pads tree) (fun p b =>
      SideBound p b ∧ p.1.toList.map Array.size = fs.toList.map Array.size) := by
  unfold accumulateWith
  refine (Replay.sizedMap (Replay.listMap knownForms hs (P := ValBound) (fun hz e => hz.lift e)
    fun x h _ he de => add_replay he shift x (valBound_grow hb de) (valBound_grow (hk x h) de))).bind
    fun shifted e he de ⟨hf, nf⟩ => ?_
  refine (dot_replay he sels shifted (hsel.lift de) hf (count.trans nf.symm)).bind fun known q hq eq hknown => ?_
  have sq := de.size.trans eq.size
  refine ((sideTerms_replay hq blocks ts ws pads shift side fs (hg.grow sq) ((hts.lift de).lift eq)
    (listBound_grow hw sq) (listBound_grow ha sq) (valBound_grow hb sq)).withResult
      ⟨(terms_size blocks ts ws pads shift side fs).run⟩).bind fun ⟨grid, pad⟩ j hj qj ⟨⟨hgrid, hpad⟩, size⟩ => ?_
  have sj := sq.trans qj.size
  have both : ListBound (sels ++ ts) j := fun x hx => (List.mem_append.mp hx).elim
    (fun h => valBound_grow (hsel _ h) sj) (fun h => valBound_grow (hts _ h) sj)
  refine (sum_replay hj _ both).bind fun sum k hk jk hsum => ?_
  refine (add_replay hk sum (.constant 1) hsum (constant_bound 1 k)).bind fun ones u hu ku ho => ?_
  have ju := jk.size.trans ku.size
  refine (add_replay hu tree known (valBound_grow hv (sj.trans ju)) (valBound_grow hknown (qj.size.trans ju))).bind
    fun a x hx ux ha' => ?_
  refine (add_replay hx a ones ha' (ho.lift ux)).bind fun b z hz xz hb' => ?_
  refine (add_replay hz b pad hb' (valBound_grow hpad ((ju.trans ux.size).trans xz.size))).bind
    fun total c hc zc htotal => ?_
  exact Replay.pure hc ⟨⟨hgrid.grow (((ju.trans ux.size).trans xz.size).trans zc.size), htotal⟩, size⟩

/-- A side whose selectors the placements give records for any hints. The reason for `count` is the dot product of the
framework selectors with the known forms. -/
theorem sideU_records {Inv : Placements → Builder → Prop} {n : Nat} (selectors : SelectorRecords Inv n) {s : Builder}
    (hs : Allocated s) (fs : FormGrid) (side : Nat) (blocks : List BusBlock) (knownForms ws : List Val) (shift : Val)
    (point pads : List Val) (tree : Val) (placements : Placements) (hside : side < 3) (hinv : Inv placements s)
    (hg : GridBound fs s) (hk : ListBound knownForms s) (count : knownForms.length = if side = 2 then 0 else 3)
    (hw : ListBound ws s) (hb : ValBound shift s) (hp : ListBound point s) (len : point.length = n)
    (ha : ListBound pads s) (hv : ValBound tree s) :
    Records s (sideU fs side blocks knownForms ws shift point pads tree placements) (fun r b =>
      SideBound r.1 b ∧ r.1.1.toList.map Array.size = fs.toList.map Array.size ∧ Inv r.2 b) := by
  unfold sideU
  refine (selectors.run side point hside hs hinv hp len).bind fun ⟨sel, next⟩ b hb' sb ⟨h₀, h₁, n₀, hn⟩ => ?_
  refine (accumulateWith_replay hb' fs side blocks _ _ knownForms ws shift pads tree (hg.grow sb) h₀ h₁
    (listBound_grow hk sb) (listBound_grow hw sb) (valBound_grow hb sb) (listBound_grow ha sb) (valBound_grow hv sb)
    (n₀.trans count.symm)).records.bind fun r c hc bc hr => ?_
  exact Records.pure hc ⟨hr.1, hr.2, selectors.grow hn bc⟩

/-- The three sides record for any hints, with a row of three forms for each table and three totals. -/
theorem sidesU_records {Inv : Placements → Builder → Prop} {n : Nat} (selectors : SelectorRecords Inv n)
    {s : Builder} (hs : Allocated s) (l : Layout) (placements : Placements) (point pads ws : List Val) (beta : Val)
    (trees push pull : List Val) (hinv : Inv placements s) (hp : ListBound point s) (len : point.length = n)
    (ha : ListBound pads s) (hw : ListBound ws s) (hb : ValBound beta s) (ht : ListBound trees s)
    (hpush : ListBound push s) (hpull : ListBound pull s) (np : push.length = 3) (nq : pull.length = 3) :
    Records s (sidesU l placements point pads ws beta trees push pull) (fun r b => GridBound r.1 b ∧
      ListBound r.2 b ∧ r.1.toList.map Array.size = List.replicate tables.length 3 ∧ r.2.length = 3) := by
  have init : GridBound grid0 s := by simp [GridBound, FormRowBound, FormBound, grid0]
  unfold sidesU
  refine (sideU_records selectors hs grid0 0 l.push push ws beta point pads trees[0]! placements (by decide) hinv
    init hpush (by simp [np]) hw hb hp len ha (listBound_index ht 0)).bind
      fun ⟨⟨a, x⟩, p₁⟩ b hb₁ sb ⟨⟨ga, hx⟩, na, h₁⟩ => ?_
  refine (sideU_records selectors hb₁ a 1 l.pull pull ws beta point pads trees[1]! p₁ (by decide) h₁ ga
    (listBound_grow hpull sb) (by simp [nq]) (listBound_grow hw sb) (valBound_grow hb sb) (listBound_grow hp sb) len
    (listBound_grow ha sb) (valBound_grow (listBound_index ht 1) sb)).bind
      fun ⟨⟨c, y⟩, p₂⟩ d hd bd ⟨⟨gc, hy⟩, nc, h₂⟩ => ?_
  have sd := sb.trans bd
  refine (sideU_records selectors hd c 2 l.count [] [.constant 1] (.constant 0) point pads trees[2]! p₂ (by decide)
    h₂ gc (fun _ h => nomatch h) (by simp) (fun x h => List.mem_singleton.mp h ▸ constant_bound 1 d)
    (constant_bound 0 d) (listBound_grow hp sd) len (listBound_grow ha sd)
    (valBound_grow (listBound_index ht 2) sd)).bind
      fun ⟨⟨e, z⟩, _⟩ f hf df ⟨⟨ge, hz⟩, ne, _⟩ => ?_
  refine Records.pure hf ⟨ge, fun v hv => ?_, by rw [ne, nc, na]; simp [grid0], rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  exacts [valBound_grow hx (bd.trans df), valBound_grow hy df, hz]

/-- The body of the bus balance records for any hints. The reason for `nw` is the fingerprints, which read six weights.
The reasons for `heights` and `rowLengths` are the padding weights, which take one bit of the row count more than the
coordinates of the masked point. The mask of a one-hot with an entry has its largest height of coordinates, and the
point has the coordinates of the bus depth. -/
theorem busBodyU_records {Inv : Placements → Builder → Prop} {s : Builder} (hs : Allocated s) (l : Layout)
    (counts : Counts) (placements : Placements) (rows : List (List Val)) (v : BusFront Val) (m : List Val)
    (selectors : SelectorRecords Inv v.point.length) (hinv : Inv placements s) (bound : FrontBound v s)
    (hm : ListBound m s) (nw : v.weights.length = 2 ^ busBits) (heightBound : ∀ o ∈ counts.heights, OneHotBound o s)
    (heights : ∀ o ∈ counts.heights, o.entries ≠ [] ∧ o.high ≤ v.point.length) (hr : ∀ r ∈ rows, ListBound r s)
    (rowLengths : ∀ p ∈ rows.zip counts.heights, p.1.length = p.2.high + 1) :
    Records s (busBodyU l counts placements rows v m) (fun r b =>
      BusBound r b ∧ r.forms.toList.map Array.size = List.replicate tables.length 3 ∧ r.totals.length = 3) := by
  have pad : ∀ p ∈ rows.zip counts.heights, ∀ b, Allocated b → s.values.size ≤ b.values.size →
      Replay b (do paddingWeight (← Bus.masked v.point (← p.2.mask)) p.1) ValBound := by
    rintro ⟨bs, o⟩ hit b hb sb
    have ⟨entry, le⟩ := heights o (List.of_mem_zip hit).2
    have row : bs.length = o.high + 1 := rowLengths _ hit
    refine ((mask_replay hb o fun x hx => valBound_grow (heightBound o (List.of_mem_zip hit).2 x hx) sb).withResult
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
  refine (Replay.listMap (P := ValBound) _ hs (fun h e => h.lift e) pad).records.bind fun pads b hb sb hp => ?_
  refine (fp hb sb _ _ _ _ (constant_bound 1 b) (constant_bound _ b) (constant_bound 1 b)
    (constant_bound 1 b)).records.bind
    fun p c hc bc ⟨hpush, np⟩ => ?_
  have sc := sb.trans bc
  refine (fp hc sc _ _ v.mf v.bf (constant_bound _ c) (constant_bound 1 c) (valBound_grow bound.mf sc)
    (valBound_grow bound.bf sc)).records.bind fun q d hd cd ⟨hpull, nq⟩ => ?_
  have sd := sc.trans cd
  refine (sidesU_records selectors hd l placements v.point pads v.weights v.beta v.trees p q (selectors.grow hinv sd)
    (listBound_grow bound.point sd) rfl (listBound_grow hp (bc.trans cd)) (listBound_grow bound.weights sd)
    (valBound_grow bound.beta sd) (listBound_grow bound.trees sd) (listBound_grow hpush cd) hpull np nq).bind
      fun ⟨forms, totals⟩ e he de ⟨hg, ht, nf, nt⟩ => ?_
  have se := sd.trans de
  have code : ListBound (v.point.take l.logBytecode) e := fun x hx =>
    valBound_grow (bound.point x (List.mem_of_mem_take hx)) se
  exact Records.pure he ⟨⟨framework_bound _ _ _ _ _ (listBound_grow hm se) code (listBound_grow bound.memory se)
    (valBound_grow bound.mf se) (valBound_grow bound.bf se),
    fun x hx => (List.mem_append.mp hx).elim (code x) (listBound_grow bound.slotPoint se x),
    valBound_grow bound.value se, listBound_grow bound.point se, hg, ht⟩, nf, nt⟩

/-- The bus balance of a range records for any hints, with a row of three forms for each table and three totals. The
reason for `selectors` and `hinv` is the selectors of each side. The reason for `depth` and `entry` is the slots of the
GKR, and for `memory` the masked memory point. The reasons for `heightBound`, `heights`, `hr` and `rowLengths` are the
padding weights. The reason for `hi` is the input fingerprint. -/
theorem verifyBusBalanceU_records {Inv : Placements → Builder → Prop} {s : Builder} {t : Transcript}
    (hs : Allocated s) (ht : Ready t s) (l : Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (selectors : SelectorRecords Inv counts.stacking.depth.high) (hinv : Inv placements s)
    (depth : OneHotBound counts.stacking.depth s) (entry : counts.stacking.depth.entries ≠ [])
    (memory : OneHotBound counts.memory s) (heightBound : ∀ o ∈ counts.heights, OneHotBound o s)
    (heights : ∀ o ∈ counts.heights, o.entries ≠ [] ∧ o.high ≤ counts.stacking.depth.high)
    (hr : ∀ r ∈ rows, ListBound r s) (rowLengths : ∀ p ∈ rows.zip counts.heights, p.1.length = p.2.high + 1)
    (input : Digest) (hi : Bounded input s) :
    RecordingStage s t (Universal.verifyBusBalance l counts placements rows input) (fun b s =>
      BusBound b s ∧ b.forms.toList.map Array.size = List.replicate tables.length 3 ∧ b.totals.length = 3) := by
  rw [busU_split]
  refine (busFrontU_records hs ht l counts depth entry memory input hi).bind
    fun ⟨v, m⟩ u b hb sb hu ⟨bound, hm, nw, np⟩ => ?_
  exact (busBodyU_records hb l counts placements rows v m (np ▸ selectors) (selectors.grow hinv sb) bound hm nw
    (fun o h x hx => valBound_grow (heightBound o h x hx) sb) (np ▸ heights) (fun r h => listBound_grow (hr r h) sb)
    rowLengths).stage hu

end VerifierCircuit.Proof
