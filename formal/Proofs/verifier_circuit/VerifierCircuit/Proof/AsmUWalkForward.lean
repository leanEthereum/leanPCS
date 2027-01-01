module

public import VerifierCircuit.Proof.AsmUWalkChecked
public import VerifierCircuit.Proof.AsmUWalkRecords
public import VerifierCircuit.Proof.SizesUAnnouncedHonestForward
public import VerifierCircuit.Proof.AsmUAfterOodForward

/-! # The honest walk of a range

An accepting stock front of a proof within the capacity has an honest recording of the walk of the range. The
recording stays synchronized with the stock state and reads the active front words (`walkU_forwardOn`,
`recordedFrontU_replay`). The open facts are the fields of `PendingRecords`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input digest)

/-- The test `fits` of the capacity gives the announced stock layout and rate, with a stack log at most the capacity. -/
theorem fitsU_announced {p : LeanIsaProgram} {cap : Nat} {u : Bytes} (fit : Security.Pi1.fits p cap u = true) :
    ∃ layout rate, LeanVM.Protocol.Verifier.announcedLayoutAndRate (bytecodeWords p) u = some (layout, rate) ∧
      layout.stackLog ≤ cap := by
  unfold Security.Pi1.fits at fit
  split at fit
  · next layout rate h => exact ⟨layout, rate, h, of_decide_eq_true fit⟩
  · cases fit

/-- The honest walk of a range, the twin of `walk_forwardOn`. Given a recording, an accepting stock front of a proof
within the capacity makes it honest, synchronized with the stock boundary and reading the active front words. -/
theorem walkU_forwardOn {s : Builder} (t : Transcript) (p : LeanIsaProgram) {cap : Nat}
    {r : Universal.Range} (hr : Universal.Range.ofCapacity (bytecodeWords p) cap = some r) {l : Layout}
    (hl : r.layout (bytecodeWords p) = some l) (input : Digest) (digest : Digest256) (hi : Bounded input s)
    (ni : ∀ w, Agrees w s → input.map w = digest) (reads : t.reads = true)
    (fit : Security.Pi1.fits p cap t.cursor.proof = true) :
    ForwardOnU s t (Universal.walk l r input) (stockFront (bytecodeWords p) digest) (fun _ _ => True)
      (fun w res cut => cut.claim = ⟨res.bytecodePoint.map (readExt w), readExt w res.bytecodeValue⟩) := by
  obtain ⟨layout, rate, announced, stackFits⟩ := fitsU_announced fit
  constructor
  intro res u b whole q q' cut sync stock
  -- The sizes: the honest run at the class `c` of the proof, and the stock sizes of that class.
  obtain ⟨c, lc, ns, stop, counts, rows, u₁, b₁, has, fixed, -, -, -, len, classes, consumed, sized, -, -, -, -,
    -, -, countsBound, -, rowsBound, -, -, -, named₁⟩ :=
    fitsU_honest_sizes ladderOf_ladderReplay p hr hl sync.allocated sync.honest sync.ready announced stackFits
  rw [stockFront_afterOod, stockRun_bind] at stock
  obtain ⟨⟨out, q₁⟩, stock₁, stock⟩ := Option.bind_eq_some_iff.mp stock
  have sizes : out = (withRows lc ns, c.logInvRate) := by
    have parse := stock₁
    unfold LeanVM.Protocol.Verifier.readAnnouncedSizes at parse
    rw [stockRun_bind] at parse
    obtain ⟨⟨xs, after⟩, read, -⟩ := Option.bind_eq_some_iff.mp parse
    obtain ⟨count, cutAt⟩ := stock_scalar_prefix read
    rw [sync.proof] at cutAt
    obtain ⟨rfl, -⟩ := consumed.unique cutAt (by simp [count, len]; omega)
    have check := stock_announced fixed ns len classes (by simpa only [List.cons_append] using read)
    rw [stock₁] at check
    exact (Prod.mk.inj (Option.some.inj check)).1
  subst sizes
  rw [walkU_split] at whole
  obtain ⟨x₁, v₁, d₁, sized', whole⟩ := splitRecordedWalk _ _ whole
  rw [sized] at sized'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj sized')
  obtain ⟨pre₁, sync₁, -, -⟩ := (readAnnouncedU_forwardOn (s := s) p hr hl t fit).replay sized sync stock₁
  have facts := (readAnnouncedU_runFacts hr hl).run sized
  have stacking := (readAnnouncedU_stackingFacts hr hl).run sized
  obtain ⟨newFits, entries, pushFramework, countFramework⟩ :=
    readAnnouncedU_placeFacts hr hl sync.allocated sync.ready sized
  -- The placements: the honest run and fits of the stacking, and the reading of `placements_checked`.
  obtain ⟨P, b₂, placed, alloc₂, honest₂, size₂, back₂, ⟨hP, shape⟩, readsP⟩ :=
    (placements_replay sync₁.allocated sync₁.honest counts.stacking l countsBound.2.2.2 newFits
      (readAnnouncedU_stackingHonest hl sync.allocated sync.ready sized)).reads
      (placements_checked sync₁.allocated counts.stacking l countsBound.2.2.2 stacking.stackTop stacking.depthTop
        stacking.kappaWithin stacking.alone)
  have selectorsFit := (placements_fit shape entries pushFramework countFramework).1
  obtain ⟨P', v₂, d₂, placedRun, whole⟩ := splitRecordedWalk _ _ whole
  have placedRun' : ((liftM (Universal.Placements.new counts.stacking l) : Walk _).run u₁).run b₁ =
      some ((P, u₁), b₂) := by
    simp [StateT.run_monadLift, placed]
  rw [placedRun'] at placedRun
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj placedRun)
  have pre₂ : ForwardPrefixU b₁ u₁ b₂ u₁ :=
    ⟨size₂, back₂, rfl, [], [], by simp, by simp, by simp, fun _ _ => by simp [activeWords_nil, frontBytes]⟩
  have sync₂ : Synchronized b₂ u₁ q₁ :=
    ⟨alloc₂, sync₁.ready.grow size₂, honest₂, sync₁.proof, sync₁.live, fun w hw => sync₁.sponge w (back₂ w hw)⟩
  -- The root: the stock commitment of the class is a read of the root at the head level of its ladder.
  obtain ⟨-, a, as', ladder⟩ := recordedLayout fixed
  have commit : LeanVM.Protocol.Verifier.commitStack (withRows lc ns).stackLog c.logInvRate (withRows lc ns).stackLanes
      = VerifierProgram.readCommitment (LeanVM.Protocol.Verifier.levelHeight lc.stackLog a) lc.stackLanes
          := by
    change LeanVM.Protocol.Verifier.commitStack lc.stackLog c.logInvRate lc.stackLanes = _
    simp only [LeanVM.Protocol.Verifier.commitStack, ladder, LeanVM.Protocol.Verifier.liftOption]
    rfl
  change stockRun (LeanVM.Protocol.Verifier.commitStack (withRows lc ns).stackLog c.logInvRate (withRows lc
                                                                                                 ns).stackLanes >>=
    fun _ => LeanVM.Protocol.Verifier.readOod lc.stackLog >>= fun ood => stockAfterOod (withRows lc ns) c.logInvRate
                                                                          digest ood)
    q₁ = _ at stock
  rw [commit, stockRun_bind] at stock
  obtain ⟨⟨⟨⟩, q₃⟩, stockRoot, stock⟩ := Option.bind_eq_some_iff.mp stock
  obtain ⟨root, u₃, b₃, rootRun, whole⟩ := splitRecordedWalk _ _ whole
  obtain ⟨pre₃, sync₃, -, -⟩ := ((nextDigest_forward b₂ u₁ _ _ _).toU KeepsUnits.nextDigest).onRecording.replay
    rootRun sync₂ stockRoot
  -- The out-of-domain sample at the stack log of the class.
  change stockRun (LeanVM.Protocol.Verifier.readOod lc.stackLog >>= fun ood =>
    stockAfterOod (withRows lc ns) c.logInvRate digest ood) q₃ = _ at stock
  rw [stockRun_bind] at stock
  obtain ⟨⟨oodStock, q₄⟩, stockOod, stock⟩ := Option.bind_eq_some_iff.mp stock
  obtain ⟨ood, u₄, b₄, oodRun, whole⟩ := splitRecordedWalk _ _ whole
  have back₃ (w) (hw : Agrees w b₃) : Agrees w b₁ := back₂ w (pre₃.agrees w hw)
  have size₃ : b₁.values.size ≤ b₃.values.size := size₂.trans pre₃.size
  obtain ⟨pre₄, sync₄, oodBound, oodReads⟩ := (readOodU_forward u₃ counts.stacking.stack lc.stackLog
    (countsBound.2.2.2.1.grow size₃) facts.stackLow
    (named₁ (hints b₃) (back₃ _ fun _ _ => rfl)).1.2.2.2.1).onRecording.replay oodRun sync₃ stockOod
  -- The rest of the walk: `afterOodU_forwardOn`.
  have back₄ (w) (hw : Agrees w b₄) : Agrees w b₁ := back₃ w (pre₄.agrees w hw)
  have size₄ : b₁.values.size ≤ b₄.values.size := size₃.trans pre₄.size
  have start := pre₁.trans (pre₂.trans (pre₃.trans pre₄))
  obtain ⟨-, -, -, -, highLayout, highBuilt, highEq⟩ := range_layout_facts hl
  have built := layout_of_row_classes fixed ns len classes
  have lengths : l.push.length = (withRows lc ns).push.length ∧ l.count.length = (withRows lc ns).count.length := by
    have same := busLengths_of_built highBuilt built
    rw [highEq]
    exact same
  obtain ⟨pre₅, sync₅, -, claim⟩ := (afterOodU_forwardOn u₄ hl has fixed len classes root
    (start.reads.trans reads) (fun o ho => (facts.heights o ho).2) facts.keccak
    (fun i h => (hi i h).trans_le start.size) (countsBound.grow size₄) (hP.grow (pre₃.size.trans pre₄.size))
    selectorsFit (fun row h => listBound_grow (rowsBound row h) size₄) oodBound fun w hw =>
      ⟨ni w (start.agrees w hw), (named₁ w (back₄ w hw)).1,
        ⟨_, readsP w (pre₃.agrees w (pre₄.agrees w hw)) _ _ (named₁ w (back₄ w hw)).2.1 (slotsFollow_of_built built)
          lengths.1 lengths.2⟩,
        (named₁ w (back₄ w hw)).2.2.2, (oodReads w hw).2⟩).replay whole sync₄ stock
  exact ⟨start.trans pre₅, sync₅, trivial, claim⟩

/-- The honest recording of the front of a range, the twin of the `replay` field of `WalkPhases`. An accepting stock
front of a proof within the capacity has a recording that is honest, ends at the stock cursor, names the public input
and reads the proof as the active front words and the rest. -/
theorem recordedFrontU_replay (p : LeanIsaProgram) {cap : Nat} {r : Universal.Range}
    (hc : Universal.Range.ofCapacity (bytecodeWords p) cap = some r) {l : Layout}
    (hr : r.layout (bytecodeWords p) = some l) {i : Input} {u : Bytes} {cut : StockBoundary}
    {mid : VerifierProgramState}
    (front : stockRun (stockFront (bytecodeWords p) (digest i)) (initialStock (bytecodeWords p) (digest i) u) =
      some (cut, mid))
    (fit : Security.Pi1.fits p cap u = true) :
    ∃ f, recordedFrontU l r (bytecodeWords p) i u f ∧ Honest f.builder ∧
      f.transcript.cursor.proof = mid.proof ∧ f.transcript.cursor.exhausted = false ∧
      ∀ w, Agrees w f.builder → (f.builder.circuit.ports.toList.take 4).map w = inputWords i ∧
        u = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ mid.proof := by
  -- R1 the public words and the seed: `honest_front_start`. The seed reads proof bytes and has no unit.
  obtain ⟨ws, b, t, a, pub, tr, sync, bounded, empty, four, inputs⟩ := honest_front_start (bytecodeWords p) i u
  have seed : t.reads = true ∧ t.units.toList = [] := by
    change ((Sponge.new _ ws).run b).bind _ = _ at tr
    obtain ⟨⟨sp, d⟩, -, h⟩ := Option.bind_eq_some_iff.mp tr
    cases h
    exact ⟨rfl, rfl⟩
  -- R2 a recording at the input `i` and the proof `u` (`walkU_records`); its walk starts at the seed.
  obtain ⟨f, frontRun⟩ := walkU_records hc hr i u
  have walkRun : ((Universal.walk l r ws).run t).run a = some ((f.result, f.transcript), f.builder) := by
    obtain ⟨⟨ws', b'⟩, pub', rest⟩ := Option.bind_eq_some_iff.mp frontRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pub.symm.trans pub'))
    obtain ⟨⟨t', a'⟩, tr', rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (tr.symm.trans tr'))
    exact rest
  -- R3 the honest whole walk: `walkU_forwardOn` from the synchronized seed.
  obtain ⟨prefixU, done, -, -⟩ := (walkU_forwardOn t p hc hr ws (digest i) bounded
    (fun w h => (inputs w h).2) seed.1 (sync.proof ▸ fit)).replay walkRun sync front
  -- R4 the ports name the input (`walkU_port_order`), and the proof is the active front words of the walk and the
  -- rest, because the seed has no front word and no unit.
  have first : f.builder.circuit.ports.toList.take 4 = a.circuit.ports.toList := by
    rw [walkU_port_order walkRun]
    unfold publicPortList
    rw [← four, ← Array.length_toList, List.take_left]
  obtain ⟨cells, units, frontEq, unitsEq, -, bytes⟩ := prefixU.bytes
  have size : t.front.size = 0 := by simpa using congrArg List.length empty
  refine ⟨f, frontRun, done.honest, done.proof.symm, done.live, fun w agree => ⟨?_, ?_⟩⟩
  · rw [first]
    exact (inputs w (prefixU.agrees w agree)).1
  · rw [frontEq, unitsEq, empty, seed.2, List.nil_append, List.nil_append, done.proof]
    rw [size] at bytes
    exact sync.proof.trans (bytes w agree)

end VerifierCircuit.Proof
