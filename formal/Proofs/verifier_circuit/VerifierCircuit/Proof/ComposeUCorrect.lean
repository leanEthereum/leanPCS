module

public import VerifierCircuit.Statement
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.ComposeCorrect
public import VerifierCircuit.Proof.ComposeSerializePool
public import VerifierCircuit.Proof.FinishUPortsOrder
public import VerifierCircuit.Proof.FinishWhirUPortsLast
public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.FinishWhirUTopologyLast
public import VerifierCircuit.Proof.FinishPoolTopology
public import VerifierCircuit.Proof.FinishUReadyRuns
public import VerifierCircuit.Proof.SizesUStackingFits

/-! # The composition of the circuit of a range

The twin of `ComposeRange` for the walk of a range and WHIR on the pool of hash units. `WalkFacts` holds the facts that
the composition takes from the walk and from WHIR, one field for each fact that the composition of one class takes from
its walk. `circuitCorrect_at` gives both clauses of `Security.Pi1.CircuitCorrect` for the circuit of a
range of a capacity. The recordings with no proof and with an honest proof have one topology
(`walkU_geometry`, `verifyWhirU_geometry`), so the circuit and the serializer of the first serve the second.
-/

@[expose] public section

namespace VerifierCircuit.Proof.ComposeU

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range PoolEncoding)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input digest)

/-- A relation of a recorded front, the raw words, the stock boundary and the stock state at the entry to WHIR. -/
abbrev Entry := FrontTraceU → (Word → UInt64) → StockBoundary → VerifierProgramState → Prop

/-- Opening extraction gives the raw serializer tokens and the stock continuation from the front boundary. -/
def OpeningExtraction (entry : Entry) (f : FrontTraceU) (o : OpeningTraceU) (w : Word → UInt64) : Prop :=
  Holds w f.builder ∧ ∃ ts rest, rawTokensPool (encodedU f o) w = some ts ∧
    serializeTokens ts = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ rest ∧
    ∀ (cut : StockBoundary) (mid : VerifierProgramState), mid.proof = rest → entry f w cut mid →
      ∃ last, stockRun cut.opening mid = some ((),last) ∧ last.proof = []

/-- The facts of the walk of the range `r` with the layout `l`, and of WHIR on the pool, for the program `p` and the
capacity `cap`. Each field is the twin of a field of `ComposeRange`'s `WalkPhases`, `OpeningPhases` and `TraceBounds`,
or of `merkle_geometry`. -/
structure WalkFacts (p : LeanIsaProgram) (cap : Security.Pi1.Capacity) (r : Range)
    (l : LeanVM.Protocol.Verifier.Layout) (entry : Entry) : Prop where
  /-- The Merkle openings of the pool record one topology for pools that agree up to the hints. -/
  pool : OpeningsTopology Universal.Merkle.openings SamePool
  /-- The walk records with no proof. -/
  existsRun : ∃ f, recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f
  /-- A satisfying assignment of a recorded front runs the stock front program over its active front words. -/
  extract {i u f} (front : recordedFrontU l r (bytecodeWords p) i u f) {w : Word → UInt64} (base : BaseWords w)
    (holds : Holds w f.builder) (pub : Input) (input : (f.builder.circuit.ports.toList.take 4).map w = inputWords pub)
    (rest : Bytes) :
    ∃ cut mid, stockRun (stockFront (bytecodeWords p) (digest pub)) (initialStock (bytecodeWords p) (digest pub)
        (frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ rest)) =
        some (cut,mid) ∧
      mid.proof = rest ∧ entry f w cut mid ∧
      cut.claim = ⟨f.result.bytecodePoint.map (readExt w),readExt w f.result.bytecodeValue⟩
  /-- The stock front program of a proof within the capacity has an honest recorded front. -/
  replay {i u cut mid} (front : stockRun (stockFront (bytecodeWords p) (digest i))
      (initialStock (bytecodeWords p) (digest i) u) = some (cut,mid))
    (fit : Security.Pi1.fits p cap u = true) :
    ∃ f, recordedFrontU l r (bytecodeWords p) i u f ∧ Honest f.builder ∧
      f.transcript.cursor.proof = mid.proof ∧ f.transcript.cursor.exhausted = false ∧
      ∀ w, Agrees w f.builder → (f.builder.circuit.ports.toList.take 4).map w = inputWords i ∧
        u = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ mid.proof
  /-- WHIR records after the front with no proof. -/
  empty {f} (front : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f) : ∃ o, recordedOpeningU f o
  /-- A satisfying assignment of a recording gives the raw tokens and the stock run of the opening. -/
  openingExtract {i u f o} (front : recordedFrontU l r (bytecodeWords p) i u f) (opening : recordedOpeningU f o)
    (w : Word → UInt64) (base : BaseWords w) (holds : Holds w o.builder) : OpeningExtraction entry f o w
  /-- The stock run of the opening after an honest front has an honest recording that serializes to the proof and
  consumes it. -/
  openingReplay {i u f cut mid last} (front : recordedFrontU l r (bytecodeWords p) i u f) (honest : Honest f.builder)
    (entered : ∀ w, Agrees w f.builder → entry f w cut mid ∧
      u = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ mid.proof ∧
      f.transcript.cursor.proof = mid.proof ∧ f.transcript.cursor.exhausted = false)
    (opening : stockRun cut.opening mid = some ((),last)) (done : last.proof = []) :
    ∃ o ts, recordedOpeningU f o ∧ Honest o.builder ∧ Agrees (hints o.builder) f.builder ∧
      rawTokensPool (encodedU f o) (hints o.builder) = some ts ∧ serializeTokens ts = u ∧
        o.transcript.cursor.finish = true
  /-- The recording with no proof is ready for the finisher. -/
  ready {f o} (front : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f)
    (opening : recordedOpeningU f o) : FinishReady o.builder
  /-- The words that the serializer reads in the recording with no proof have compact addresses. -/
  words {f o} (front : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f)
    (opening : recordedOpeningU f o) :
    EncodingWordsPool (encodedU f o) (fun j => j < o.builder.parent.size ∧ Addressable o.builder j)
  /-- The erased pins of the recording with no proof are consistent. -/
  pins {f o} (front : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f)
    (opening : recordedOpeningU f o) : ErasedPinsConsistent o.builder

private theorem front_split {l r code i u f} (front : recordedFrontU l r code i u f) :
    ∃ ws b t a, (publicWords i).run {} = some (ws,b) ∧
      (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws).run b = some (t,a) ∧
      ((Universal.walk l r ws).run t).run a = some ((f.result,f.transcript),f.builder) := by
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pub,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seed,walk⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨ws,b,t,a,pub,seed,walk⟩

/-- The first four front ports are the input and the remaining ports are the bytecode point and value. -/
theorem port_order {l r code i u f} (front : recordedFrontU l r code i u f) :
    (f.builder.circuit.ports.toList.take 4).length = 4 ∧
      f.builder.circuit.ports =
      (publicPortList (f.builder.circuit.ports.toList.take 4)
        f.result.bytecodePoint f.result.bytecodeValue).toArray := by
  obtain ⟨ws,b,t,a,pub,tr,walkRun⟩ := front_split front
  obtain ⟨ps,ds,c,read,alloc,_,ports,_,honest⟩ := publicWords_spec i initial_allocated
  rw [pub] at read; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  let w := hints b
  have initial : Agrees w ({} : Builder) := by
    intro j hj; change j < 2 at hj
    have value : j = 0 ∨ j = 1 := by omega
    rcases value with rfl | rfl
    · exact alloc.zero
    · exact alloc.one
  have len : ps.length = 4 := by
    simpa using congrArg List.length (honest w (fun _ _ => rfl) (initial_honest _ initial)).2
  have seed : PortsKept (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws) := by
    unfold Transcript.new Sponge.new
    repeat port_step
  have eq := walkU_port_order walkRun
  rw [(show KeepsPorts _ from seed).eq tr,ports] at eq
  change f.builder.circuit.ports.toList = publicPortList (#[] ++ ps.toArray).toList _ _ at eq
  simp only [Array.empty_append, List.toList_toArray] at eq
  have first : f.builder.circuit.ports.toList.take 4 = ps := by
    rw [eq]; unfold publicPortList
    rw [← len,List.take_left]
  rw [first]; exact ⟨len,Array.toList_inj.mp (by simpa using eq)⟩

/-- WHIR on the pool keeps the ports of the front. -/
theorem opening_ports {l r code i u f o} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    o.builder.circuit.ports = f.builder.circuit.ports := by
  obtain ⟨ws,b,t,a,_,_,walk⟩ := front_split front
  exact (verifyWhirU_ports ⟨fun pool tree positions rowWords fold hf =>
      open_ports pool tree positions rowWords fold hf, fun pool sizes => Pool.close_ports pool sizes⟩
    f.result.opening (walkU_basis_ports walk) f.transcript).eq opening

/-- The builder of a recorded front of an admitted range is allocated. -/
theorem allocated {l r code i u f} (hr : r.layout code = some l) (front : recordedFrontU l r code i u f) :
    Allocated f.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := front_split front
  have seedReady := recorded_seed_ready pub seed
  exact ((walkU_ready l r a t (initial_prefix pub seed rfl).2.2.1 (keccakRunsU_of_layout hr)).run seedReady.1
    seedReady.2 walk).1.allocated

/-- The recording of the walk of a range and of WHIR on the pool, as `Universal.run` records it before the finisher. -/
def recordTrace (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (code : List K) (input : Vector UInt8 32)
    (proof : List UInt8) : Build (Universal.WalkResult × Universal.Merkle.Pool × Transcript) := do
  let ws ← publicWords input
  let t ← Transcript.new proof (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
  let (result,t) ← (Universal.walk l r ws).run t
  let ((_,pool),t) ← (Universal.Whir.verifyWhir Universal.Merkle.openings result.opening).run t
  pure (result,pool,t)

/-- A recorded front and a recorded opening make the recorded trace. -/
theorem trace_of_phases {l r code i u f o} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    (recordTrace l r code i u).run {} = some ((f.result,o.pool,o.transcript),o.builder) := by
  let start : Build (Universal.WalkResult × Transcript) := do
    let ws ← publicWords i
    let t ← Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
    (Universal.walk l r ws).run t
  have form : recordTrace l r code i u = (do
      let (res,t) ← start
      let ((_,pool),t) ← (Universal.Whir.verifyWhir Universal.Merkle.openings res.opening).run t
      pure (res,pool,t)) := by
    simp only [recordTrace,start,bind_assoc]
  change start.run {} = _ at front
  rw [form]
  simp only [bind_pure_comp, StateT.run_bind, front, StateT.run_map, Option.map_eq_map, Option.bind_eq_bind,
    Option.bind_some, show ((Universal.Whir.verifyWhir Universal.Merkle.openings f.result.opening).run
      f.transcript).run f.builder = _ from opening]
  rfl

/-- `Universal.run` is the recorded trace, finished. -/
theorem run_eq (code : List K) (r : Range) (input : Vector UInt8 32) (proof : List UInt8) :
    Universal.run code r input proof = (r.layout code).bind fun l =>
      ((recordTrace l r code input proof).run {}).bind fun ((res,pool,t),b) =>
        some ⟨b.finishWithWires.circuit,⟨⟨⟨b.finishWithWires.wires,t.front,#[],res.bytecodePoint,res.bytecodeValue⟩,
          t.units⟩,pool⟩,b.finishWithWires.witness,t.cursor.finish⟩ := rfl

/-- The circuit of an admitted range is the finished recorded trace with no proof, and its encoding. -/
theorem circuit_of_trace {l r code res pool t b} (hr : r.layout code = some l)
    (trace : (recordTrace l r code (Vector.replicate 32 0) []).run {} = some ((res,pool,t),b)) :
    Universal.circuit code r = some (b.finishWithWires.circuit,
      ⟨⟨⟨b.finishWithWires.wires,t.front,#[],res.bytecodePoint,res.bytecodeValue⟩,t.units⟩,pool⟩) := by
  simp [Universal.circuit, run_eq, hr, trace]

/-- Two recordings of the walk of the range of a capacity and of WHIR on the pool have one raw builder topology, the
same front words and units, pools with the same cells and the same bytecode claim. -/
theorem trace_topology {code cap r l} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
    (pool : OpeningsTopology Universal.Merkle.openings SamePool) {i j : Vector UInt8 32} {x y : List UInt8}
    {ra rb : Universal.WalkResult × Universal.Merkle.Pool × Transcript} {sa sb : Builder}
    (trA : (recordTrace l r code i x).run {} = some (ra,sa)) (trB : (recordTrace l r code j y).run {} = some (rb,sb)) :
    SameTopology sa sb ∧ ra.2.2.front = rb.2.2.front ∧ ra.2.2.units = rb.2.2.units ∧ SamePool ra.2.1 rb.2.1 ∧
      ra.1.bytecodePoint = rb.1.bytecodePoint ∧ ra.1.bytecodeValue = rb.1.bytecodeValue := by
  let rel := fun (a b : Universal.WalkResult × Universal.Merkle.Pool × Transcript) =>
    a.2.2.front = b.2.2.front ∧ a.2.2.units = b.2.2.units ∧ SamePool a.2.1 b.2.1 ∧
      a.1.bytecodePoint = b.1.bytecodePoint ∧ a.1.bytecodeValue = b.1.bytecodeValue
  have small : l.stackLog < 64 := by
    have window := (range_layout_window hr).1.2
    unfold LeanVM.Parameters.Whir.maxLogStack at window
    omega
  have trace : SameRuns (recordTrace l r code i x) (recordTrace l r code j y) rel := by
    apply SameRuns.bind (publicWords_topology i j).sameRuns
    rintro w _ rfl
    apply SameRuns.bind (transcriptU_new_topology x y _ w)
    intro t u start
    apply SameRuns.bind (walkU_geometry l r small (stackFits_of_capacity hc hr) w start)
    rintro ⟨res,t⟩ ⟨res',u⟩ ⟨st,point,val,opening⟩
    apply SameRuns.bind ((verifyWhirU_geometry pool opening).run st)
    rintro ⟨⟨fa,pa⟩,t⟩ ⟨⟨fb,pb⟩,u⟩ ⟨⟨-,same⟩,st⟩
    exact (Mirrors.pure (R := rel) ⟨st.1.2,st.2,same,point,val⟩).sameRuns
  exact trace SameTopology.initial trA trB

private theorem mapM_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (fg : ∀ x y, R x y → f x = g y) :
    xs.mapM f = ys.mapM g := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp only [List.mapM_cons, fg _ _ r, ih]

/-- The back tokens of an opening read its cells only, not the hint values of its one-hots. -/
theorem rawTreeTokens_same {a b : Universal.Merkle.Pool} (units : a.units = b.units) (w : Word → UInt64)
    {x y : Universal.Merkle.OpeningCells} (same : SameOpening x y) : rawTreeTokens a w x = rawTreeTokens b w y := by
  obtain ⟨⟨number,-,⟨heightLow,heightEntries⟩,active⟩,⟨rowLow,rowEntries⟩,queries,entries⟩ := same
  have height : oneHotAt w x.tree.height = oneHotAt w y.tree.height := by
    simp only [oneHotAt, heightLow, heightEntries]
  have row : oneHotAt w x.rowWords = oneHotAt w y.rowWords := by
    simp only [oneHotAt, rowLow, rowEntries]
  simp only [rawTreeTokens, units, number, active, height, row, queries, entries]

/-- Two pool encodings with the same front and pools with the same cells give the same raw tokens. -/
theorem rawTokensPool_same {e e' : PoolEncoding} (front : e.toFront = e'.toFront) (same : SamePool e.pool e'.pool)
    (w : Word → UInt64) : rawTokensPool e w = rawTokensPool e' w := by
  have back : rawPoolTokens e.pool w = rawPoolTokens e'.pool w :=
    mapM_forall₂ same.openings fun _ _ => rawTreeTokens_same same.units w
  simp only [rawTokensPool, front, back]

/-- Stock determinism identifies the WHIR entry and the bytecode evaluation of an honest byte replay. -/
theorem replay_stock {p cap r l entry} (hr : r.layout (bytecodeWords p) = some l) (facts : WalkFacts p cap r l entry)
    {i u cut mid}
    (front : stockRun (stockFront (bytecodeWords p) (digest i)) (initialStock (bytecodeWords p) (digest i) u) =
      some (cut,mid))
    (fit : Security.Pi1.fits p cap u = true) :
    ∃ f, recordedFrontU l r (bytecodeWords p) i u f ∧ Honest f.builder ∧
      ∀ w, Agrees w f.builder → entry f w cut mid ∧
        u = frontBytes w (activeWords w f.transcript.units.toList 0 f.transcript.front.toList) ++ mid.proof ∧
        f.transcript.cursor.proof = mid.proof ∧ f.transcript.cursor.exhausted = false ∧
        f.builder.circuit.ports.map w = Statement.publicWords i cut.claim.bytecodePoint cut.claim.bytecodeValue := by
  obtain ⟨f,recorded,honest,cursor,live,entered⟩ := facts.replay front fit
  have alloc := allocated hr recorded
  obtain ⟨size,ports⟩ := port_order recorded
  refine ⟨f,recorded,honest,?_⟩
  intro w agree
  have base : BaseWords w := ⟨(agree 1 alloc.base).trans alloc.one,
    (agree 0 (Nat.zero_lt_of_lt alloc.base)).trans alloc.zero⟩
  obtain ⟨inputs,bytes⟩ := entered w agree
  obtain ⟨cut',mid',actual,_,opening,claim⟩ := facts.extract recorded base (honest w agree) i inputs mid.proof
  rw [← bytes,front] at actual; cases actual
  refine ⟨opening,bytes,cursor,live,?_⟩
  rw [ports,claim]
  exact (public_ports_iff w _ size _ _ i _ _).mpr ⟨inputs,rfl,rfl⟩

/-- The deferred clause for one recording needs only opening extraction, finisher readiness and descriptor
coverage. -/
theorem recorded_deferred {p cap r l entry} (facts : WalkFacts p cap r l entry) {i u f o}
    (hf : recordedFrontU l r (bytecodeWords p) i u f) (ho : recordedOpeningU f o) (readyFixed : FinishReady o.builder)
    (usedFixed : EncodingWordsPool (encodedU f o) (fun j => j < o.builder.parent.size ∧ Addressable o.builder j))
    (pins : ErasedPinsConsistent o.builder) :
    ∀ input cells, Statement.satisfied p o.builder.finishWithWires.circuit input cells →
      ∃ u c, (encodedU f o).serialize cells = some (u,c) ∧ Security.Pi1.Deferred p input u c := by
  let code := bytecodeWords p
  let e := encodedU f o
  intro input cells sat
  obtain ⟨point,shape,satisfied⟩ := sat
  obtain ⟨w,hw,ports,descriptor⟩ := finish_extends_of_erased readyFixed pins satisfied
  have matchWords : EncodingWordsPool e (fun j => e.read cells j = some (w j)) :=
    usedFixed.imp fun j hj => descriptor e.toEncoding rfl j hj.1 hj.2
  have baseWords : BaseWords w := ⟨hw.1.2 1 1 readyFixed.one,hw.1.2 0 0 readyFixed.zero⟩
  obtain ⟨base,ts,rest,raw,bytes,consume⟩ := facts.openingExtract hf ho w baseWords hw
  obtain ⟨len,ids⟩ := port_order hf
  rw [opening_ports hf ho,ids] at ports
  obtain ⟨publicWords,pt,val⟩ := (public_ports_iff w _ len _ _ input point _).mp ports
  obtain ⟨cut,mid,front,remain,entry,claim⟩ := facts.extract hf baseWords base input publicWords rest
  obtain ⟨last,opened,done⟩ := consume cut mid remain entry
  have stock := deferred_of_stock_phases code (digest input) _ cut mid last front opened done
  change cut.claim = rawClaim e.toEncoding w at claim
  refine ⟨serializeTokens ts,rawClaim e.toEncoding w,?_,?_,?_,?_⟩
  · rw [serializePool_raw e cells w matchWords,raw]; rfl
  · rwa [bytes,← claim]
  · change 2 ^ (f.result.bytecodePoint.map (readExt w)).length = _
    rw [pt]; exact shape
  · change LeanVM.Protocol.Verifier.multilinearEval (code.map ofK) (f.result.bytecodePoint.map (readExt w)) = _
    rw [pt]; exact val.symm

/-- An accepted proof within the capacity has an honest recording with the topology of the recording `(f, o)` with no
proof. It consumes the proof, its witness satisfies the circuit of `(f, o)` and the serializer of `(f, o)` gives the
proof back. -/
theorem honest_replay {p cap r l entry} (hc : Range.ofCapacity (bytecodeWords p) cap = some r)
    (hr : r.layout (bytecodeWords p) = some l) (facts : WalkFacts p cap r l entry) {f : FrontTraceU}
    {o : OpeningTraceU} (hf : recordedFrontU l r (bytecodeWords p) (Vector.replicate 32 0) [] f)
    (ho : recordedOpeningU f o) {i : Input} {u : Bytes}
      (accept : Security.Pi1.acceptsU p i u = true) (fit : Security.Pi1.fits p cap u = true) :
    ∃ (ff : FrontTraceU) (oo : OpeningTraceU),
      (recordTrace l r (bytecodeWords p) i u).run {} = some ((ff.result,oo.pool,oo.transcript),oo.builder) ∧
      oo.transcript.cursor.finish = true ∧ SameTopology o.builder oo.builder ∧
      Statement.satisfied p o.builder.finishWithWires.circuit i oo.builder.finishWithWires.witness ∧
      ∃ c, (encodedU f o).serialize oo.builder.finishWithWires.witness = some (u,c) := by
  let e := encodedU f o
  obtain ⟨cut,mid,last,front,opened,done,value⟩ := stock_phases_of_acceptance p i u accept
  obtain ⟨sameCode,pointSize⟩ := stockFront_bytecode p _ front
  obtain ⟨ff,fr,honest,entry⟩ := replay_stock hr facts front fit
  obtain ⟨oo,ts,op,wt,agrees,tokens,bytes,finish⟩ := facts.openingReplay fr honest
    (fun w h => let d := entry w h; ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1⟩) opened done
  let live := oo.builder
  have trace := trace_of_phases fr op
  obtain ⟨same,frontEq,unitsEq,poolSame,pointEq,valueEq⟩ :=
    trace_topology hc hr facts.pool (trace_of_phases hf ho) trace
  dsimp only at frontEq unitsEq poolSame pointEq valueEq
  have ready := same.ready (facts.ready hf ho)
  have used : EncodingWordsPool e (fun j => j < live.parent.size ∧ Addressable live j) :=
    (facts.words hf ho).imp fun j hj => ⟨same.parent ▸ hj.1,(same.addressable j).mp hj.2⟩
  have holds := wt (hints live) (fun _ _ => rfl)
  have actual := Proof.finish_replay ready holds
  have port := (entry (hints live) agrees).2.2.2.2
  have sameFront : e.toFront = (encodedU ff oo).toFront := by
    simp only [e,encodedU,same.finished.2,frontEq,unitsEq,pointEq,valueEq]
  refine ⟨ff,oo,trace,finish,same,⟨cut.claim.bytecodePoint,pointSize,?_⟩,rawClaim e.toEncoding (hints live),?_⟩
  · rw [same.finished.1]
    rw [sameCode] at value
    rw [opening_ports fr op,port,← value] at actual
    exact actual
  · rw [serializePool_honest ready holds e same.finished.2 used,rawTokensPool_same sameFront poolSame,tokens]
    simp only [Option.map_some,bytes,live]

/-- The recording of the walk of the range of a capacity with no proof gives a circuit and a serializer with both
clauses of `Security.Pi1.CircuitCorrect`. -/
theorem circuitCorrect_at {p cap r l entry} (hc : Range.ofCapacity (bytecodeWords p) cap = some r)
    (hr : r.layout (bytecodeWords p) = some l) (facts : WalkFacts p cap r l entry) :
    ∃ c e, Universal.circuit (bytecodeWords p) r = some (c,e) ∧
      Security.Pi1.CircuitCorrect p cap (Statement.satisfied p c) e.serialize := by
  obtain ⟨f,hf⟩ := facts.existsRun
  obtain ⟨o,ho⟩ := facts.empty hf
  refine ⟨o.builder.finishWithWires.circuit,encodedU f o,circuit_of_trace hr (trace_of_phases hf ho),
    recorded_deferred facts hf ho (facts.ready hf ho) (facts.words hf ho) (facts.pins hf ho),?_⟩
  intro i u accept fit
  obtain ⟨-,oo,-,-,-,satisfied,c,serialized⟩ := honest_replay hc hr facts hf ho accept fit
  exact ⟨_,c,satisfied,serialized⟩

end VerifierCircuit.Proof.ComposeU
