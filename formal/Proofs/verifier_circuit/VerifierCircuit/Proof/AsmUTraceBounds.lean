module

public import VerifierCircuit.Proof.FinishUAddressesWalk
public import VerifierCircuit.Proof.FinishWhirUReadyLast
public import VerifierCircuit.Proof.FinishWhirUClassesReachWhir
public import VerifierCircuit.Proof.FinishPoolReady
public import VerifierCircuit.Proof.AsmUWalkRecords
public import VerifierCircuit.Proof.FinishPoolReach
public import VerifierCircuit.Proof.ComposePinsWhirULast
public import VerifierCircuit.Proof.ComposePinsPoolOpenings
public import VerifierCircuit.Proof.WhirLadderUPins
public import VerifierCircuit.Proof.AsmULadderClasses
public import VerifierCircuit.Proof.FinishWhirUPoolClassesWhir
public import VerifierCircuit.Proof.FinishWhirUPoolClassesAddresses
public import VerifierCircuit.Proof.FinishWhirUHeights
public import VerifierCircuit.Proof.FinishWhirULadderUnits
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUProductRecorded

/-! # The structural facts of one recording of the universal circuit

The twins of the fields of `TraceBounds` and `Recording` for one recording of the walk of a range and of WHIR on the
pool of hash units, for any input and proof hints: readiness for the finisher, the compact addresses of the front words
and of the words of the encoding, the consistency of the erased pins, the ports, the growth and the topology.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range PoolEncoding)
open Security.Pi1 (Input)

/-- The Merkle openings of the pool keep the ports of each builder invariant that permutations and shuffles keep. -/
theorem poolOpeningsPorts {inv : BuilderInvariant} [PermutationInvariant inv] [ShuffleInvariant inv] :
    OpeningsPorts inv Universal.Merkle.openings :=
  ⟨fun pool tree positions rowWords fold hf => open_ports pool tree positions rowWords fold hf,
    fun pool sizes => Pool.close_ports pool sizes⟩

/-- The Merkle openings of the pool keep the builder ready for the finisher and bound the pool. -/
theorem poolOpeningsReady : OpeningsReady Universal.Merkle.openings PoolBound where
  grow h size := h.grow size
  default b := PoolBound.empty b
  «open» _ pool tree queries rowWords fold hp root height active hq row hf :=
    open_ready pool tree queries rowWords fold hp root active height row hq hf
  close pool sizes hp := Pool.close_ready pool sizes hp

section
attribute [local instance] growthInvariant

/-- A front recording extends the empty recording. -/
theorem recordedFrontU_growth {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} (front : recordedFrontU l r code i u f) : RecordingGrowth {} f.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  exact growthInvariant.trans ((show KeepsPorts _ from public_growth i).eq pub)
    (growthInvariant.trans ((show KeepsPorts _ from seed_growth u _ ws).eq seed) ((walkU_growth l r ws t).eq walk))

/-- WHIR on the pool extends the recording of the front. -/
theorem recordedOpeningU_growth {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u :
                                                                                                                Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    RecordingGrowth f.builder o.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  exact (verifyWhirU_ports poolOpeningsPorts f.result.opening (walkU_basis_ports walk) f.transcript).eq opening

/-- The word zero is an external slot of each complete recording. -/
theorem recordedU_zero_external {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u :
                                                                                                                Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    0 ∈ externalSlots o.builder.circuit := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  have walkGrowth : RecordingGrowth a f.builder := (walkU_growth l r ws t).eq walk
  exact (recordedOpeningU_growth front opening).external 0
    (walkGrowth.external 0 (seed_zero_external pub seed))

end

/-- The builder of a front recording has a ready allocation forest (`Recording.allocated`). -/
theorem recordedFrontU_forest {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} (front : recordedFrontU l r code i u f) : ForestReady f.builder :=
  (recordedFrontU_growth front).forest initial_forest

/-- The builder of a recording of the walk and WHIR on the pool has a ready allocation forest. -/
theorem recordedU_forest {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    ForestReady o.builder :=
  (recordedOpeningU_growth front opening).forest (recordedFrontU_forest front)

/-- WHIR on the pool keeps the ports of the front (the twin of `opening_ports`). -/
theorem recordedOpeningU_ports {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    o.builder.circuit.ports = f.builder.circuit.ports := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  exact (verifyWhirU_ports poolOpeningsPorts f.result.opening (walkU_basis_ports walk) f.transcript).eq opening

/-- Each complete recording is ready for the finisher (the first field of `TraceBounds.ready`). -/
theorem recordedU_ready {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (hr : r.layout code = some l) (front : recordedFrontU l r code i u f)
    (opening : recordedOpeningU f o) : FinishReady o.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  have seedReady : FinishReady a ∧ SpongeBound t.sponge a := recorded_seed_ready pub seed
  have inputs : Bounded ws a := (initial_prefix pub seed rfl).2.2.1
  obtain ⟨readyF,-,spongeF,root,ladder,target,-,-,basis⟩ :=
    (walkU_ready l r a t inputs (keccakRunsU_of_layout hr)).run seedReady.1 seedReady.2 walk
  exact ((verifyWhirU_ready poolOpeningsReady f.transcript f.result.opening target root ladder
    fun pt c size hpt => basis pt c size hpt).run readyF spongeF opening).1

/-- The closed pool of a complete recording has the evidence `PoolReachedU` with the ladder words of the walk, and each
front word is in a covered copy class, or it is a source word alone in its class. -/
theorem recordedU_poolClasses {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K}
    {cap : Nat} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    PoolReachedU (fun _ => LadderWord f.result.opening.ladder) o.pool o.builder ∧
      FrontClasses o.builder o.transcript := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  obtain ⟨-, ready, empty, -⟩ := recordedFrontU_state hc hr front
  have hs := recordedFrontU_forest front
  have seedFront : AllocatedFront a t := by
    have run := seed
    change ((Sponge.new _ ws).run b).bind _ = _ at run
    obtain ⟨⟨sp,c⟩,-,last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    exact fun j hj => by simp at hj
  have classes : FrontClasses f.builder f.transcript :=
    FrontBacked.classes hs (walkU_frontBacked (seed_backed seed) walk) empty (walkU_frontAllocated seedFront walk)
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨folds, depth⟩ := (readAnnouncedU_ladderClasses l r).run sizes
  rw [← ladderEq] at folds depth
  exact ((verifyWhirU_poolClasses f.result.opening hs empty ready.2 classes
    (walkU_basis_keeps (inv := growthInvariant) walk) (walkU_basis_quiet walk) depth (.inr folds)).run opening).2.2

/-- Each front word of a complete recording is in a covered copy class, or it is a source word alone in its class. -/
theorem recordedU_frontClasses {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K}
    {cap : Nat} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    FrontClasses o.builder o.transcript :=
  (recordedU_poolClasses hc hr front opening).2

/-- Each front word of a complete recording has a compact address (the second field of `TraceBounds.ready`). -/
theorem recordedU_front_addresses {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K}
    {cap : Nat} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    ∀ j ∈ o.transcript.front, j < o.builder.parent.size ∧ Addressable o.builder j := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  have backed : FrontBacked f.builder f.transcript := walkU_frontBacked (seed_backed seed) walk
  have frontEmpty := (recordedFrontU_state hc hr front).2.2.1
  have cells : PendingCells f.builder f.transcript.sponge.pending := by
    rw [frontEmpty]
    exact fun x m => nomatch m
  have reaches : FrontReaches o.builder o.transcript :=
    (verifyWhirU_reaches poolOpeningsReach f.result.opening (walkU_basis_keeps (inv := growthInvariant) walk)).run
      (backed.reaches cells) opening
  exact frontReaches_address (recordedU_forest front opening) reaches
    ((verifyWhirU_empty poolOpenings_empty f.result.opening).run frontEmpty opening)
    (recordedU_frontClasses hc hr front opening)

/-- The words that the serializer reads in the encoding of a complete recording have compact addresses (the
coverage of `encodedU`, the twin of the third field of `TraceBounds.ready` with `bytecode_addresses`). -/
theorem recordedU_encoding_words (pending : PendingRecords) {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code :
                                                                                                                List K}
    {cap : Nat} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    EncodingWordsPool (encodedU f o) (fun j => j < o.builder.parent.size ∧ Addressable o.builder j) := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  have ready := recordedU_ready hr front opening
  have ports : o.builder.circuit.ports =
      (publicPortList (a.circuit.ports.toList) f.result.bytecodePoint f.result.bytecodeValue).toArray := by
    rw [recordedOpeningU_ports front opening, ← walkU_port_order walk]
  have encodingFront : EncodingWordsU (encodedU f o).toFront
      (fun j => j < o.builder.parent.size ∧ Addressable o.builder j) :=
    ⟨⟨recordedU_front_addresses hc hr front opening,⟨fun _ m => by simp [encodedU] at m,
      bytecode_addresses ready ports⟩⟩,pending.unitAddresses hc hr front opening⟩
  have hb := recordedU_forest front opening
  obtain ⟨-, -, -, -, -, -, cells, -, -, -, active, -⟩ := recordedFrontU_state hc hr front
  have heights := (verifyWhirU_heightAddresses f.result.opening (walkU_basis_keeps (inv := growthInvariant) walk)
    (fun slot m => (cells.2.2.2.1 slot m).2.2.2.1) opening (growthInvariant.refl _) hb ready).2
  refine PoolReachedU.encodingWords hb ready (fun j ⟨v, hv, c, hc', hj⟩ => ?_) encodingFront
    (pending.rowAddresses hc hr front opening) (recordedU_poolClasses hc hr front opening).1
  obtain ⟨slot, hslot, hv⟩ := List.mem_flatMap.mp hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact verifyWhirU_activeWords f.result.opening opening (pending.unitAddresses hc hr front opening) slot hslot c hc'
      j hj
  · obtain ⟨bound, h⟩ := heights slot hslot (active slot hslot) v hv c hc' j hj
    exact ⟨bound, h.elim id (pending.heightProducts hc hr front opening slot hslot v hv c hc' j hj)⟩

theorem below_of_bound {v : Val} {b : Builder} (h : ValBound v b) (size : b.parent.size = b.values.size) :
    Pins.Below b.parent.size v := by
  intro w hw
  unfold Pins.Whir.cellWords at hw
  cases hv : v.cells with
  | none => simp [hv] at hw
  | some x => rw [hv] at hw; rw [size]; exact h x hv w hw

/-- The erased pin classes of each complete recording are consistent (the field `TraceBounds.pins`). -/
theorem recordedU_pins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {cap : Nat}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    ErasedPinsConsistent o.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  obtain ⟨st, -, quiet⟩ := Pins.Front.recordedFrontU_pins hr front
  obtain ⟨-, ready, -, -, target, -, cells, -⟩ := recordedFrontU_state hc hr front
  obtain ⟨alloc, readyA, -, -, -⟩ := initial_prefix pub seed rfl
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨final, slots⟩ :=
    readAnnouncedU_ladderPins hr alloc readyA sizes ((readAnnouncedU_constantStack l r).run sizes)
  rw [← ladderEq] at final slots
  have whirPins : Pins.PinState o.builder :=
    (Pins.verifyWhirU_pins poolOpeningsPins st ready.2 quiet (below_of_bound target st.size)
      (fun lv m => ⟨below_of_bound (cells.2.2.2.1 lv m).1 st.size,
        fun q mq => below_of_bound ((cells.2.2.2.1 lv m).2.2.2.2.2.1 q mq) st.size⟩)
      (fun x m => below_of_bound (cells.2.2.2.2 x m) st.size) final slots).run opening
  exact Pins.erasedPins_of_pinState (recordedU_forest front opening) whirPins (recordedU_zero_external front opening)

end VerifierCircuit.Proof
