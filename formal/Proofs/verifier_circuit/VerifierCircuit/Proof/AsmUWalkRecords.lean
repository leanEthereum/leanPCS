module

public import VerifierCircuit.Proof.WhirOpeningUPool
public import VerifierCircuit.Proof.WhirLevelUFacts
public import VerifierCircuit.Proof.FinishWhirUGrind
public import VerifierCircuit.Proof.BusTableURecords
public import VerifierCircuit.Proof.RingSwitchUWeightReplay
public import VerifierCircuit.Proof.ComposePinsUWalk
public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishPoolAddresses
public import VerifierCircuit.Proof.ComposePinsWhirURows
public import VerifierCircuit.Proof.AsmUWalkRecordsSteps
public import VerifierCircuit.Proof.AsmUCheckedBasis
public import VerifierCircuit.Proof.WhirLevelURecordsOpen
public import VerifierCircuit.Proof.SizesUAnnouncedClaimsStack
public import VerifierCircuit.Proof.SizesUAnnouncedPlace


/-! # The records of the universal circuit and the sizes of a capacity

The range and the layout of an admitted capacity and their size facts, and the recording of the walk of the range for
any input and proof hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal (Range)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input)

/-- The open facts that the records of the universal circuit take. -/
structure PendingRecords : Prop where
  /-- The cells of the selectors of the units have compact addresses. -/
  unitAddresses : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ x ∈ o.transcript.units, ∀ c ∈ x.2.2.cells, ∀ j ∈ c.toList, j < o.builder.parent.size ∧ Addressable o.builder j
  /-- The height entries after entry 0 of each level of the ladder that are two-use product outputs have
  compact addresses. -/
  heightProducts : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ slot ∈ f.result.opening.ladder.levels, ∀ x ∈ slot.height.entries.drop 1, ∀ c ∈ x.cells, ∀ j ∈ c.toList,
      twoUseProduct o.builder j → Addressable o.builder j
  /-- The entries after entry 0 of the row one-hot of each opening of the closed pool have compact addresses. -/
  rowAddresses : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ x ∈ o.pool.openings, ∀ v ∈ x.rowWords.entries.drop 1, ∀ c ∈ v.cells, ∀ j ∈ c.toList,
      j < o.builder.parent.size ∧ Addressable o.builder j

/-- The facts of the opening of each run of the walk that the records of WHIR on the pool take. -/
def OpeningRecordable (opening : Universal.Opening) (b : Builder) : Prop :=
  ValBound opening.target b ∧ Bounded opening.root b ∧ LadderCells opening.ladder b ∧
    LadderShape opening.ladder ∧ opening.ladder.levels ≠ [] ∧
    (0 < opening.ladder.lanes.high ∧ opening.ladder.lanes.high ≤ 2 ^ LeanVM.Parameters.Whir.initialFold ∧
      opening.ladder.lanes.value ≤ 2 ^ LeanVM.Parameters.Whir.initialFold) ∧
    (∀ slot ∈ opening.ladder.levels, slot.active ≠ .constant 0) ∧
    (∀ slot ∈ opening.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x) ∧
    (opening.ladder.stack.low ≤ opening.ladder.stack.value ∧
      opening.ladder.stack.value ≤ opening.ladder.stack.high) ∧
    (opening.ladder.rate.low ≤ opening.ladder.rate.value ∧ opening.ladder.rate.value ≤ opening.ladder.rate.high) ∧
    ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → Replay q (opening.basis pt) ValBound

-- Needs the walk without the public phase (#1298) and the table phase with `powers xc nTrees` (#1237).
set_option warningAsError false in
/-- The walk of the range of a capacity records from each allocated state with a ready transcript, for any hints,
and ends with no pending sponge value and an opening that WHIR on the pool can record. -/
theorem walkU_recordingStage {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
    {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (zero : s.constants[(0 : UInt64)]? = some 0)
    {ws : Digest} (hw : Bounded ws s) :
    RecordingRun s t (Universal.walk l r ws) (fun res u b =>
      u.sponge.pending = [] ∧ OpeningRecordable res.opening b) := by sorry  -- STUBBED_PROOF

/-- The public words and the transcript seed keep the pins separate, so the seed caches the constant zero. -/
private theorem seed_pinState {i : Input} {u : Bytes} {iv : Digest256} {ws : Digest} {b a : Builder}
    {t : Transcript} (pub : (publicWords i).run {} = some (ws, b))
    (seed : (Transcript.new u iv ws).run b = some (t, a)) :
    Pins.PinState a :=
  let p1 := (publicWords_pins i pub Pins.initial_pinState).state
  (Pins.Transcript.new_quiet _ _ _ seed p1.size).state p1

/-- The walk of the range of a capacity records for any input and proof hints. -/
theorem walkU_records {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) (i :
                                                                                                                    Input)
    (u : Bytes) : ∃ f, recordedFrontU l r code i u f := by
  obtain ⟨ws,b,t,a,pub,seed,sync,inputs,-⟩ := honest_front_start code i u
  obtain ⟨res,v,c,run,-⟩ :=
    walkU_recordingStage hc hr sync.allocated sync.ready (seed_pinState pub seed).zero inputs
  refine ⟨⟨res,v,c⟩,?_⟩
  change ((publicWords i).run {}).bind _ = _
  exact Option.bind_eq_some_iff.mpr ⟨_,pub,Option.bind_eq_some_iff.mpr ⟨_,seed,run⟩⟩

/-- A front recording of the range of a capacity ends allocated, with a ready transcript, no pending sponge value, the
constant zero and an opening that WHIR on the pool can record. -/
theorem recordedFrontU_state {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i :
                                                                                                                    Input}
    {u : Bytes} {f : FrontTraceU} (front : recordedFrontU l r code i u f) :
    Allocated f.builder ∧ Ready f.transcript f.builder ∧ f.transcript.sponge.pending = [] ∧
      f.builder.constants[(0 : UInt64)]? = some 0 ∧ OpeningRecordable f.result.opening f.builder := by
  have zero := (Pins.Front.recordedFrontU_pins hr front).1.zero
  change ((publicWords i).run {}).bind _ = _ at front
  obtain ⟨⟨ws,b⟩,pub,run⟩ := Option.bind_eq_some_iff.mp front
  obtain ⟨⟨t,a⟩,seed,walk⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ws',b',t',a',pub',seed',sync,inputs,-⟩ := honest_front_start code i u
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pub'.symm.trans pub))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (seed'.symm.trans seed))
  obtain ⟨res,v,c,run',hc',-,hv,empty,recordable⟩ :=
    walkU_recordingStage hc hr sync.allocated sync.ready (seed_pinState pub seed).zero inputs
  have same := walk.symm.trans run'
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨hres,hv'⟩,hc''⟩ := same
  rw [hres, hv', hc'']
  exact ⟨hc',hv,empty,hc'' ▸ zero,recordable⟩

/-- The basis of each run of the walk of the range of a capacity runs at each later bounded point of the length of the
stack. -/
theorem walkU_basis_replay {code : List K} {cap : Nat} {r : Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l)
    {s b : Builder} {t u : Transcript} {input : Digest} {res : Universal.WalkResult} (hs : Allocated s)
    (ht : Ready t s) (zero : s.constants[(0 : UInt64)]? = some 0) (hw : Bounded input s)
    (run : ((Universal.walk l r input).run t).run s = some ((res, u), b)) :
    ∀ q pt, Allocated q → b.values.size ≤ q.values.size → ListBound pt q → pt.length = res.opening.ladder.stack.high →
      Replay q (res.opening.basis pt) ValBound := by
  obtain ⟨res', u', b', run', -, -, -, -, recordable⟩ := walkU_recordingStage hc hr hs ht zero hw
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans run'))
  exact recordable.2.2.2.2.2.2.2.2.2.2

end VerifierCircuit.Proof
