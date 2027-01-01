module

public import VerifierCircuit.Proof.FinishWhirUHeightProducts
public import VerifierCircuit.Proof.AsmUTraceBounds

/-! # The height entries after entry 0 of the ladder of a complete recording keep compact addresses

`recordedU_heightProducts` applies `verifyWhirU_heightProducts` to the recording of the walk of a range and of WHIR on
the pool, for any hints. The front recording gives the allocated height one-hots and an activity other than the
constant zero at each level of the ladder, and the pin state of the recording keeps two cached words in one copy class
only in the class of word 0 (`recordedU_pinState`). So each cell word of each height entry after entry 0 of each level
keeps a compact address, also where it is a two-use product output. This is the field `heightProducts` of
`PendingRecords`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Range)
open Security.Pi1 (Input)
attribute [local instance] growthInvariant

/-- Each complete recording has a pin state, so two cached words share a copy class only in the class of word 0. -/
theorem recordedU_pinState {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {cap : Nat}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {i : Input} {u : Bytes}
    {f : FrontTraceU} {o : OpeningTraceU} (front : recordedFrontU l r code i u f) (opening : recordedOpeningU f o) :
    Pins.PinState o.builder := by
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  obtain ⟨st, -, quiet⟩ := Pins.Front.recordedFrontU_pins hr front
  obtain ⟨-, ready, -, -, target, -, cells, -⟩ := recordedFrontU_state hc hr front
  obtain ⟨alloc, readyA, -, -, -⟩ := initial_prefix pub seed rfl
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨final, slots⟩ :=
    readAnnouncedU_ladderPins hr alloc readyA sizes ((readAnnouncedU_constantStack l r).run sizes)
  rw [← ladderEq] at final slots
  exact (Pins.verifyWhirU_pins poolOpeningsPins st ready.2 quiet (below_of_bound target st.size)
    (fun lv m => ⟨below_of_bound (cells.2.2.2.1 lv m).1 st.size,
      fun q mq => below_of_bound ((cells.2.2.2.1 lv m).2.2.2.2.2.1 q mq) st.size⟩)
    (fun x m => below_of_bound (cells.2.2.2.2 x m) st.size) final slots).run opening

/-- The height entries after entry 0 of each level of the ladder that are two-use product outputs have compact
addresses (the field `heightProducts` of `PendingRecords`). -/
theorem recordedU_heightProducts : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU}
    {o : OpeningTraceU}, recordedFrontU l r code i u f → recordedOpeningU f o →
    ∀ slot ∈ f.result.opening.ladder.levels, ∀ x ∈ slot.height.entries.drop 1, ∀ c ∈ x.cells, ∀ j ∈ c.toList,
      twoUseProduct o.builder j → Addressable o.builder j := by
  intro code cap r l hc hr i u f o front opening slot hslot x hx c hc' j hj _
  obtain ⟨ws,b,t,a,pub,seed,walk⟩ := frontU_parts front
  obtain ⟨-, -, -, -, -, -, cells, -, -, -, active, -⟩ := recordedFrontU_state hc hr front
  exact (verifyWhirU_heightProducts f.result.opening (walkU_basis_keeps (inv := growthInvariant) walk)
    (fun slot m => (cells.2.2.2.1 slot m).2.2.2.1) opening (growthInvariant.refl _) (recordedU_forest front opening)
    (recordedU_ready hr front opening) (recordedU_pinState hc hr front opening).separate slot hslot
    (active slot hslot) x hx c hc' j hj).2

end VerifierCircuit.Proof
