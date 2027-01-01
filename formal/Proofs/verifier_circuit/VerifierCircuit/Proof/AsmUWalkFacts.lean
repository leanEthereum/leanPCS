module

public import VerifierCircuit.Proof.ComposeUCorrect
public import VerifierCircuit.Proof.AsmUOpeningForward

/-! # The facts of the walk of a range

WHIR on the pool records after the front recording of the empty proof (`recordedOpeningU_empty`). The three
directions of the assembly give the fields of `ComposeU.WalkFacts` for the range of each admitted capacity, with the
entry relation `OpeningInputU` (`walkFacts_of_pending`). The open facts are the fields of `PendingRecords`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (bytecodeWords)

/-- WHIR on the pool records after the front recording of the empty proof (the twin of `OpeningPhases.empty`). -/
theorem recordedOpeningU_empty {code : List K} {cap : Nat} {r : Universal.Range}
    {l : LeanVM.Protocol.Verifier.Layout} (hc : Universal.Range.ofCapacity code cap = some r) (hr : r.layout code =
                                                                                                some l)
    {f : FrontTraceU} (front : recordedFrontU l r code (Vector.replicate 32 0) [] f) : ∃ o, recordedOpeningU f o := by
  obtain ⟨hs,ht,empty,zero,htarget,hroot,cells,shape,nonempty,lanes,active,inK,stackHint,rateHint,basis⟩ :=
    recordedFrontU_state hc hr front
  obtain ⟨config,read⟩ := recordedFrontU_hintsRead hc hr front
  have entries : f.result.opening.ladder.lanes.entries ≠ [] := by
    have low := read.lanes.1
    have high := read.lanes.2.1
    exact List.ne_nil_of_length_pos (by omega)
  have grind : GrindRecords := ⟨grindSampleIf_records⟩
  obtain ⟨⟨fold,pool⟩,v,c,levels,-,-,-,-⟩ := levelsAndLast_records openRecords grind hs ht empty zero
    f.result.opening htarget hroot cells shape nonempty ⟨lanes.1, lanes.2.1, entries⟩ active inK stackHint rateHint
    fun q pt hq zq hpt len => (basis q pt hq zq hpt len).records
  obtain ⟨sizes,hsizes,q,d,closed⟩ := poolClose_empty hr front shape active read levels
  refine ⟨⟨fold.folds,q,v,d⟩,?_⟩
  unfold recordedOpeningU
  rw [verifyWhir_split]
  simp [StateT.run_bind, nonempty, levels, hsizes, closed]
  rfl

/-- The walk of the range of each admitted capacity and WHIR on the pool have the facts that the composition takes. -/
theorem walkFacts_of_pending (pending : PendingRecords) :
    ∀ p cap, Statement.Admitted p cap → ∀ r l, Universal.Range.ofCapacity (bytecodeWords p) cap = some r →
      r.layout (bytecodeWords p) = some l → ∃ entry, ComposeU.WalkFacts p cap r l entry := by
  intro p cap _ r l hc hr
  exact ⟨OpeningInputU, {
    pool := poolOpenings_topology
    existsRun := walkU_records hc hr _ _
    extract := fun front _ base holds pub input rest => recordedFrontU_extract hc hr front base holds pub input rest
    replay := fun front fit => recordedFrontU_replay p hc hr front fit
    empty := fun front => recordedOpeningU_empty hc hr front
    openingExtract := fun front opening w base holds => recordedOpeningU_extract hc hr front opening w base holds
    openingReplay := fun front honest entered opening done =>
      recordedOpeningU_replay hc hr front honest entered opening done
    ready := fun front opening => recordedU_ready hr front opening
    words := fun front opening => recordedU_encoding_words pending hc hr front opening
    pins := fun front opening => recordedU_pins hc hr front opening }⟩

end VerifierCircuit.Proof
