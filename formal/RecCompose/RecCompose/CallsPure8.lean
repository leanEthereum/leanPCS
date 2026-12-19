-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The contract is `formal/RecStatement`'s
-- (`RecStatement/Security8.lean`: `contract8With`, `pcsCalls7`, `RecProof.openings7`, the experiment
-- `recSoundnessExperiment8`; `RecStatement/Security.lean`: `pcsOpenWords`, `contractPi1Openings`); the port of
-- `CallsPure.lean` to π2v8.
import RecCompose.Pi2Run8
import RecCompose.CallsPure
import RecCompose.Part1
import RecCompose.Part2
import RecStatement.Security8

/-!
# π2v8's contract: its π1 openings are the declared claims (`DeclaredGood8`, `DeclaredClaims8`)

`CallsPure.lean` for π2v8. On every outcome of `recSoundnessExperiment8` whose contract accepts, the declared π1
claims decode to the contract's π1 openings (`declaredGood8`) and they are three (`declaredClaims8`), the stream having
the length π2v8's run reads (`pi2Bytes8`).

* the contract's claims are the declared π1 claims followed by π2v8's three (`pcsCalls7`, its encoded π1 claims
  dropped: `pcsCalls7_length`), six of them, so the declared ones are three; a proof's openings (`openings7`) are six;
* the helper lemmas (`holds_pcsOpenWords`, `holds_forIn_and`, `contractPi1Openings_some`) are `CallsPure.lean`'s.
-/

set_option linter.unusedSectionVars false

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open OracleComp OracleSpec Common

/-- **`DeclaredClaims` for π2v8**: on every accepted outcome of `recSoundnessExperiment8`, the proof declares three π1
claims and its stream has the length π2v8's run reads. -/
def DeclaredClaims8 (D : RecDeployment) : Prop :=
  ∀ (A : RecAdversary), ∀ z ∈ support (recSoundnessExperiment8 D A), (acc z) = true →
    (prf z).pi1Claims.length = 3 ∧
      (prf z).stream.size = pi2Bytes8 (Spec8.of (D.circuitAt (rts z).pi1)).spec7.spec

/-- **`DeclaredGood` for π2v8**: on every outcome of `recSoundnessExperiment8`, `CallsGood`. -/
def DeclaredGood8 (D : RecDeployment) : Prop :=
  ∀ (A : RecAdversary), ∀ z ∈ support (recSoundnessExperiment8 D A), CallsGood z

theorem pcsCalls7_length (c : Circuit) (pi1 : List (List CallWord)) (sr : List UInt8) (so : E)
    (stream : Array UInt8) (r : Reduced7) : (pcsCalls7 c pi1 sr so stream r).length = pi1.length + 3 := by
  simp [pcsCalls7]

section Generic

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The contract accepts only with three declared π1 claims, its first three claims, which decode, and a stream of
the length π2v8's run reads** (`pi2Bytes8`, `runWith8_post`). -/
theorem contractWith8_post (F : KeccakState → m KeccakState) (D : RecDeployment) (roots : RecSetupRoots)
    (input : Vector UInt8 32) (proof : RecProof) :
    Holds (D.contract8With F roots input proof) fun x ↦ x.1 = true →
      (proof.pi1Claims.length = 3 ∧ ∃ ops, proof.pi1Claims.mapM claimOfWords = some ops ∧
        contractPi1Openings x.2 = some ops) ∧
      proof.stream.size = pi2Bytes8 (Spec8.of (D.circuitAt roots.pi1)).spec7.spec := by
  unfold RecDeployment.contract8With
  refine holds_bind (holds_true _) fun iv _ ↦ holds_bind (runWith8_post F _ _ _ _ _) fun o ho ↦ ?_
  split
  · exact holds_pure fun h ↦ absurd h (by simp)
  · rename_i r hr
    have hsz := (ho.1 r hr).1
    split_ifs with hacc
    · exact holds_pure fun h ↦ absurd h (by simp)
    dsimp only
    split_ifs with hdec hlen
    · exact holds_pure fun h ↦ absurd h (by simp)
    · exact holds_pure fun h ↦ absurd h (by simp)
    · refine holds_bind (holds_forIn_and (fun x ↦ (claimOfWords x.1).isSome) _ (fun x b ↦ ?_) _ true)
        fun ok hok ↦ holds_pure fun h ↦ ?_
      · obtain ⟨words, p⟩ := x
        simp only
        exact holds_bind (holds_pcsOpenWords F words p) fun c hc ↦ holds_pure ⟨c, rfl, hc⟩
      · simp only at h
        obtain ⟨-, hdec'⟩ := hok h
        set enc := pcsCalls7 (D.circuitAt roots.pi1).circuit (pi1CallsWith D.pi1Calls roots.pi1)
          (digestBytes roots.pi2) roots.pi2Ood proof.stream r with henc
        have hlenE : enc.length = D.pi1Calls.length + 3 := by
          rw [henc, pcsCalls7_length]
          simp [pi1CallsWith]
        have hlen' : (proof.pi1Claims ++ enc.drop D.pi1Calls.length).length = 6 := by simpa using hlen
        have h3 : proof.pi1Claims.length = 3 := by
          rw [List.length_append, List.length_drop, hlenE] at hlen'
          omega
        have hopen : proof.openings7.length = 6 := rfl
        obtain ⟨ops, hops⟩ := contractPi1Openings_some (proof.pi1Claims ++ enc.drop D.pi1Calls.length)
          fun words hw ↦ by
            have hwc : words ∈ proof.pi1Claims ++ enc.drop D.pi1Calls.length := List.mem_of_mem_take hw
            have hfst : ((proof.pi1Claims ++ enc.drop D.pi1Calls.length).zip proof.openings7).map Prod.fst =
                proof.pi1Claims ++ enc.drop D.pi1Calls.length :=
              List.map_fst_zip (by rw [hlen', hopen])
            rw [← hfst] at hwc
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hwc
            exact hdec' x hx
        refine ⟨⟨h3, ops, ?_, hops⟩, hsz⟩
        rw [← hops]
        unfold contractPi1Openings
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

end Generic

/-! ## On the experiment's outcomes -/

/-- The outcomes' fact. -/
theorem outcomes8_post (D : RecDeployment) (A : RecAdversary) :
    ∀ z ∈ support (recSoundnessExperiment8 D A), acc z = true →
      ((prf z).pi1Claims.length = 3 ∧ ∃ ops, (prf z).pi1Claims.mapM claimOfWords = some ops ∧
        contractPi1Openings (cls z) = some ops) ∧
      (prf z).stream.size = pi2Bytes8 (Spec8.of (D.circuitAt (rts z).pi1)).spec7.spec := by
  refine holds_support ?_
  unfold recSoundnessExperiment8 runWithRandomPermutation
  refine holds_run' (holds_simulateQ _ ?_) []
  refine holds_bind (holds_true _) fun trees _ ↦ holds_bind (holds_true _) fun zt _ ↦ ?_
  obtain ⟨z, transcript⟩ := zt
  refine holds_bind (contractWith8_post queryPermutation D trees.roots z.1 z.2) fun ac hac ↦ ?_
  obtain ⟨accepted, calls⟩ := ac
  exact holds_pure hac

/-- **`DeclaredGood8`**: on every accepted outcome, the declared π1 claims decode to the contract's π1 openings. -/
theorem declaredGood8 (D : RecDeployment) : DeclaredGood8 D :=
  fun A z hz ha ↦ (outcomes8_post D A z hz ha).1.2

/-- **`DeclaredClaims8`**: on every accepted outcome, the proof declares three π1 claims, π1-rec4's graph's count. -/
theorem declaredClaims8 (D : RecDeployment) : DeclaredClaims8 D := by
  intro A z hz ha
  exact ⟨(outcomes8_post D A z hz ha).1.1, (outcomes8_post D A z hz ha).2⟩

end RecCompose

/-- info: 'RecCompose.declaredGood8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.declaredGood8

/-- info: 'RecCompose.declaredClaims8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.declaredClaims8
