-- New here: the verifier's prefix on the honest stream (G's `PrefixRun`).
module

public import Pi1.Complete.Glue.Prefix.Form
public import Pi1.Complete.Glue.Prefix.Run
public import Pi1.Complete.Glue.Prefix.Congr
public import Pi1.Complete.Glue.Prefix.Sizes
public import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Glue.End
public import Pi1.Complete.Core.Rel.Count
public import Pi1.Complete.Core.Rel.Values.Check
public import Pi1.Complete.Core.Batch.Inner.Term

/-!
# The verifier's prefix on the honest stream

**`prefixRun_of`**: G's `PrefixRun` from Flock's completeness (`FlockComplete`) and the evaluated `readsAgree` (the
prover sends as many values at `t` as the verifier reads). On the honest stages, the verifier's prefix
(`reduceCombined`, normalised by `reduceCombined_eq_nf`) reads the six row counts (their range checks zero: each count
at most `2^height`), `C1`'s root and out-of-domain answer, draws the bus's challenges, reads Flock's messages
(`FlockComplete`), `C2`'s root and out-of-domain answer, draws the point, reads the values at `t`, draws the late
challenges (`Prefix.Steps`, `Prefix.Run`); what it returns is the honest output (`outE_honest`: the relations at `t` on
the trace's shape are the deployment's, `Prefix.Congr`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code

/-- The setup's words depend on a shape only through its logarithms. -/
theorem setupWords_toArray {program : Spec.KeccakVm.Program} {s s' : Shape} (hm : s.logMemory = s'.logMemory)
    (hb : s.logBytecode = s'.logBytecode) : (setupWords program s).toArray = (setupWords program s').toArray := by
  obtain ⟨lm, lb, rows⟩ := s
  obtain ⟨lm', lb', rows'⟩ := s'
  simp only at hm hb
  subst hm hb
  rfl

/-- The heap's leaf chunks do not depend on the relations' inputs. -/
theorem heapRelationsE_snd (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    (heapRelationsE shape active weights beta w m relations).2.toList = Pi1.Ids.leafChunksOf shape := by
  unfold Pi1.Ids.leafChunksOf heapRelationsE
  simp only [heapFold_snd, Array.empty_append]

/-- **The honest counts as the verifier reads them**: each at most `2^31`. -/
theorem countsRead_eq {rows : List Nat} (h : ∀ v ∈ rows, v < 2 ^ 32) :
    countsRead rows = rows.map fun v ↦ eK v.toUInt64 := by
  unfold countsRead
  refine List.map_congr_left fun v hv ↦ ?_
  rw [beWord_integerBytes (h v hv)]

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

set_option maxHeartbeats 4000000 in
/-- **What the verifier's prefix returns on the honest stages is the honest output.** -/
theorem outE_honest (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment) (s : Stages g deployment choice) :
    outE deployment.shape (publicWords choice.publicInput)
      (countBitsE deployment.shape.heights (countsRead s.trace.shape.tableRows))
      (rootScalarsOf (LeanPcs.digestBytes s.c1.commitment.root)) s.c1.commitment.oodValue s.bus (s.point, s.slices)
      (rootScalarsOf (LeanPcs.digestBytes s.c2c.commitment.root)) s.c2c.commitment.oodValue s.pointDraw
      (valuesAt s.trace s.c1.words.toArray s.f.words.toArray s.c2 (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0)
        (s.pointDraw.getD 0 0)) s.late = s.out := by
  obtain ⟨hkv, hfit⟩ := hV
  obtain ⟨-, hlen6, hrows, hheights, hlm, hlb, hpi⟩ :=
    Core.Trace.traceSizes_of hkv hfit (validate_of hD) s.htrace
  have hkey : SameKey s.trace.shape deployment.shape := ⟨hheights, hlm, hlb⟩
  have h31 : ∀ r ∈ deployment.shape.heights, r ≤ 31 := by
    have hv := validate_of hD
    unfold Shape.validate at hv
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hv
    exact hv.1.2
  have hrows32 : ∀ v ∈ s.trace.shape.tableRows, v < 2 ^ 32 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have htl : t < nTables := by rw [← hlen6]; exact ht
    have hle := hrows t htl
    rw [List.getD_eq_getElem _ _ ht] at hle
    have hh : s.trace.shape.heights.getD t 0 ≤ 31 := by
      rw [hheights]
      by_cases hl : t < deployment.shape.heights.length
      · rw [List.getD_eq_getElem _ _ hl]; exact h31 _ (List.getElem_mem hl)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    calc _ ≤ 2 ^ s.trace.shape.heights.getD t 0 := hle
      _ < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : s.c1.words.toArray = c1Of s.trace := by rw [commit_words s.hc1]; rfl
  have hf : s.f.words.toArray = setupOf s.trace deployment.program := by
    rw [commit_words s.hf]; exact setupWords_toArray hlm.symm hlb.symm
  have hcounts : countsRead s.trace.shape.tableRows = countsE s.trace.shape := countsRead_eq hrows32
  unfold Stages.out honestOut Stages.rels honestRels honestRelations relationsWith digitsAt outE
  simp only [hc1, hf, hcounts, hpi, busSquares_four, getElem!_eq_getD, hkey.heights, hkey.heap, hkey.constraintVars,
    hkey.mainRelsE, hkey.heapRelationsE]
  simp only [CombinedOut.mk.injEq, Array.size_push, List.length_append, Array.toList_push, List.length_singleton,
    true_and, ringRelation, ringMapOf]
  refine ⟨rfl, ?_⟩
  unfold Pi1.Ids.layoutsOf
  rw [heapRelationsE_snd]
  exact ⟨rfl, trivial⟩

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.heapRelationsE_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.heapRelationsE_snd
