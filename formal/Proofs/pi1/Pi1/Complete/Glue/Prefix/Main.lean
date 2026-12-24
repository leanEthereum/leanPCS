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

/-- A reference shape's heights are at most `31`. -/
theorem heights_le_31 (hD : deployment.shape ∈ shapes) : ∀ r ∈ deployment.shape.heights, r ≤ 31 := by
  have hv := validate_of hD
  unfold Shape.validate at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hv
  exact hv.1.2

/-- The honest trace has one row count a height of the deployment's shape. -/
theorem heights_length_rows (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) : deployment.shape.heights.length = s.trace.shape.tableRows.length := by
  obtain ⟨hkv, hfit, -⟩ := hV
  obtain ⟨-, -, -, hheights, -⟩ := Core.Trace.traceSizes_of hkv hfit (validate_of hD) s.htrace
  rw [← hheights]
  simp [Shape.heights]

/-- **The honest row counts against the heights**: each height at most `31`, each count at most `2^height`. -/
theorem heights_rows_le (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) :
    ∀ x ∈ deployment.shape.heights.zip s.trace.shape.tableRows, x.1 ≤ 31 ∧ x.2 ≤ 2 ^ x.1 := by
  obtain ⟨hkv, hfit, -⟩ := hV
  obtain ⟨-, hlen6, hrows, hheights, -⟩ := Core.Trace.traceSizes_of hkv hfit (validate_of hD) s.htrace
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_zip] at ht
  have ht1 : t < deployment.shape.heights.length := by omega
  have ht2 : t < s.trace.shape.tableRows.length := by omega
  simp only [List.getElem_zip]
  refine ⟨heights_le_31 hD _ (List.getElem_mem ht1), ?_⟩
  have hle := hrows t (by rw [← hlen6]; exact ht2)
  rw [List.getD_eq_getElem _ _ ht2, hheights, List.getD_eq_getElem _ _ ht1] at hle
  exact hle

/-- The honest row counts are below `2^32`. -/
theorem rows_lt_two_pow_32 (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) : ∀ v ∈ s.trace.shape.tableRows, v < 2 ^ 32 := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  have hlen := heights_length_rows hD hV s
  have h := heights_rows_le hD hV s _
    (List.getElem_mem (l := deployment.shape.heights.zip s.trace.shape.tableRows) (n := t) (by simp; omega))
  simp only [List.getElem_zip] at h
  calc _ ≤ 2 ^ _ := h.2
    _ < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by have := h.1; omega)

/-- **The row counts' range checks are zero** on the honest counts. -/
theorem countZeros_honest (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) :
    ∀ x ∈ countZerosE deployment.shape.heights (countsRead s.trace.shape.tableRows), x = 0 := by
  rw [countsRead_eq (rows_lt_two_pow_32 hD hV s)]
  exact countZerosE_zero _ _ (heights_rows_le hD hV s)

/-- **The honest front**: from the writer at the seed, with the row counts, `C1`'s root and out-of-domain answer
written, the bus draw gives `s.bus` and the state `s.cA`, written, on the same stream. -/
theorem stages_front (s : Stages g deployment choice) :
    let cX := (((KeccakChannel.writer s.seed).write (countsBytes s.trace.shape.tableRows)).write
      (LeanPcs.digestBytes s.c1.commitment.root)).write (scalarBytes s.c1.commitment.oodValue)
    Id.run (cX.sampleWideWith (permOf g) 4) = (s.bus, s.cA) ∧ Written s.cA ∧ s.cA.stream = cX.stream := by
  intro cX
  have hA : Id.run (cX.sampleWideWith (permOf g) 4) = (s.bus, s.cA) := by
    have h := s.hA
    rw [frontA_run] at h
    exact h
  have hwX : Written cX := (((Written.writer _).write _).write _).write _
  refine ⟨hA, ?_, ?_⟩
  · have h := written_sampleWide g hwX 4
    rw [hA] at h
    exact h
  · have h := stream_sampleWide g cX 4
    rw [hA] at h
    exact h

/-- **What the verifier's prefix returns on the honest stages is the honest output.** -/
theorem outE_honest (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment) (s : Stages g deployment choice) :
    outE deployment.shape (publicWords choice.publicInput)
      (countBitsE deployment.shape.heights (countsRead s.trace.shape.tableRows))
      (rootScalarsOf (LeanPcs.digestBytes s.c1.commitment.root)) s.c1.commitment.oodValue s.bus (s.point, s.slices)
      (rootScalarsOf (LeanPcs.digestBytes s.c2c.commitment.root)) s.c2c.commitment.oodValue s.pointDraw
      (valuesAt s.trace s.c1.words.toArray s.f.words.toArray s.c2 (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0)
        (s.pointDraw.getD 0 0)) s.late = s.out := by
  have hcounts : countsRead s.trace.shape.tableRows = countsE s.trace.shape :=
    countsRead_eq (rows_lt_two_pow_32 hD hV s)
  obtain ⟨hkv, hfit, -⟩ := hV
  obtain ⟨-, -, -, hheights, hlm, hlb, hpi⟩ :=
    Core.Trace.traceSizes_of hkv hfit (validate_of hD) s.htrace
  have hkey : SameKey s.trace.shape deployment.shape := ⟨hheights, hlm, hlb⟩
  have hc1 : s.c1.words.toArray = c1Of s.trace := by rw [commit_words s.hc1]; rfl
  have hf : s.f.words.toArray = setupOf s.trace deployment.program := by
    rw [commit_words s.hf]; exact setupWords_toArray hlm.symm hlb.symm
  unfold Stages.out honestOut Stages.rels honestRels honestRelations relationsWith digitsAt outE
  simp only [hc1, hf, hcounts, hpi, busSquares_four, getElem!_eq_getD, hkey.heights, hkey.heap, hkey.constraintVars,
    hkey.mainRelsE, hkey.heapRelationsE]
  simp only [CombinedOut.mk.injEq, Array.size_push, List.length_append, Array.toList_push, List.length_singleton,
    true_and, ringRelation, ringMapOf]
  refine ⟨rfl, ?_⟩
  unfold Pi1.Ids.layoutsOf
  rw [heapRelationsE_snd]
  exact ⟨rfl, trivial⟩

/-- **The verifier's prefix on the honest stream** (G's `PrefixRun`), from Flock's completeness and the evaluated
`readsAgree`. -/
theorem prefixRun_of (hF : FlockComplete) (hr : readsAgree = true) (_hf : Core.Values.flushesAgree = true) :
    PrefixRun := by
  intro g deployment hD choice hV s
  obtain ⟨hkv, hfit, -⟩ := id hV
  obtain ⟨hval, -, -, hheights, -⟩ := Core.Trace.traceSizes_of hkv hfit (validate_of hD) s.htrace
  -- The front: the row counts, `C1`'s root and out-of-domain answer, the bus's draw.
  obtain ⟨hA, hwA, hAs⟩ := stages_front (g := g) s
  set rows := s.trace.shape.tableRows with hrowsdef
  set c0 := KeccakChannel.writer s.seed with hc0
  set cb := countsBytes rows with hcb
  set r1 := LeanPcs.digestBytes s.c1.commitment.root with hr1
  set o1 := scalarBytes s.c1.commitment.oodValue with ho1
  set cX := ((c0.write cb).write r1).write o1 with hcX
  have hw0 : Written c0 := Written.writer _
  have hwX : Written cX := ((hw0.write _).write _).write _
  -- Flock.
  obtain ⟨point, slices, cF', B, zs, hrun, hwF, hstrF, hzs, hver⟩ :=
    hF g s.trace hval s.cA hwA (s.bus.getD 3 0)
  have hFeq : (some (point, slices), cF') = (some (s.point, s.slices), s.cF) := by
    have h1 := s.hF
    rw [show keccakR1csLogSize + deployment.shape.heights.getD opSha3 0 =
      keccakR1csLogSize + s.trace.shape.heights.getD opSha3 0 by rw [hheights], hrun] at h1
    exact h1
  simp only [Prod.mk.injEq, Option.some.injEq] at hFeq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hFeq
  -- The back: `C2`'s root and out-of-domain answer, the point draw, the values at `t`, the late draw.
  set r2 := LeanPcs.digestBytes s.c2c.commitment.root with hr2
  set o2 := scalarBytes s.c2c.commitment.oodValue with ho2
  set d1 := (s.cF.write r2).write o2 with hd1
  set p := Id.run (d1.sampleWideWith (permOf g) 5) with hp
  set vals := valuesAt s.trace s.c1.words.toArray s.f.words.toArray s.c2 (busSquares (s.bus.getD 0 0) 4)
    (s.bus.getD 1 0) (p.1.getD 0 0) with hvals
  set d2 := p.2.write (scalarsBytes vals) with hd2
  set q := Id.run (d2.sampleWideWith (permOf g) 4) with hq
  have hP : ((p.1, q.1), q.2) = ((s.pointDraw, s.late), s.cP) := by
    have h := s.hP
    rw [backPre_run] at h
    exact h
  simp only [Prod.mk.injEq] at hP
  obtain ⟨⟨hpd, hlate⟩, hcP⟩ := hP
  have hwd1 : Written d1 := (hwF.write _).write _
  have hwp : Written p.2 := written_sampleWide g hwd1 5
  have hwd2 : Written d2 := hwp.write _
  -- The stream.
  have hstream : ∀ rest : Bytes, s.cP.stream.toList ++ rest =
      cb ++ (r1 ++ (o1 ++ (B ++ (r2 ++ (o2 ++ (scalarsBytes vals ++ rest)))))) := by
    intro rest
    rw [← hcP, hq, stream_sampleWide, hd2, write_stream, hp, stream_sampleWide, hd1, write_stream, write_stream,
      hstrF, hAs, hcX, write_stream, write_stream, write_stream, hc0]
    simp [KeccakChannel.writer, KeccakChannel.start]
  -- The zeros: the row counts' range checks, then Flock's.
  refine ⟨countZerosE deployment.shape.heights (countsRead rows) ++ zs, ?_, fun rest Z ↦ ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact countZeros_honest hD hV s x hx
    · exact hzs x hx
  -- The verifier's prefix, read step by step.
  rw [reduceCombined_eq_nf deployment.shape (validate_of hD)]
  unfold nfProg prefixReads
  rw [show R (KeccakChannel.writer s.seed) (s.cP.stream.toList ++ rest) Z = R c0 (cb ++ (r1 ++ (o1 ++ (B ++
    (r2 ++ (o2 ++ (scalarsBytes vals ++ rest))))))) Z by rw [hstream]]
  rw [runC_bind, runC_counts_R g _ _ (heights_length_rows hD hV s) hw0, pure_bind]
  dsimp only
  rw [runC_bind, runC_nextRoot_R g (hw0.write _) (Pi1.Bytes.length_digestBytes _), pure_bind]; dsimp only
  rw [runC_bind, runC_nextScalar_R g ((hw0.write _).write _), pure_bind]; dsimp only
  rw [runC_bind, runC_sampleWide_R g hwX, pure_bind]; dsimp only
  rw [hA]; dsimp only
  rw [getElem!_eq_getD, show keccakR1csLogSize + deployment.shape.heights.getD opSha3 0 =
    keccakR1csLogSize + s.trace.shape.heights.getD opSha3 0 by rw [hheights], runC_bind, hver, pure_bind]
  dsimp only
  rw [runC_bind, runC_nextRoot_R g hwF (Pi1.Bytes.length_digestBytes _), pure_bind]; dsimp only
  rw [runC_bind, runC_nextScalar_R g (hwF.write _), pure_bind]; dsimp only
  rw [runC_bind, runC_sampleWide_R g hwd1, pure_bind]; dsimp only
  rw [show valuesCount = vals.length from (valuesAt_length hr _ _ _ _ _ _ _).symm, runC_bind,
    runC_nextScalars_R g hwp, pure_bind]
  dsimp only
  rw [runC_bind, runC_sampleWide_R g hwd2, pure_bind]; dsimp only
  rw [runC_pure]
  have hout := outE_honest hD hV s
  rw [← hpd, ← hlate] at hout
  rw [hout, ← hcP]
  simp [Array.append_assoc, hq, hrowsdef]

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.heapRelationsE_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.heapRelationsE_snd

/-- info: 'Pi1.Complete.Glue.prefixRun_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.prefixRun_of
