module

public import Pi2.Complete.Algebra.Stream
public import Pi2.Circuit.Words
import Pi1.Complete.Sync
import Base.Facts
public import Pi2.Complete.Iface
public import Pi2.Sound.Chals
import Pi1.Bytes
import LeanPcs.OpenPruned

/-!
# The verifier on the honest stream

`Pi2.Sound.verifyWith_eq`: the verifier is the chain of SHAKE256 calls over the stream's segments, then arithmetic. On
the honest stream (`streamOf`'s: the reads, `W`'s and `Q`'s commitments, the fold values and `σ(t)`), the segments are
its parts, so the chain is the prover's and the reduction reads back what the prover sent.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Spec.Field Spec.Keccak Spec Spec.Pi2 Pi2.Sound Pi2.Piop

/-- A commitment takes `64` bytes. -/
theorem comBytes_length (c : Spec.LeanPcs.Commitment) : (comBytes c).length = 64 := by
  simp [comBytes, Pi1.Bytes.length_scalarBytes, LeanPcs.digestBytes_length]

/-- The verifier's view of the honest stream before `t`: the claim hashes, `W`'s and `Q`'s commitments, `α, γ, t`. -/
def honestHead (statement reads : Bytes) (wc qc : Spec.LeanPcs.Commitment) (α γ t : E) : Head :=
  Pi2.Sound.headOf (statementWords statement) (slice reads 0 40) (slice reads 40 80) (slice reads 80 120)
    ((Spec.LeanPcs.digestBytes wc.root).take 16) ((Spec.LeanPcs.digestBytes wc.root).drop 16) (Pi1.scalarBytes
      wc.oodValue)
    ((Spec.LeanPcs.digestBytes qc.root).take 16) ((Spec.LeanPcs.digestBytes qc.root).drop 16) (Pi1.scalarBytes
      qc.oodValue)
    α γ t

/-- A slice starting at `A`'s length in `A ++ B` is a slice of `B`. -/
theorem slice_app_right (A B : Bytes) (a b : Nat) (h : A.length = a) (hb : a ≤ b) :
    slice (A ++ B) a b = slice B 0 (b - a) := by
  subst h; simp [slice, List.drop_append_of_le_length (le_refl _)]

/-- **The honest stream's segments**: the reads and `W`'s commitment, `Q`'s, the tail. -/
theorem segs_honest (R W Q T : Bytes) (hR : R.length = 120) (hW : W.length = 64) (hQ : Q.length = 64)
    (hT : T.length = 216) :
    segs (R ++ W ++ Q ++ T) 0 0 valuesBlocks = [R ++ W, Q, T] := by
  have hl : (R ++ W ++ Q ++ T).length = 464 := by simp [hR, hW, hQ, hT]
  simp only [valuesBlocks, headBlocks, List.cons_append, List.nil_append, segs, List.sum_cons, List.sum_nil,
    List.sum_replicate, hl]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [slice, List.drop_append, List.take_append, hR, hW, hQ, hT, List.take_of_length_le, List.drop_of_length_le]

variable (g : KeccakState → KeccakState)

theorem chainWith_three (st s1 s2 s3 : Bytes) :
    (chainWith (pg g) st [s1, s2, s3] : List Bytes) =
      [rg g (st ++ s1), rg g ((rg g (st ++ s1)).take Pi1.stateBytes ++ s2),
        rg g ((rg g ((rg g (st ++ s1)).take Pi1.stateBytes ++ s2)).take Pi1.stateBytes ++ s3)] := rfl

/-- The stream's first chunks are the three reads and `W`'s root halves and answer. -/
theorem chunks_head (R Q T : Bytes) (c : Spec.LeanPcs.Commitment) (hR : R.length = 120) :
    chunks (R ++ (comBytes c ++ (Q ++ T))) 0 [40, 40, 40, 16, 24, 24] =
      [slice R 0 40, slice R 40 80, slice R 80 120, (Spec.LeanPcs.digestBytes c.root).take 16,
        (Spec.LeanPcs.digestBytes c.root).drop 16, Pi1.scalarBytes c.oodValue] := by
  have hD := LeanPcs.digestBytes_length c.root
  have hO := Pi1.Bytes.length_scalarBytes c.oodValue
  simp [comBytes, chunks, slice, List.drop_append, List.take_append, hR, hD, hO, List.take_of_length_le,
    List.drop_of_length_le]

/-- The chunks at byte `184` are `Q`'s root halves and answer. -/
theorem chunks_mid (R W T : Bytes) (c : Spec.LeanPcs.Commitment) (hR : R.length = 120) (hW : W.length = 64) :
    chunks (R ++ (W ++ (comBytes c ++ T))) 184 [16, 24, 24] =
      [(Spec.LeanPcs.digestBytes c.root).take 16, (Spec.LeanPcs.digestBytes c.root).drop 16, Pi1.scalarBytes
        c.oodValue] := by
  have hD := LeanPcs.digestBytes_length c.root
  have hO := Pi1.Bytes.length_scalarBytes c.oodValue
  simp [comBytes, chunks, slice, List.drop_append, List.take_append, hR, hW, hD, hO, List.drop_of_length_le]

/-- The chunks at byte `248` are the eight fold values and `σ(t)`. -/
theorem chunks_tail (R W Q : Bytes) (hR : R.length = 120) (hW : W.length = 64) (hQ : Q.length = 64)
    (f0 f1 f2 f3 f4 f5 f6 f7 σ : E) :
    chunks (R ++ (W ++ (Q ++ ([f0, f1, f2, f3, f4, f5, f6, f7].flatMap Pi1.scalarBytes ++ Pi1.scalarBytes σ)))) 248
        [24, 24, 24, 24, 24, 24, 24, 24, 24] = [f0, f1, f2, f3, f4, f5, f6, f7, σ].map Pi1.scalarBytes := by
  simp [chunks, slice, List.drop_append, hR, hW, hQ, Pi1.Bytes.length_scalarBytes, List.take_of_length_le,
    List.drop_of_length_le]

/-- **The verifier off any three rates on the honest stream** (D8t): refused exactly when `valuesAll` is zero at
the rates' challenges (`α, γ` the first's). -/
theorem verifyCore_values_honest (spec : VerifierSpec) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment) (x : FoldInputs) (hx : (foldValues x).length = 8) (s1 s3 s4 : Bytes) :
    verifyCore .values spec (statementWords publicInput) (reads ++ comBytes wc ++ comBytes qc ++ tailBytes x)
        [s1, s3, s4] =
      let head := honestHead publicInput reads wc qc (chalOf s1) (Pi1.challengeAt s1 1) (chalOf s3)
      if valuesAll spec head (foldValues x).toArray (sigmaAt x) = 0 then none
      else some (valuesReduced spec head (foldValues x).toArray (sigmaAt x) (chalOf s4)) := by
  have hT : (tailBytes x).length = 216 := by
    simp [tailBytes, Pi1.Bytes.length_scalarBytes, List.length_flatMap, hx]
  obtain ⟨σ, hσ⟩ : ∃ σ, sigmaAt x = σ := ⟨_, rfl⟩
  match hfs : foldValues x, hx with
  | [f0, f1, f2, f3, f4, f5, f6, f7], _ =>
    have hTx : tailBytes x = [f0, f1, f2, f3, f4, f5, f6, f7].flatMap Pi1.scalarBytes ++ Pi1.scalarBytes σ := by
      rw [tailBytes, hfs, hσ]
    have hlen : (reads ++ comBytes wc ++ comBytes qc ++ tailBytes x).length = 464 := by
      simp [hreads, comBytes_length, hT]
    simp only [verifyCore, streamLen, hlen, blocksOf, tailOf, valuesBlocks, headBlocks, List.cons_append,
      List.nil_append, results, List.sum_cons, List.sum_nil, List.sum_replicate, coreOf, List.headD_cons,
      List.tail_cons, List.map_cons, List.map_nil]
    norm_num
    rw [chunks_head _ _ _ _ hreads, chunks_mid _ _ _ _ hreads (comBytes_length _), hTx,
      chunks_tail _ _ _ hreads (comBytes_length _) (comBytes_length _), hσ]
    simp only [coreValues, viewValues, List.map_cons, List.map_nil, Pi1.Complete.scalarOfBytes_scalarBytes,
      Option.bind_some, honestHead]
    rfl

/-- **The verifier on the honest stream**: the chain of the prover's states, the reads back, one check. -/
theorem verifyWith_honest (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = .values) (hl : inst.spec.logRow = 3) (claim reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment)
    (x : FoldInputs) (hx : (foldValues x).length = 8) :
    Id.run (inst.verifyWith (pg g) claim (reads ++ comBytes wc ++ comBytes qc ++ tailBytes x)) =
      match publicInputOf claim with
      | none => none
      | some publicInput =>
        let st1 := kg g (kg g (Fold.values.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let r1 := rg g (kg g (Fold.values.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let st3 := kg g (st1 ++ comBytes qc)
        let st4 := kg g (st3 ++ tailBytes x)
        let head := honestHead publicInput reads wc qc (Pi1.challengeOf st1) (Pi1.challengeAt r1 1)
          (Pi1.challengeOf st3)
        if valuesAll inst.spec head (foldValues x).toArray (sigmaAt x) = 0 then none
        else some (valuesReduced inst.spec head (foldValues x).toArray (sigmaAt x) (Pi1.challengeOf st4)) := by
  have hT : (tailBytes x).length = 216 := by
    simp [tailBytes, Pi1.Bytes.length_scalarBytes, List.length_flatMap, hx]
  rw [verifyWith_eq (pg g) inst .values hr hf hl]
  cases publicInputOf claim with
  | none => rfl
  | some publicInput =>
    simp only [blocksOf]
    rw [segs_honest _ _ _ _ hreads (comBytes_length _) (comBytes_length _) hT]
    simp only [Base.id_bind, id_map, Id.run, chainWith_three]
    exact verifyCore_values_honest inst.spec publicInput reads hreads wc qc x hx _ _ _

theorem take_drop_40 (D : Bytes) (hD : D.length = 40) : D.take 16 ++ (D.drop 16).take 24 = D := by
  rw [List.take_of_length_le (l := D.drop 16) (by simp [hD]), List.take_append_drop]

/-- **What the reduction draws up to `t` on the honest stream**: the chain of the prover's states. -/
theorem headOf_honest (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash]) (claim reads : Bytes)
    (hreads : reads.length = 120) (wc qc : Spec.LeanPcs.Commitment) (T : Bytes) (publicInput : Bytes)
    (hp : publicInputOf claim = some publicInput) :
    headOf (pg g) inst claim (reads ++ comBytes wc ++ comBytes qc ++ T) =
      let st1 := kg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
      let r1 := rg g (kg g (inst.spec.fold.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
      let st3 := kg g (st1 ++ comBytes qc)
      some (honestHead publicInput reads wc qc (Pi1.challengeOf st1) (Pi1.challengeAt r1 1) (Pi1.challengeOf st3)) := by
  unfold headOf
  simp only [hp, hr, readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, StateT.run']
  have hrc' : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [OptionT.run_map, hrc', runC_bind, runC_take, runC_sample, runC_samplePair, runC_pure, Chan.init,
    Base.id_bind, id_map, Base.id_pure, chalOf, take_rg, rg, Id.run]
  have hD := LeanPcs.digestBytes_length wc.root
  have hO := Pi1.Bytes.length_scalarBytes wc.oodValue
  have hD' := LeanPcs.digestBytes_length qc.root
  have hO' := Pi1.Bytes.length_scalarBytes qc.oodValue
  simp (disch := omega) only [zero_add, comBytes, List.append_assoc, List.length_append, hreads, hD, hO,
      hD', hO', slice,
      tsub_zero, List.drop_append, List.drop_zero, zero_tsub, List.take_append, Nat.sub_eq_zero_of_le, List.take_zero,
      List.append_nil, ite_eq_left, add_tsub_cancel_left, List.nil_append, Nat.reduceAdd, Nat.reduceSub,
      List.length_drop, List.cons_append, le_add_iff_nonneg_right, zero_le, ↓reduceIte, tsub_self,
      List.drop_of_length_le, List.take_of_length_le, Option.map_some, honestHead, Sound.headOf,
      List.take_append_drop, Option.some.injEq, Head.mk.injEq, List.append_cancel_left_eq, true_and,
      Spec.Pi1.seedWith]
  exact ⟨by simp [hashLimbs, slice], take_drop_40 _ hD, take_drop_40 _ hD', trivial⟩

end Pi2.Complete.Alg

end
