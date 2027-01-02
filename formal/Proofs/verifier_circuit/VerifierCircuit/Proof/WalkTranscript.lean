module

public import VerifierCircuit.Proof.WalkRun
import LeanVM.Protocol.OpenPruned
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile (takeScalar_toBytes_append takeDigest_digestBytes_append)

/-- An observation keeps the front and absorbs the value into the sponge, which has no ground value. -/
theorem observe_read (w : Word → UInt64) (hz : w 0 = 0) (ho : readExt w oneExt = 1)
    (v : Val) (t : Transcript) : Reads w ((Transcript.observe v).run t) (fun (_,u) =>
      u.front = t.front ∧ t.sponge.ground = none ∧ readSponge w u.sponge =
        Id.run (absorb (m := Id) keccakF1600 (readSponge w t.sponge) (eval w v) dsObserve)) := by
  cases hg : t.sponge.ground with
  | none =>
    simp only [Transcript.observe, StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,pure_bind,
        bind_assoc] 
    change Reads w (t.sponge.absorb v 1 >>= fun s => pure ((),{t with sponge := s})) _
    apply (absorb_reads w hz ho _ _ 1 hg).bind (fun s => Reads.pure w _ (P := (· = ((),{t with sponge := s}))) rfl)
    rintro s _ hs rfl
    exact ⟨rfl,True.intro,hs⟩
  | some c =>
    constructor
    intro s x u h
    simp [Transcript.observe, Sponge.absorb, hg, StateT.run_bind, StateT.run_monadLift] at h

theorem next_prefix (w : Word → UInt64) (t : Transcript) :
    Reads w (Transcript.next.run t) (fun (v,u) => ∃ xs, u.front.toList = t.front.toList ++ xs ∧
      u.sponge = t.sponge ∧ frontBytes w xs = (eval w v).toBytes) := by
  constructor
  intro s x q h hq
  change some _ = some _ at h
  cases h
  refine ⟨hq, [s.values.size, s.values.size + 1, s.values.size + 2], ?_, rfl, ?_⟩
  · simp [Array.toList_push]
  · simp [frontBytes,eval,Val.fromLimbs,readExt,E.toBytes,E.limb,K.toBytes]

theorem nextScalar_stock (w : Word → UInt64) (hz : w 0 = 0) (ho : readExt w oneExt = 1) :
    WalkReads w Transcript.nextScalar VerifierProgram.readScalar (eval w) := by
  intro t
  unfold Transcript.nextScalar
  rw [StateT.run_bind]
  apply (next_prefix w t).bind (Q := fun vu aq => aq.1 = vu.1 ∧ aq.2.front = vu.2.front ∧
    vu.2.sponge.ground = none ∧ readSponge w aq.2.sponge =
      Id.run (absorb (m := Id) keccakF1600 (readSponge w vu.2.sponge) (eval w vu.1) dsObserve))
  · rintro ⟨v,u⟩
    rw [StateT.run_bind]
    apply (observe_read w hz ho v u).bind (fun p => Reads.pure w _ (P := (· = (v,p.2))) rfl)
    rintro ⟨_,q⟩ _ h rfl
    exact ⟨rfl,h⟩
  · rintro ⟨v,u⟩ ⟨a,q⟩ ⟨xs,hxs,hs,hb⟩ ⟨rfl,hq,hg,ha⟩
    refine ⟨xs,[eval w a],(congrArg Array.toList hq).trans hxs,?_⟩
    intro rest roots log
    rw [hs] at hg ha
    simp only [stockRun, stockState, VerifierProgram.readScalar, run, hb, takeScalar_toBytes_append]
    have ground : (readSponge w t.sponge).ground = none := by simp [readSponge,hg]
    simp only [ground, bind]
    rw [ha]
    rfl

theorem sample_stock (w : Word → UInt64) (hz : w 0 = 0) (h₁ : w 1 = 1) :
    WalkReads w Transcript.sample VerifierProgram.sampleChallenge (eval w) := by
  intro t
  simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,StateT.run_monadLift,
      bind_assoc,pure_bind]
  change Reads w (t.sponge.sample >>= fun (v,s) => pure (v,{t with sponge := s})) _
  apply (sample_reads w hz h₁ t.sponge).bind (fun vs => Reads.pure w _ (P := (· = (vs.1,{t with sponge := vs.2}))) rfl)
  rintro ⟨v,s⟩ _ hs rfl
  refine ⟨[],[],by simp,?_⟩
  intro rest roots log
  simp only [stockRun, stockState, frontBytes, List.flatMap_nil, List.nil_append, List.append_nil,
    VerifierProgram.sampleChallenge, run, bind]
  change (eval w v, readSponge w s) = squeeze (m := Id) keccakF1600 (readSponge w t.sponge) at hs
  rw [← hs]
  rfl

private def digestWords : Walk Digest := do
  return #v[← Transcript.word, ← Transcript.word, ← Transcript.word, ← Transcript.word]

private theorem digest_prefix (w : Spec.VerifierCircuit.Word → UInt64) (t : Transcript) :
    Reads w (digestWords.run t) (fun (d,u) => u.front.toList = t.front.toList ++ d.toList ∧ u.sponge = t.sponge) := by
  constructor
  intro s x q h hq
  change some _ = some _ at h
  cases h
  exact ⟨hq,by simp [Array.toList_push],rfl⟩

/-- The root read appends its dimensions and both observed halves to the stock history. -/
theorem nextDigest_stock (w : Word → UInt64) (hz : w 0 = 0) (ho : readExt w oneExt = 1)
    (t : Transcript) (h width : Nat) : Reads w (Transcript.nextDigest.run t) (fun (d,u) =>
      u.front.toList = t.front.toList ++ d.toList ∧ ∀ rest roots log,
      let root := d.map w
      let halves := digestHalves root
      stockRun (VerifierProgram.readCommitment h width)
        (stockState w t (frontBytes w d.toList ++ rest) roots log) =
        some ((), stockState w u rest (roots ++ [(root,h,width)])
          {log with scalars := log.scalars ++ [halves.1, halves.2]})) := by
  let a := fun (d : Digest) => Val.fromLimbs #v[d[0],d[1],0]
  let b := fun (d : Digest) => Val.fromLimbs #v[d[2],d[3],0]
  change Reads w ((digestWords >>= fun d => do Transcript.observe (a d); Transcript.observe (b d); pure d).run t) _
  rw [StateT.run_bind]
  apply (digest_prefix w t).bind (Q := fun du dq => dq.1 = du.1 ∧ dq.2.front = du.2.front ∧
      du.2.sponge.ground = none ∧ readSponge w dq.2.sponge = Id.run (absorb (m := Id) keccakF1600
        (Id.run (absorb (m := Id) keccakF1600 (readSponge w du.2.sponge) (eval w (a du.1)) dsObserve))
        (eval w (b du.1)) dsObserve))
  · rintro ⟨d,u⟩
    rw [StateT.run_bind]
    apply (observe_read w hz ho (a d) u).bind (Q := fun p dq => dq.1 = d ∧ dq.2.front = p.2.front ∧
      readSponge w dq.2.sponge = Id.run (absorb (m := Id) keccakF1600 (readSponge w p.2.sponge) (eval w (b d))
          dsObserve))
    · rintro ⟨_,q⟩
      rw [StateT.run_bind]
      apply (observe_read w hz ho (b d) q).bind (fun p => Reads.pure w _ (P := (· = (d,p.2))) rfl)
      rintro ⟨_,v⟩ _ hv rfl
      exact ⟨rfl,hv.1,hv.2.2⟩
    · rintro ⟨_,q⟩ ⟨_,v⟩ ⟨h₁,hg,ha⟩ ⟨rfl,h₂,hb⟩
      exact ⟨rfl,h₂.trans h₁,hg,by simpa only [ha] using hb⟩
  · rintro ⟨_,u⟩ ⟨d,v⟩ ⟨hf,hs⟩ ⟨rfl,hv,hg,ha⟩
    refine ⟨(congrArg Array.toList hv).trans hf,?_⟩
    intro rest roots log
    rw [hs] at hg ha
    have hb : frontBytes w d.toList = digestBytes (d.map w) := by
      simp [frontBytes,digestBytes,Vector.toList_map,List.flatMap_map,Function.comp_def]
    have half : (eval w (a d), eval w (b d)) = digestHalves (d.map w) := by
      simp [a,b,eval,Val.fromLimbs,readExt,digestHalves,hz]; rfl
    simp only [stockRun,VerifierProgram.readCommitment,stockState,run,hb,takeDigest_digestBytes_append]
    have ground : (readSponge w t.sponge).ground = none := by simp [readSponge,hg]
    simp only [ground, bind, ← half]
    rw [ha]
    rfl

end VerifierCircuit.Proof
