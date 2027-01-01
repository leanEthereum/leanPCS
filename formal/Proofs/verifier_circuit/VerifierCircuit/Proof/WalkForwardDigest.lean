module

public import VerifierCircuit.Proof.WalkForwardReads

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The root has no return port in the stock program. Its four words name the digest appended to the stock root list. -/
theorem commitment_forward {s : Builder} {t : Transcript} {q q' : VerifierProgramState}
    (sync : Synchronized s t q) (height width row : Nat)
    (actual : stockRun (VerifierProgram.readCommitment height width) q=some ((),q')) :
    ∃ (d : Digest256) (ds : Digest) (u : Transcript) (b : Builder), (Transcript.nextDigest.run t).run s=some
    ((ds,u),b) ∧
      ForwardPrefix s t b u ∧ Synchronized b u q' ∧ Bounded ds b ∧
      (∀ w, Agrees w b → ds.map w=d) ∧ q'.roots=q.roots++[(d,height,width,row)] ∧
      q.proof=digestBytes d ++ q'.proof := by
  have ground : q.sponge.ground=none := by
    rw [sync.sponge (hints s) (fun _ _ => rfl)]
    simp [readSponge,sync.ready.2]
  unfold stockRun VerifierProgram.readCommitment LeanVM.Protocol.Compile.run at actual
  cases cut : takeDigest q.proof with
  | none => simp [cut,ground] at actual
  | some v =>
    obtain ⟨d,rest⟩ := v
    simp only [cut,ground,bind] at actual
    change some ((),_)=some ((),q') at actual
    cases actual
    have read := cut
    rw [sync.proof] at read
    obtain ⟨⟨ds,u⟩,b,re,hb,e,ready,bound,cursor,name⟩ := nextDigest_replay sync.allocated sync.ready d rest read
    have hon := e.honest sync.honest
    let q' : VerifierProgramState := {q with
      sponge := Id.run (absorb (m := Id) keccakF1600
        (Id.run (absorb (m := Id) keccakF1600 q.sponge (digestHalves d).1 dsObserve)) (digestHalves d).2 dsObserve)
      proof := rest, roots := q.roots ++ [(d,height,width,row)],
      read := {q.read with scalars := q.read.scalars ++ [(digestHalves d).1,(digestHalves d).2]}}
    have original : t.cursor.proof=digestBytes d ++ rest := digest_read_bytes read
    have canonical (w : Word → UInt64) (hw : Agrees w b) : frontBytes w ds.toList = digestBytes d := by
      rw [← name w hw]
      simp [frontBytes,digestBytes,Vector.toList_map,List.flatMap_map,Function.comp_def]
    have laws (w : Word → UInt64) (hw : Agrees w b) := by
      let base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one,(hw 0 (by have := hb.base; omega)).trans hb.zero⟩
      exact ((nextDigest_stock w base.zero base.oneExt t height width row).read re (hon w hw).1).2
    have state (w : Word → UInt64) (hw : Agrees w b) : q'.sponge=readSponge w u.sponge := by
      have go := (laws w hw).2 rest q.roots q.read
      have start : stockState w t (frontBytes w ds.toList ++ rest) q.roots q.read=q := by
        rw [canonical w hw,← original,← sync.proof]
        have sp := sync.sponge w (e.agrees hw)
        cases q; simp [stockState,← sp]
      rw [start] at go
      have good : stockRun (VerifierProgram.readCommitment height width) q=some ((),q') := by
        simp only [stockRun,VerifierProgram.readCommitment,LeanVM.Protocol.Compile.run,cut,ground,bind,q']
        rfl
      rw [good] at go
      exact congrArg (fun pair : Unit × VerifierProgramState => pair.2.sponge) (Option.some.inj go)
    refine ⟨d,ds,u,b,re,⟨e.size,fun _ hw => e.agrees hw,ds.toList,(laws (hints b) (fun _ _ => rfl)).1,?_⟩,
      ⟨hb,ready,hon,by simp [cursor],by simpa [cursor] using sync.live,state⟩,bound,name,rfl,digest_read_bytes cut⟩
    intro w hw; simpa only [canonical w hw,cursor] using original

theorem nextDigest_forward (s : Builder) (t : Transcript) (height width row : Nat) :
    Forward s t Transcript.nextDigest (VerifierProgram.readCommitment height width) Bounded
    (fun _ _ _ => True) := by
  constructor
  rintro q q' ⟨⟩ sync stock
  obtain ⟨_,d,u,b,re,pre,out,bound,_⟩ := commitment_forward sync height width row stock
  exact ⟨d,u,b,re,pre,out,bound,fun _ _ => trivial⟩

end VerifierCircuit.Proof
