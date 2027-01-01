module

public import VerifierCircuit.Proof.WalkForwardReads

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A successful nonce read leaves its sampled challenge pending. -/
structure SpongeSynchronized (b : Builder) (t : Transcript) (q : VerifierProgramState) : Prop where
  allocated : Allocated b
  bounded : SpongeBound t.sponge b
  honest : Honest b
  proof : q.proof=t.cursor.proof
  live : t.cursor.exhausted=false
  sponge : ∀ w, Agrees w b → q.sponge=readSponge w t.sponge

theorem grindCheck_forward {s : Builder} {t : Transcript} {q q' : VerifierProgramState} (n : Nat) (width : n≤64)
    (sync : Synchronized s t q) (run : stockRun (VerifierProgram.grindProofOfWork n) q=some ((),q')) :
    ∃ u b, ((Transcript.grindCheck n).run t).run s=some
    (((),u),b) ∧ ForwardPrefix s t b u ∧ SpongeSynchronized b u q' := by
  by_cases zero : n=0
  · subst n; cases run
    exact ⟨t,s,rfl,⟨le_rfl,fun _ => id,[],by simp,fun _ _ => rfl⟩,
      ⟨sync.allocated,sync.ready.1,sync.honest,sync.proof,sync.live,sync.sponge⟩⟩
  have ground : q.sponge.ground=none := by
    rw [sync.sponge (hints s) (fun _ _ => rfl)]
    simp [readSponge,sync.ready.2]
  cases cut : takeScalar q.proof with
  | none => simp [stockRun,VerifierProgram.grindProofOfWork,zero,LeanVM.Protocol.Compile.run,cut] at run
  | some pair =>
    obtain ⟨nonce,rest⟩ := pair
    let result := Id.run (absorbNonce (m := Id) keccakF1600 q.sponge nonce)
    have form : (if powOk n result.1 then some
        ((),{q with sponge := result.2, proof := rest,read.scalars := q.read.scalars++[nonce]}) else none)=some ((),
        q') := by
      simp only [stockRun,VerifierProgram.grindProofOfWork,zero,ite_false,LeanVM.Protocol.Compile.run,cut,ground,
          bind] at run
      split at run
      rename_i pow sponge eq
      have pair : result=(pow,sponge) := eq
      rw [pair]
      exact run
    by_cases pass : powOk n result.1=true
    · rw [ite_eq_left pass] at form
      have out := congrArg Prod.snd (Option.some.inj form)
      change _ = q' at out
      subst q'
      obtain ⟨⟨v,x⟩,c,scalar,ac,sc,bv,sp,raw⟩ := next_replay sync.allocated t
      obtain ⟨cur,named⟩ := raw nonce rest (sync.proof ▸ cut)
      have hg : x.sponge.ground=none := sp ▸ sync.ready.2
      obtain ⟨⟨i,p⟩,d,absorb,ad,cd,bi,bp⟩ := nonce_replay ac (sp ▸ sync.ready.1.lift sc) bv hg
      have honestD := cd.honest (sc.honest sync.honest)
      have nonceState (w : Word → UInt64) (hw : Agrees w d) : (w i,readSponge w p)=result := by
        have one := (hw 1 ad.base).trans ad.one
        have zero := (hw 0 (by have := ad.base; omega)).trans ad.zero
        have state := ((absorbNonce_reads w zero one x.sponge v hg).read absorb (honestD w hw).1).2
        simpa only [sp,named w (cd.agrees hw),← sync.sponge w (sc.agrees (cd.agrees hw)),result] using state
      obtain ⟨ids,b,bitsRun,_,_,word,laws⟩ := bits_replay ad i bi n width
      have hon : Honest b := by
        intro w hw
        have hd := honestD w (laws.agrees hw)
        have rawB := laws.forward w hw hd.1
        have hBase : Base w := ⟨(hw 0 (by have := laws.allocated.base; omega)).trans laws.allocated.zero,
            (hw 1 laws.allocated.base).trans laws.allocated.one⟩
        refine ⟨rawB,(laws.copies w hBase rawB).mpr ⟨hd.2,?_,word w hw⟩⟩
        intro j hj
        have low : result.1.toNat % 2^n=0 := of_decide_eq_true pass
        have eq := congrArg (fun z : Nat => z.testBit j) low
        have wi : w i=result.1 := congrArg Prod.fst (nonceState w (laws.agrees hw))
        rw [wi]
        simpa only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.zero_testBit] using eq
      let u := {x with sponge := p}
      have rep : ((Transcript.grindCheck n).run t).run s=some (((),u),b) := by
        simp only [Transcript.grindCheck,zero,ite_false,StateT.run_bind,StateT.run_get,StateT.run_set,
            StateT.run_monadLift,pure_bind,bind_assoc]
        simp [scalar,absorb,discard,u]
        change ((((fun _ : List Val => ()) <$> (liftM (bits i n) : Walk _)).run {x with sponge := p}).run d) = _
        simp [StateT.run_map,StateT.run_monadLift,bitsRun]
      have grown := (sc.size.trans cd.size).trans laws.size
      let cells := x.front.toList.drop t.front.size
      have front (w : Word →
          UInt64) (hw : Agrees w b) : x.front.toList=t.front.toList++cells ∧ frontBytes w cells=nonce.toBytes := by
        have hc := (sc.honest sync.honest) w (cd.agrees (laws.agrees hw))
        obtain ⟨_,fs,app,_,bytes⟩ := (next_prefix w t).read scalar hc.1
        have same : cells=fs := by simp [cells,app]
        exact ⟨same ▸ app,same ▸ (bytes.trans (congrArg E.toBytes (named w (cd.agrees (laws.agrees hw)))))⟩
      refine ⟨u,b,rep,⟨grown,fun _ hw => sc.agrees (cd.agrees (laws.agrees hw)),cells,
          (front (hints b) (fun _ _ => rfl)).1,?_⟩,
        ⟨laws.allocated,⟨fun j h => (bp.state j h).trans_le laws.size,
            fun z h => valBound_grow (bp.pending z h) laws.size,fun z h => valBound_grow (bp.ground z h) laws.size⟩,hon,
            by simp [u,cur],by simpa [u,cur] using sync.live,
        fun w hw => (congrArg Prod.snd (nonceState w (laws.agrees hw))).symm⟩⟩
      intro w hw
      simpa only [u,cur,(front w hw).2] using (sync.proof.symm.trans (scalar_read_bytes cut))
    · simp [pass] at form

theorem sample_pending_forward {s : Builder} {t : Transcript} {q q' : VerifierProgramState} {x : E}
    (sync : SpongeSynchronized s t q) (run : stockRun VerifierProgram.sampleChallenge q=some (x,q')) :
    ∃ v u b, (Transcript.sample.run t).run s=some ((v,u),b) ∧ ForwardPrefix s t b u ∧ Synchronized b u q' ∧
      ValBound v b ∧ ∀ w, Agrees w b → eval w v=x := by
  obtain ⟨⟨v,u⟩,b,re,hb,e,ready,bound⟩ := sample_stage sync.allocated sync.bounded
  have geo : u.cursor=t.cursor ∧ u.front=t.front := by
    simp only [Transcript.sample,StateT.run_bind,StateT.run_pure,StateT.run_get,StateT.run_set,StateT.run_monadLift,
        pure_bind,bind_assoc] at re
    change ((t.sponge.sample.run s).bind _) = _ at re
    obtain ⟨⟨⟨_,_⟩,_⟩,_,rec⟩ := Option.bind_eq_some_iff.mp re
    cases rec; exact ⟨rfl,rfl⟩
  have hon := e.honest sync.honest
  have result (w : Word →
      UInt64) (hw : Agrees w b) : eval w v=x ∧ q'.sponge=readSponge w u.sponge ∧ q'.proof=t.cursor.proof := by
    let z := (hw 0 (by have := hb.base; omega)).trans hb.zero
    let one := (hw 1 hb.base).trans hb.one
    obtain ⟨_,xs,sc,app,go⟩ := (sample_stock w z one t).read re (hon w hw).1
    have nil : xs=[] := by simpa [geo.2] using app.symm
    subst xs
    have read := go q.proof q.roots q.read
    have input : stockState w t (frontBytes w [] ++ q.proof) q.roots q.read=q := by
      have eq := sync.sponge w (e.agrees hw)
      cases q; simp [stockState,frontBytes,← eq]
    rw [input,run] at read
    have eq := Prod.mk.inj (Option.some.inj read)
    exact ⟨eq.1.symm,congrArg VerifierProgramState.sponge eq.2,
        (congrArg VerifierProgramState.proof eq.2).trans sync.proof⟩
  refine ⟨v,u,b,re,⟨e.size,fun _ h => e.agrees h,[],by simp [geo.2],fun _ _ => by simp [geo.1,frontBytes]⟩,
    ⟨hb,ready,hon,geo.1 ▸ (result (hints b) (fun _ _ => rfl)).2.2,geo.1 ▸ sync.live,
      fun w hw => (result w hw).2.1⟩,bound,fun w hw => (result w hw).1⟩

end VerifierCircuit.Proof
