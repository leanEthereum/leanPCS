module

public import VerifierCircuit.Proof.FinishAnnouncedInputs
import Batteries.Control.Lemmas
public import LeanVM.GetElemDecide

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem ReadyWalk.of_ready {α : Type} {s t} {f : Walk α} {P : α → Builder → Prop}
    (step : FinishReady s → SpongeBound t.sponge s → ReadyWalk s t f P) : ReadyWalk s t f P :=
  ⟨fun hs ht r => (step hs ht).run hs ht r⟩

private theorem fromLimbs_bound (s : Builder) {a b c : Word} (ha : a < s.values.size) (hb : b < s.values.size)
    (hc : c < s.values.size) : ValBound (.fromLimbs #v[a,b,c]) s := by
  rintro _ ⟨⟩ j hj; simp at hj; rcases hj with rfl|rfl|rfl <;> assumption

private def digestWords : Walk Digest := do
  return #v[← Transcript.word,← Transcript.word,← Transcript.word,← Transcript.word]

private theorem wordStep (s : Builder) (t : Transcript) :
    ReadyWalk s t Transcript.word (fun j b => j < b.values.size) := by
  constructor; intro x u b hs ht run
  let hint := littleEndianLane ((t.cursor.read .front 8).1) 0
  let out := {s with values := s.values.push hint,parent := s.parent.push s.values.size}
  have free : (Word.free hint).run s = some (s.values.size,out) := rfl
  obtain ⟨good,sz,word⟩ := (readyFree hint s).run hs free
  cases run; exact ⟨good,sz,spongeBound_grow ht sz,word⟩

private theorem digestWordsStep (s t) : ReadyWalk s t digestWords Bounded := by
  apply (wordStep s t).bind; intro a _ _ _ ha
  apply (wordStep _ _).bind; intro b _ _ z₂ hb
  apply (wordStep _ _).bind; intro c _ _ z₃ hc
  apply (wordStep _ _).bind; intro d _ _ z₄ hd
  apply ReadyWalk.pure; intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact ha.trans_le (z₂.trans (z₃.trans z₄))
  · exact hb.trans_le (z₃.trans z₄)
  · exact hc.trans_le z₄
  · exact hd

theorem nextDigest_ready (s t) : ReadyWalk s t Transcript.nextDigest Bounded := by
  let lo (d : Digest) := Val.fromLimbs #v[d[0],d[1],0]
  let hi (d : Digest) := Val.fromLimbs #v[d[2],d[3],0]
  have form : Transcript.nextDigest =
      (do let d ← digestWords; Transcript.observe (lo d); Transcript.observe (hi d); return d) := by
    simp [Transcript.nextDigest,digestWords,lo,hi,bind_assoc]
  rw [form]
  apply (digestWordsStep s t).bind; intro d u b _ hd
  apply ReadyWalk.of_ready; intro hb _
  have zero := Nat.zero_lt_of_lt hb.allocated.base
  have low : ValBound (lo d) b := fromLimbs_bound b (hd _ (by simp)) (hd _ (by simp)) zero
  have high : ValBound (hi d) b := fromLimbs_bound b (hd _ (by simp)) (hd _ (by simp)) zero
  apply (observe u _ low).bind; intro _ _ _ sz _
  apply (observe _ _ (valBound_grow high sz)).bind; intro _ _ _ more _
  exact .pure (hd.grow (sz.trans more))

private theorem challengeStep {s : Builder} {p : Sponge} (hp : SpongeBound p s) :
    ReadyStep s p.challenge ValBound := by
  apply StateStep.of_ready; intro hs
  exact readyAdd _ _ (fromLimbs_bound _ (hp.state _ (by simp)) (hp.state _ (by simp)) (hp.state _ (by simp)))
    (fromLimbs_bound _ (hp.state _ (by simp)) (hp.state _ (by simp)) (Nat.zero_lt_of_lt hs.allocated.base))

private theorem squeezeStep {s : Builder} {p : Sponge} (hp : SpongeBound p s) :
    ReadyStep s p.sample (fun x b => ValBound x.1 b ∧ SpongeBound x.2 b) := by
  cases g : p.ground with
  | some c => simp only [Sponge.sample,g]; exact .pure ⟨hp.ground c g,hp.state,hp.pending,by simp⟩
  | none =>
    simp only [Sponge.sample,g]
    apply (duplex_inputs (I := FinishReady) hp).bind; intro q _ _ _ hq
    apply (challengeStep hq).bind; intro v _ _ z h; exact .pure ⟨h,spongeBound_grow hq z⟩

theorem sample_ready (s t) : ReadyWalk s t Transcript.sample ValBound := by
  constructor; intro x u b hs ht run
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
    StateT.run_monadLift,pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨v,p⟩,c⟩,r,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨good,sz,hv,hp⟩ := (squeezeStep ht).run hs r
  exact ⟨good,sz,hp,hv⟩

theorem grindNonce {s : Builder} {p : Sponge} (hp : SpongeBound p s) {v : Val} (hv : ValBound v s) :
    ReadyStep s (p.absorbNonce v) (fun x b => x.1 < b.values.size ∧ SpongeBound x.2 b) := by
  unfold Sponge.absorbNonce
  apply (absorbForWalk hp hv 4).bind; intro q _ _ _ hq
  apply (duplex_inputs (I := FinishReady) hq).bind; intro d _ _ _ hd
  apply (challengeStep hd).bind; intro x b _ sz hx
  have hb := spongeBound_grow hd sz
  exact .pure ⟨hb.state _ (by simp),hb.state,hb.pending,fun _ e => by cases e; exact hx⟩

theorem grind_ready (s t) (n : Nat) : ReadyWalk s t (Transcript.grindCheck n) (fun _ _ => True) := by
  by_cases z : n = 0
  · simp only [Transcript.grindCheck,z,ite_true]; exact .pure trivial
  simp only [Transcript.grindCheck,z,ite_false]
  apply (nextRaw s t).bind; intro nonce tr b _ hv
  constructor; rintro ⟨⟩ u c hs ht run
  simp only [StateT.run_bind,StateT.run_get,StateT.run_set,
    StateT.run_monadLift,pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨j,q⟩,a⟩,r,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ha,sz,bounded,hq⟩ := (grindNonce ht hv).run hs r
  change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {tr with sponge := q}).run a) = _ at tail
  simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at tail
  cases bs : (bits j n).run a with
  | none => simp [bs] at tail
  | some pair =>
    obtain ⟨ys,e⟩ := pair; simp [bs] at tail; obtain ⟨rfl,rfl⟩ := tail
    obtain ⟨good,more,_⟩ := (readyBits j n bounded).run ha bs
    exact ⟨good,sz.trans more,spongeBound_grow hq more,trivial⟩

end VerifierCircuit.Proof
